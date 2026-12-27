import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s27790 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117015862219309152) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1117009263874179136) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 720657313635139596) (lf 6375989319) (lf 6375989319)) (node (lf 16175186096) (lf 8781442906086034505770) (lf 16175186096) (lf 16175186096))) (node (node (lf 900799099506311300) (lf 1117004865827602456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174686383) (lf 9150566957436944203852) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 972859992816402452) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195157) (lf 8781560015069509140550) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 8633995046589074866204) (lf 12013707411) (lf 12013707411)) (node (lf 532542) (lf 9150639028225121796196) (lf 532542) (lf 532542)) (node (lf 140202699612367) (lf 7453340372176197894166) (lf 140202699612367) (lf 140202699612367)) (lf 94567328481304)) (node (node (lf 4228112411) (lf 8855446056262632734764) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 118757994332168) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454227529) (lf 118760544665670) (lf 62129454227529) (lf 62129454227529)) (lf 1144016568994218042))) (node (node (node (lf 1204359) (lf 1117021359777448042) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 1117021358502264896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 6051207673089068548108) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 118758665158698) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 1117015860944044056) (lf 112711552868493) (lf 112711552868493)) (node (lf 409620) (lf 9150566961834990714964) (lf 409620) (lf 409620)) (node (lf 14564253847) (lf 6272631656766815633428) (lf 14564253847) (lf 14564253847)) (lf 3211559)) (node (node (lf 117108525670547) (lf 8412724189696705167388) (lf 117108525670547) (lf 117108525670547)) (node (lf 42336097181763) (lf 720652915320127496) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709555343520) (lf 7453250302382673575962) (lf 123709555343520) (lf 123709555343520)) (lf 131950724382744)) (node (node (lf 6644097059) (lf 1144016568389730362) (lf 6644097059) (lf 6644097059)) (node (lf 972891882211819716) (lf 8781397851398063046664) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857656139978) (lf 7010528450110397169700) (lf 130857656139978) (lf 130857656139978)) (lf 136348502523968))) (node (node (node (lf 2483134469) (lf 1144000075715018776) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 9150539933640156676168) (lf 11611185293) (lf 11611185293)) (node (lf 123709085573321) (lf 7453223273088327909388) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773386943) (lf 1071953475720249392) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433745) (lf 8633850931400998748188) (lf 1433745) (lf 1433745)) (node (lf 104465954029718) (lf 9150666041026793046100) (lf 104465954029718) (lf 104465954029718)) (node (lf 136903762026697) (lf 8191246162823429537812) (lf 136903762026697) (lf 136903762026697)) (lf 3350935)) (node (node (lf 1269787) (lf 9371999917527620468764) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 972858892499451912) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 1071975468905644058) (lf 57731139018789) (lf 57731139018789)) (lf 1035913685531148316)) (node (node (lf 15369281699) (lf 9150566947541339553850) (lf 15369281699) (lf 15369281699)) (node (lf 129207314768067) (lf 8781442887394336833544) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332299202606) (lf 7674755351953225105444) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1080973869248479243))) (node (node (node (lf 188423) (lf 126450682822680) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 9371972920119112007752) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609772716176) (lf 972881982512414732) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227913) (lf 130854232637544) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 1026906483658850332) (lf 10805715085) (lf 10805715085)) (node (lf 1417373) (lf 9371999951612480929882) (lf 1417373) (lf 1417373)) (node (lf 120410617757850) (lf 891800697216483350) (lf 120410617757850) (lf 120410617757850)) (lf 3342687)) (node (node (lf 981886983751221386) (lf 9150485875051465343020) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217785703672605851654) (lf 6272586614173472079880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 4353927053985891008550) (lf 96767761514544) (lf 4353927053985891008550) (lf 4353927053985891008550)) (lf 1080958477897957420)) (node (node (lf 15503581351) (lf 954873077803057216) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 891787499989942280) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762366017710) (lf 7453376409769309945894) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1080980466318344203)))) (node (node (node (node (lf 286727) (lf 1117018060974129252) (lf 286727) (lf 286727)) (node (lf 58827831861283) (lf 1080983764853276736) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 6493920523659648335884) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 7305793452179133595690) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 1035944469373550616) (lf 614411) (lf 614411)) (node (lf 16174686353) (lf 9150611993433217990732) (lf 16174686353) (lf 16174686353)) (node (lf 117112149942421) (lf 8781343814799604269076) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227927) (lf 8781587036667273412678) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 8043735265026314502172) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 9372063007504822370404) (lf 5033730115) (lf 5033730115)) (node (lf 794718) (lf 891795196571336726) (lf 794718) (lf 794718)) (lf 109960491499544)) (node (node (lf 6375858207) (lf 8855473077860397006892) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 7305649318299359805448) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 999910178688843850) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 112159514787904))) (node (node (node (lf 1335435) (lf 1144050654123114616) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 8043699260418551283784) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 972859992279531532) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121139304) (lf 7453376415266868084784) (lf 8121139304) (lf 8121139304))) (node (node (lf 7527046280383705464964) (lf 1117018059967332376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606375) (lf 9150593983432754987092) (lf 12416606375) (lf 12416606375)) (node (lf 122060287918230) (lf 6494019607249497178132) (lf 122060287918230) (lf 122060287918230)) (lf 3326247)) (node (node (lf 116558702747794) (lf 9371954881531346681884) (lf 116558702747794) (lf 116558702747794)) (node (lf 55531042054213) (lf 7305541231908302716936) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 909828290133966874) (lf 7181492323) (lf 7181492323)) (lf 774704907143184412)) (node (node (lf 15235063971) (lf 8412616119798322495546) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211803272) (lf 7305676339897124077576) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1071985919098699946) (lf 765702103586127908) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 954873077803057159))) (node (node (node (lf 10000343173) (lf 954865381221548056) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 8486484168583169130568) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579145) (lf 828755799320117260) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203706269886) (lf 107764488405060) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1433735) (lf 7379535384781250838556) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 8855446081551400173658) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 8191264177221939052564) (lf 52232909905947) (lf 52232909905947)) (lf 3260743)) (node (node (lf 50031738740763) (lf 7379535393577343860780) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 720658412878348296) (lf 125907840311429) (lf 125907840311429)) (node (lf 57181383196708) (lf 882796797167697958) (lf 57181383196708) (lf 57181383196708)) (lf 1116978477548142603)) (node (node (lf 15369281669) (lf 9150593969139103825978) (lf 15369281669) (lf 15369281669)) (node (lf 8634058123378647646346) (lf 1071957875511640072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090799) (lf 118758262505508) (lf 132507192090799) (lf 132507192090799)) (lf 1117002666804314123))) (node (node (node (lf 1237127) (lf 918844280247222296) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 9371981927318366765128) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 972886380558991372) (lf 1745107) (lf 1745107)) (node (lf 3178765) (lf 972888582937722942) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 7527172387765978988572) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244511) (lf 8486529217773582450784) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701903) (lf 87970997403670) (lf 69825498701903) (lf 69825498701903)) (lf 3285391)) (node (node (lf 1946370060) (lf 8855355984270085161004) (lf 1946370060) (lf 1946370060)) (node (lf 127007083520195) (lf 7305604282303086018568) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 114361558630480) (lf 131407143297191) (lf 131407143297191)) (lf 102263910039610)) (node (node (lf 12416589991) (lf 1080973869248479296) (lf 12416589991) (lf 12416589991)) (node (lf 936861435992506508) (lf 8191264170624869285896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372022478413690945710) (lf 7674755353052736733222) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1026940570868416602)))) (node (node (node (node (lf 286739) (lf 1080990363735162982) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 1144037459110920256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 7305577262904345001996) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 891806191687614506) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 1008926169741606936) (lf 1663115) (lf 1663115)) (node (lf 417827) (lf 8855491109851092566092) (lf 417827) (lf 417827)) (node (lf 972894631594852500) (lf 855771900063236116) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162395) (lf 972891882277961802) (lf 3162395) (lf 3162395))) (node (node (lf 1946329107) (lf 8634031075386093895708) (lf 1946329107) (lf 1946329107)) (node (lf 14161584323) (lf 9372026979807314968678) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 118757322981398) (lf 123710025179345) (lf 123710025179345)) (lf 119856096296984)) (node (node (lf 15033704604) (lf 9150666019036560490540) (lf 15033704604) (lf 15033704604)) (node (lf 110514274869385) (lf 6272640657369000624136) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 1071971071261786192) (lf 61030076604459) (lf 61030076604459)) (lf 119856096297024))) (node (node (node (lf 1597603) (lf 954848888546885656) (lf 1597603) (lf 1597603)) (node (lf 24741830492172) (lf 8855355999663247949896) (lf 24741830492172) (lf 24741830492172)) (node (lf 53331750363153) (lf 738678309214519308) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039992) (lf 8781541988576371720240) (lf 2039992) (lf 2039992))) (node (node (lf 253969) (lf 1117021358502264856) (lf 253969) (lf 253969)) (node (lf 12416508055) (lf 8855464092651374805076) (lf 12416508055) (lf 12416508055)) (node (lf 15101272277) (lf 909828289731313684) (lf 15101272277) (lf 15101272277)) (lf 3260715)) (node (node (lf 1237015) (lf 9150611967044938924060) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 630578721601978376) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 8781505947684724785178) (lf 15369789603) (lf 15369789603)) (lf 900805696441352220)) (node (node (lf 12013887651) (lf 9371846811632964010042) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 8191120055436793167880) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 8781442902787499622436) (lf 62129856929871) (lf 62129856929871)) (lf 981894679258415176))) (node (node (node (lf 11074117765) (lf 1053944574500093976) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 9371927884122838220872) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353737) (lf 7453277316283856453644) (lf 132506252353737) (lf 132506252353737)) (node (lf 3195139) (lf 108864000032838) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 8486340029205837201436) (lf 1187857) (lf 1187857)) (node (lf 32438948806682) (lf 8855464095949909688410) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154083866) (lf 936830093333495828) (lf 51683154083866) (lf 51683154083866)) (lf 3195211)) (node (node (lf 85232590957989897410068490) (lf 1026915279751872556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670170696942895236) (lf 7453160220494521352200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909249589412) (lf 118758397181990) (lf 125909249589412) (lf 125909249589412)) (lf 94567328645164)) (node (node (lf 1324083581831888902) (lf 9371972912422530613306) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535388921869) (lf 7305793433487435923464) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 7453250308979743342630) (lf 140203907735759) (lf 140203907735759)) (lf 1026932874555457612))) (node (node (node (lf 13745036271621) (lf 1026930672914726936) (lf 13745036271621) (lf 13745036271621)) (node (lf 35737416622125) (lf 9150666034429723279432) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794259) (lf 8191264172823892541452) (lf 1794259) (lf 1794259)) (node (lf 3293453) (lf 972891881472655422) (lf 3293453) (lf 3293453))) (node (node (lf 14027202705) (lf 8412616103305648078876) (lf 14027202705) (lf 14027202705)) (node (lf 11732417495893935505438) (lf 9150639026026098540640) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913288357382577569822) (lf 7453232285785140805654) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3187075)) (node (node (lf 10805813403) (lf 8486457131592242069548) (lf 10805813403) (lf 10805813403)) (node (lf 15503777987) (lf 747685508200841224) (lf 15503777987) (lf 15503777987)) (node (lf 130857387475110) (lf 909831589071503422) (lf 130857387475110) (lf 130857387475110)) (lf 1026922978950807610)) (node (node (lf 11879620745) (lf 1117004865827602496) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 936823496263729160) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 8781559997477323096102) (lf 62129856716849) (lf 62129856716849)) (lf 1117012563684425818)))) (node (node (node (node (lf 1138821) (lf 1144040758250029158) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 1117018059967332416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 8191020978444014092300) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 8191264189316566958122) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 1144034160575987736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 9372026965513663807564) (lf 12550824099) (lf 12550824099)) (node (lf 14564352199) (lf 936836693356052500) (lf 14564352199) (lf 14564352199)) (node (lf 3293467) (lf 118761215295568) (lf 3293467) (lf 3293467))) (node (node (lf 5704458261) (lf 8486484144393913319452) (lf 5704458261) (lf 5704458261)) (node (lf 14161633475) (lf 9372063014101892137072) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062288) (lf 118757994479642) (lf 123709958062288) (lf 123709958062288)) (lf 126452897726488)) (node (node (lf 2617548835) (lf 1008908577555349562) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 7674593206973476683784) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411962059) (lf 130852622024808) (lf 131407411962059) (lf 131407411962059)) (lf 126453166161984))) (node (node (node (lf 1409359877) (lf 1035913683047514136) (lf 1409359877) (lf 1409359877)) (node (lf 11611234469) (lf 8412670170690432434248) (lf 11611234469) (lf 11611234469)) (node (lf 101553901350691461298454544) (lf 909815095054909452) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826908110942) (lf 8781560002974881234992) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 647215) (lf 7527046286976412385308) (lf 647215) (lf 647215)) (node (lf 12819161239) (lf 9371981933915436531796) (lf 12819161239) (lf 12819161239)) (node (lf 16711950553) (lf 972885281584218132) (lf 16711950553) (lf 16711950553)) (lf 3244337)) (node (node (lf 1237139) (lf 9150620974244193681436) (lf 1237139) (lf 1237139)) (node (lf 117111747322053) (lf 6124985639985762959368) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442819) (lf 8191264180520473935898) (lf 15772442819) (lf 15772442819)) (lf 981870489734168604)) (node (node (lf 3020202019) (lf 8265096210403906191418) (lf 3020202019) (lf 3020202019)) (node (lf 120410416455883) (lf 7305703361494888349704) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324303) (lf 7453367401470543560740) (lf 69826438324303) (lf 69826438324303)) (lf 1035937874786959432))) (node (node (node (lf 13221798021) (lf 109955995140120) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 8486529204579442917448) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966728) (lf 891813890684928012) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3318163) (lf 111063023288394) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 900805692213428252) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 8855473103149164445786) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 7453178242589612261398) (lf 122610245001371) (lf 122610245001371)) (lf 3293521)) (node (node (lf 120409073868947) (lf 7822320301741961707564) (lf 120409073868947) (lf 120409073868947)) (node (lf 56629748359235) (lf 675614717875765256) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616103) (lf 891809493980594224) (lf 61029942616103) (lf 61029942616103)) (lf 954857684640038923)) (node (node (lf 15503515811) (lf 9371999934020294885434) (lf 15503515811) (lf 15503515811)) (node (lf 43985633099788) (lf 7453376393276635529224) (lf 43985633099788) (lf 43985633099788)) (node (lf 140203773485231) (lf 909828290939273254) (lf 140203773485231) (lf 140203773485231)) (lf 1026937272601968724))) (node (node (node (lf 9740205143287027277830) (lf 1144024264971190296) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11215908654132681342992) (lf 8634031101774372962380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 8781587004781436207116) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 891820485338775620) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 9150485866255372320796) (lf 1812111379) (lf 1812111379)) (node (lf 140200551866543) (lf 8855473108646722584676) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321423) (lf 7453277321781414592534) (lf 15101321423) (lf 15101321423)) (lf 131950724382727)) (node (node (lf 10805813389) (lf 8486484153190006341676) (lf 10805813389) (lf 10805813389)) (node (lf 44535120453701) (lf 882793497022201864) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642343) (lf 118760410447940) (lf 66528037642343) (lf 66528037642343)) (lf 1116994970222804999)) (node (node (lf 96768164659336) (lf 1026937269984591936) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 999873891047030792) (lf 7449747535) (lf 7449747535)) (node (lf 62129789599792) (lf 828759099868315690) (lf 62129789599792) (lf 62129789599792)) (lf 1026943869403299936))))) (node (node (node (node (node (lf 155653) (lf 1144037459715145824) (lf 155653) (lf 155653)) (node (lf 58827026571307) (lf 1144030862041055296) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 6051198665889813790732) (lf 7449731143) (lf 7449731143)) (node (lf 132507124760752) (lf 891813892698193962) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 106507) (lf 981901273039798296) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 9150593979034708475980) (lf 11879686289) (lf 11879686289)) (node (lf 5704810516) (lf 720660612706942996) (lf 5704810516) (lf 5704810516)) (node (lf 3277077) (lf 972891882009526342) (lf 3277077) (lf 3277077))) (node (node (lf 14161191059) (lf 8855355975473992138780) (lf 14161191059) (lf 14161191059)) (node (lf 532528) (lf 9371999957110039068772) (lf 532528) (lf 532528)) (node (lf 17114587343) (lf 972881983183503382) (lf 17114587343) (lf 17114587343)) (lf 9060220952)) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 87970057879560) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 108862389420102) (lf 66527500738633) (lf 66527500738633)) (lf 1144016569262653498))) (node (node (node (lf 1335431) (lf 1117024658043895920) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1117024657037197376) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 6272568601973985820684) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800679) (lf 909828291610361904) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552966797) (lf 1144037459110920216) (lf 112711552966797) (lf 112711552966797)) (node (lf 3355738132) (lf 9371927890719907987540) (lf 3355738132) (lf 3355738132)) (node (lf 14967005335) (lf 6493992585651732906004) (lf 14967005335) (lf 14967005335)) (lf 3227943)) (node (node (lf 117108525670533) (lf 8486511165991677591580) (lf 117108525670533) (lf 117108525670533)) (node (lf 55530505150531) (lf 6051162634893771505672) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 7453277323980437848090) (lf 1859683) (lf 1859683)) (lf 136348502523928)) (node (node (lf 11208532131) (lf 7527172404258653405242) (lf 11208532131) (lf 11208532131)) (node (lf 936859236700815496) (lf 6494019600652427411464) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857656139946) (lf 7305676355290286866468) (lf 130857656139946) (lf 130857656139946)) (lf 136348770959424))) (node (node (node (lf 2483200005) (lf 1008900880973791256) (lf 2483200005) (lf 2483200005)) (node (lf 792728653582860428) (lf 9371900862525073948744) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595529) (lf 972867688861040652) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114710238) (lf 909831590682116158) (lf 17114710238) (lf 17114710238))) (node (node (lf 1695889) (lf 9150359765465805717532) (lf 1695889) (lf 1695889)) (node (lf 104465551376534) (lf 9372062998708729348180) (lf 104465551376534) (lf 104465551376534)) (node (lf 136904298930377) (lf 891794097059708948) (lf 136904298930377) (lf 136904298930377)) (lf 3162439)) (node (node (lf 50029859676187) (lf 9150666010240467468316) (lf 50029859676187) (lf 50029859676187)) (node (lf 125907571875973) (lf 8191020976244990836744) (lf 125907571875973) (lf 125907571875973)) (node (lf 57181383442500) (lf 891802896910827556) (lf 57181383442500) (lf 57181383442500)) (lf 1080949681536499740)) (node (node (lf 125905692565667) (lf 9371927876426256826426) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 891813890416492552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090855) (lf 972888581192892452) (lf 132507192090855) (lf 132507192090855)) (lf 1080973871060746312))) (node (node (node (lf 319495) (lf 131948912050200) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 8634112164368642523208) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 7453367388276404027404) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 7453367415764194721854) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 1053928081825726492) (lf 11879456909) (lf 11879456909)) (node (lf 12483657884) (lf 9150666044325327929434) (lf 12483657884) (lf 12483657884)) (node (lf 999919527894007962) (lf 909815095725998102) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309929)) (node (node (lf 1286173) (lf 9371846803936382615596) (lf 1286173) (lf 1286173)) (node (lf 12027736542807803314182) (lf 6493947543058389352456) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143526599) (lf 1071953479075741744) (lf 131407143526599) (lf 131407143526599)) (lf 1116987273641295879)) (node (node (lf 11879637157) (lf 981894675969933376) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 8781541966586139164680) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 7674737338654227218470) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1080980468130512980)))) (node (node (node (node (lf 155659) (lf 1117018061242564708) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 1117012562409111616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 828743704692031500) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 7453367404769078444074) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 1053958868151468056) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328720) (lf 9371972922318135263308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 738678309751390228) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 999917877820375110) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 8265096193911231774748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 8855491124144743727206) (lf 5033746499) (lf 5033746499)) (node (lf 6510329936) (lf 972888580253368342) (lf 6510329936) (lf 6510329936)) (lf 112159514787864)) (node (node (lf 123705863938193) (lf 9150620983040286703660) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874249) (lf 7453223270889304653832) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860044872) (lf 111061412675658) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 116557292929088))) (node (node (node (lf 1597579) (lf 837755296490422296) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 8412634141893413404744) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 720660612170072076) (lf 62128917192781) (lf 62128917192781)) (node (lf 991350) (lf 7674737344151785357360) (lf 991350) (lf 991350))) (node (node (lf 7527046286980976582794) (lf 1144039658134208536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416606359) (lf 9371954912317672259668) (lf 12416606359) (lf 12416606359)) (node (lf 118761350283414) (lf 7453250299084138692628) (lf 118761350283414) (lf 118761350283414)) (lf 3162411)) (node (node (lf 116558232961156) (lf 8486529180390187106332) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042086981) (lf 7453115184498247565320) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 101165405372442) (lf 15504023779) (lf 15504023779)) (lf 837755301658050588)) (node (node (lf 11476983971) (lf 8633977048683239768122) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7453250292487068925960) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7453277329477995986980) (lf 1957999) (lf 1957999)) (lf 954873081225707592))) (node (node (node (lf 11074084997) (lf 981886979388424216) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 8634058121173113978952) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 7453250294686092181516) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203706269886) (lf 909835988728627270) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1695879) (lf 7822257242551085383708) (lf 1695879) (lf 1695879)) (node (lf 32439015923739) (lf 9150593986731289870426) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 909808495569223700) (lf 52232909840411) (lf 52232909840411)) (lf 3293511)) (node (node (lf 50031738707987) (lf 9150422824656682041388) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182341) (lf 6272568599774962565128) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 891803996422455334) (lf 125909316706469) (lf 125909316706469)) (lf 1116978478823964700)) (node (node (lf 125905692565637) (lf 8486529196882861523002) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478159274122) (lf 7305766411889671651336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735783) (lf 828755801064947750) (lf 140203907735783) (lf 140203907735783)) (lf 1117002668079775816))) (node (node (node (lf 1368199) (lf 954873077803057176) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 8855491107652069310536) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 891789699013197836) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 8191264200311683235902) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 7822320292945868685340) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956091) (lf 8855464099248444571744) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 6272631657866327261206) (lf 69825498701855) (lf 69825498701855)) (lf 3309935)) (node (node (lf 15944663597068) (lf 9150503889449974857772) (lf 15944663597068) (lf 15944663597068)) (node (lf 13893181639) (lf 7453178234893030866952) (lf 13893181639) (lf 13893181639)) (node (lf 130857387704518) (lf 14497022112) (lf 130857387704518) (lf 130857387704518)) (lf 900822189115768890)) (node (node (lf 11879637129) (lf 1117002666804314176) (lf 11879637129) (lf 11879637129)) (node (lf 114362968260748) (lf 909801898499457032) (lf 114362968260748) (lf 114362968260748)) (node (lf 1974385) (lf 972888581327110182) (lf 1974385) (lf 1974385)) (lf 1035947770123173978)))) (node (node (node (node (lf 548899) (lf 1117019160485757030) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 1035953265466703936) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 7453151215494289850380) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 8781541985277836836906) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 1053962166686400536) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 9150639015030982262860) (lf 1532083) (lf 1532083)) (node (lf 117112082825364) (lf 882793497827508244) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195163) (lf 936859780147445834) (lf 3195163) (lf 3195163))) (node (node (lf 1946361877) (lf 8855392004271011168284) (lf 1946361877) (lf 1946361877)) (node (lf 15235326147) (lf 9372063008604333998182) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 855771900465889306) (lf 123710025179297) (lf 123710025179297)) (lf 123154631229464)) (node (node (lf 123156108116112) (lf 9372062976718496792620) (lf 123156108116112) (lf 123156108116112)) (node (lf 119311039013063) (lf 7010510420318724866056) (lf 119311039013063) (lf 119311039013063)) (node (lf 60480320979018) (lf 14496825448) (lf 60480320979018) (lf 60480320979018)) (lf 125353386082368))) (node (node (node (lf 7158066364012550996100) (lf 981870486713761816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26391299260428) (lf 9150503904843137646664) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553310987325458780586000) (lf 765699906978791436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16711876792) (lf 7674755358550294872112) (lf 16711876792) (lf 16711876792))) (node (node (lf 385041) (lf 1117024657037197336) (lf 385041) (lf 385041)) (node (lf 12819259559) (lf 9150611997831264501844) (lf 12819259559) (lf 12819259559)) (node (lf 14564368585) (lf 7453340371076686266388) (lf 14564368585) (lf 14564368585)) (lf 3309867)) (node (node (lf 10256524826167014998022) (lf 9371972895929856196636) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111747289283) (lf 8781280757807751200776) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 972886381498515482) (lf 15772475619) (lf 15772475619)) (lf 900805696709787676)) (node (node (lf 15235113123) (lf 8855355991966666555450) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 765686710423339016) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574823) (lf 909828290805055524) (lf 69826572574823) (lf 69826572574823)) (lf 1026930675263766600))) (node (node (node (lf 13221601413) (lf 1080966172666970136) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 8412724213885960978504) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 972874285930905612) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227907) (lf 936859785516154954) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 8855274910680699322396) (lf 1140957193) (lf 1140957193)) (node (lf 12819325099) (lf 9150612001129799385178) (lf 12819325099) (lf 12819325099)) (node (lf 51683154018330) (lf 118757188763668) (lf 51683154018330) (lf 51683154018330)) (lf 3244363)) (node (node (lf 102814874558611) (lf 1116987273641459756) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 7674521149379438624776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369535652) (lf 891806195445710890) (lf 15369535652) (lf 15369535652)) (lf 900814492802809900)) (node (node (lf 10847144907794593103878) (lf 9150620990736868098106) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 7674728314962298044424) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 8781415882289246978086) (lf 140203907735727) (lf 140203907735727)) (lf 1080976070084001868))) (node (node (node (lf 9739988966106397196292) (lf 1035937872303685656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416605713) (lf 9372026963314640552008) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 909804097522712588) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 118760007335998) (lf 3326221) (lf 3326221))) (node (node (lf 7674638256168252833928) (lf 8486403079600620503068) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11732696719070832476190) (lf 9371999954911015813216) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321435) (lf 6494019608349008805910) (lf 15101321435) (lf 15101321435)) (lf 3219847)) (node (node (lf 10537361557) (lf 8634031084182186917932) (lf 10537361557) (lf 10537361557)) (node (lf 15503843527) (lf 765699906710355976) (lf 15503843527) (lf 15503843527)) (node (lf 62129454243941) (lf 118760007794750) (lf 62129454243941) (lf 62129454243941)) (lf 1035930175722176523)) (node (node (lf 12416491657) (lf 1144026463994478656) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 8781587002582412951560) (lf 5436465227) (lf 5436465227)) (node (lf 62129454063665) (lf 936839988938145830) (lf 62129454063665) (lf 62129454063665)) (lf 1144034160575987719)))) (node (node (node (node (lf 1204357) (lf 1144040758518464614) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1144039658134208576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 666609717644263436) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 909820590197129258) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 1026943867054456856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 9372062994310682837068) (lf 12550824083) (lf 12550824083)) (node (lf 14564352151) (lf 118757994430484) (lf 14564352151) (lf 14564352151)) (node (lf 3195173) (lf 1071975472529522768) (lf 3195173) (lf 3195173))) (node (node (lf 1946329093) (lf 8855419025868775440412) (lf 1946329093) (lf 1946329093)) (node (lf 15235375299) (lf 5460866824533992112136) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 87971265839130) (lf 123709958062240) (lf 123709958062240)) (lf 126453166161944)) (node (node (lf 2885984291) (lf 1026922976333267002) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 972868788104249352) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962027) (lf 7453232293481722200100) (lf 131407411962027) (lf 131407411962027)) (lf 128652189450304))) (node (node (node (lf 2483101701) (lf 1053928081825431576) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 8486457146985404858440) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461164236816) (lf 118757994364940) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826908110910) (lf 972891880533131312) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 81605370723245044590002182) (lf 7822194192156302082076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104465954128038) (lf 8855491114249139077204) (lf 104465954128038) (lf 104465954128038)) (node (lf 16711885001) (lf 7453376399873705295892) (lf 16711885001) (lf 16711885001)) (lf 3309873)) (node (node (lf 13745439023113) (lf 9371981903129110954012) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840344261) (lf 7305577260705321746440) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 909811794104107034) (lf 15772442787) (lf 15772442787)) (lf 981870490002604060)) (node (node (lf 6778363941) (lf 9150539925943575281722) (lf 6778363941) (lf 6778363941)) (node (lf 120410282221763) (lf 7453277314084833198088) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332567834670) (lf 7453376408669798318116) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 1053952273028038728))) (node (node (node (lf 7231862348606289805445) (lf 116553870213144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 8634103157169387765832) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 909828289194442764) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3350935) (lf 114361558171728) (lf 3350935) (lf 3350935))) (node (node (lf 5435957257) (lf 954848888547180572) (lf 5435957257) (lf 5435957257)) (node (lf 855786745484361882) (lf 9371981937213971415130) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244874) (lf 972862191973908502) (lf 122060489244874) (lf 122060489244874)) (lf 3342673)) (node (node (lf 837755303000948874) (lf 8043681230626878980140) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 56630151028807) (lf 720660611901636616) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427989127207) (lf 909823892490108976) (lf 65427989127207) (lf 65427989127207)) (lf 954857688331354156)) (node (node (lf 1433767) (lf 9150666026733141884986) (lf 1433767) (lf 1433767)) (node (lf 42336164282380) (lf 7674737322161552801800) (lf 42336164282380) (lf 42336164282380)) (node (lf 140203773452495) (lf 7453340380972290916390) (lf 140203773452495) (lf 140203773452495)) (lf 1035944471588290644))) (node (node (node (lf 9731907717) (lf 1008918473160097816) (lf 9731907717) (lf 9731907717)) (node (lf 11216124826914795126800) (lf 8855392030659290234956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 118756651892748) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 936856481612562500) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 9371846795140289593372) (lf 1812127763) (lf 1812127763)) (node (lf 17114325167) (lf 9150621013826612281444) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 8781442895090918227990) (lf 17114603743) (lf 17114603743)) (lf 85770966892568)) (node (node (lf 10537312397) (lf 8855419034664868462636) (lf 10537312397) (lf 10537312397)) (node (lf 57729259987013) (lf 891800696276959240) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 107762877792324) (lf 62129454243913) (lf 62129454243913)) (lf 1116994970222805003)) (node (node (lf 101166211170440) (lf 1035944469373550656) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 1071931485487693832) (lf 5302214727) (lf 5302214727)) (node (lf 62129386946608) (lf 7453277332776530870314) (lf 62129386946608) (lf 62129386946608)) (lf 1035951068658057312))))) (node (node (node (node (node (lf 286725) (lf 1035953267681312868) (lf 286725) (lf 286725)) (node (lf 58826892337187) (lf 1026940568519524416) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 6124985642184786214924) (lf 7449862223) (lf 7449862223)) (node (lf 132507124760752) (lf 909828291207708714) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 221195) (lf 1008922871206674456) (lf 221195) (lf 221195)) (node (lf 16174686381) (lf 8486529206778466173004) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 7453178241490100633620) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 8191291226307494019142) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 9150503880653881835548) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 9150666049822886068324) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479630) (lf 7674737329858134196246) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 9328656408)) (node (node (lf 4228112407) (lf 9150611975841031946284) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 6272631650169745866760) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 936859783905542218) (lf 66528037642313) (lf 66528037642313)) (lf 109960223064128))) (node (node (node (lf 1597575) (lf 1117024658312331376) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1144050653250650176) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 6493929530858903093260) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 1071957878195994672) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 1035953265466703896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 294932) (lf 8412724220483030745172) (lf 294932) (lf 294932)) (node (lf 14966907031) (lf 7453223277486374420500) (lf 14966907031) (lf 14966907031)) (lf 3260711)) (node (node (lf 85771907383428) (lf 8855446047466539712540) (lf 85771907383428) (lf 85771907383428)) (node (lf 46734412161093) (lf 6272523563778688778248) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 972874286870429722) (lf 6913040483) (lf 6913040483)) (lf 136347495104523)) (node (node (lf 11476967587) (lf 7822320309438543102010) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 828755799051681800) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130857655943338) (lf 7453250307880231714852) (lf 130857655943338) (lf 130857655943338)) (lf 139647037456448))) (node (node (node (lf 4630814725) (lf 1116987273641295896) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 8265123239698251857992) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 738667311682322444) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114710206) (lf 891820490707484740) (lf 17114710206) (lf 17114710206))) (node (node (lf 1433739) (lf 9371720694350722990108) (lf 1433739) (lf 1433739)) (node (lf 2039993) (lf 8412724223781565628506) (lf 2039993) (lf 2039993)) (node (lf 1117015867454554312) (lf 7674755343157132083220) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211591)) (node (node (lf 50029725442067) (lf 9372026939125384740892) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377247941) (lf 666607518621007880) (lf 125908377247941) (lf 125908377247941)) (node (lf 57181383442468) (lf 909817295420342308) (lf 57181383442468) (lf 57181383442468)) (lf 1080949681804935196)) (node (node (lf 11611185285) (lf 8486511182484352008250) (lf 11611185285) (lf 11611185285)) (node (lf 8634004080183119200394) (lf 909828288926007304) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735787) (lf 909817291662245924) (lf 140203907735787) (lf 140203907735787)) (lf 1117002666804314119))) (node (node (node (lf 581639) (lf 136347495432216) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 8855473093253559795784) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 7453376395475658784780) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 7453376422963449479230) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 1116978477548437532) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 9372026973210245202010) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 936836693490270230) (lf 1826911) (lf 1826911)) (lf 3342697)) (node (node (lf 15944730714125) (lf 8412634126500250615852) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106405347334) (lf 828747002958528520) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526567) (lf 108864000491590) (lf 131407143526567) (lf 131407143526567)) (lf 1116987274648551468)) (node (node (lf 12416508069) (lf 1008916274136809536) (lf 12416508069) (lf 12416508069)) (node (lf 114912724033677) (lf 7674755336560062316552) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762365821102) (lf 972886382303821862) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1117009263874179079)))) (node (node (node (node (lf 286731) (lf 1144039659006836836) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 1144034160575987776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 7010429357724455305228) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 7453376411968333201450) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 1117009263874179096) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 8855473095452583051340) (lf 1466419) (lf 1466419)) (node (lf 118761551708356) (lf 747685509006147604) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293463) (lf 118760544206918) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 8412670146501176623132) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 9150639029324633423974) (lf 13356277955) (lf 13356277955)) (node (lf 6510329936) (lf 972891878788300822) (lf 6510329936) (lf 6510329936)) (lf 116557292929048)) (node (node (lf 10805805200) (lf 9150638997438796218412) (lf 10805805200) (lf 10805805200)) (node (lf 114912455614661) (lf 8191093033839028895752) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860028488) (lf 1071967772726902858) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 116557561364544))) (node (node (node (lf 1335443) (lf 85766202163224) (lf 1335443) (lf 1335443)) (node (lf 26391299309604) (lf 8486421118188385828936) (lf 26391299309604) (lf 26391299309604)) (node (lf 53331750395921) (lf 7453178237092054122508) (lf 53331750395921) (lf 53331750395921)) (node (lf 991336) (lf 972886382974910512) (lf 991336) (lf 991336))) (node (node (lf 7527046286980775231620) (lf 1080990361923141656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819308711) (lf 8486529211176512684116) (lf 12819308711) (lf 12819308711)) (node (lf 122060287819926) (lf 7453277320681902964756) (lf 122060287819926) (lf 122060287819926)) (lf 3195179)) (node (node (lf 954848892909928580) (lf 8634103132980131954716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505150469) (lf 972854494452875272) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772459235) (lf 7453340374375221149722) (lf 15772459235) (lf 15772459235)) (lf 837755301926486044)) (node (node (lf 12013854883) (lf 8855337977568157040698) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 7674611221371986198536) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929895) (lf 972874287541518372) (lf 62129856929895) (lf 62129856929895)) (lf 954873077803057163))) (node (node (node (lf 13221568645) (lf 1008908577555300376) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 8855419050058031251528) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 972870987395973132) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 936857586492899398) (lf 3162371) (lf 3162371))) (node (node (lf 1695919) (lf 8043618171436002656284) (lf 1695919) (lf 1695919)) (node (lf 34088820293674) (lf 9371954915616207143002) (lf 34088820293674) (lf 34088820293674)) (node (lf 50033349713947) (lf 8781559987581718446100) (lf 50033349713947) (lf 50033349713947)) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 900814488306450476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7822338331541218279556) (lf 7231799291609604079624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369781444) (lf 909818394931970086) (lf 15369781444) (lf 15369781444)) (lf 1144000076319801372)) (node (node (lf 1026915284114751620) (lf 8855464078357723643962) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 7453340364479616499720) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 7231889380094826070054) (lf 132507192058063) (lf 132507192058063)) (lf 1144024265575612488))) (node (node (node (lf 1630343) (lf 981894675969933336) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 9150639012831959007304) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 7674755338759085572108) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 909831585313407038) (lf 3244301) (lf 3244301))) (node (node (lf 11879587985) (lf 8043681221830785957916) (lf 11879587985) (lf 11879587985)) (node (lf 69823350956079) (lf 9150612004428334268512) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 6493992586751244533782) (lf 69825364451407) (lf 69825364451407)) (lf 3342703)) (node (node (lf 1946320908) (lf 9371864818334892130348) (lf 1946320908) (lf 1946320908)) (node (lf 127007486189767) (lf 972862191034384392) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857387704486) (lf 12349341800) (lf 130857387704486) (lf 130857387704486)) (lf 954865381221548039)) (node (node (lf 12416508041) (lf 1144024264971190336) (lf 12416508041) (lf 12416508041)) (node (lf 112713499443340) (lf 8781559980984648679432) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856913489) (lf 8191264187117543702566) (lf 62129856913489) (lf 62129856913489)) (lf 1080983766396960858)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019160754192486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649251) (lf 1053967664244621376) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 7674512144379207122956) (lf 14966972615) (lf 14966972615)) (node (lf 64877763379250) (lf 7674755355251759988778) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 42333143965709) (lf 1080983764853276696) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466531) (lf 9371999943915899535436) (lf 1466531) (lf 1466531)) (node (lf 118761551593620) (lf 891800697082265620) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244315) (lf 118760812642378) (lf 3244315) (lf 3244315))) (node (node (lf 46731190542357) (lf 9150539909450900865052) (lf 46731190542357) (lf 46731190542357)) (node (lf 13624729795) (lf 9150666053121420951658) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 891800697484918810) (lf 123710025113761) (lf 123710025113761)) (lf 125353386082328)) (node (node (lf 15033704592) (lf 900822184887844922) (lf 15033704592) (lf 15033704592)) (node (lf 114912455614601) (lf 7305658325498614562824) (lf 114912455614601) (lf 114912455614601)) (node (lf 60480320978986) (lf 130856380530798) (lf 60480320978986) (lf 60480320978986)) (lf 125353654517824))) (node (node (node (lf 1089541) (lf 1008892084880637976) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8043735289215570313288) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 855771899526365196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089087) (lf 972888581998198832) (lf 2089087) (lf 2089087))) (node (node (lf 647185) (lf 1144050653250650136) (lf 647185) (lf 647185)) (node (lf 12819259543) (lf 9371972926716181774420) (lf 12819259543) (lf 12819259543)) (node (lf 16711885013) (lf 972881983049285652) (lf 16711885013) (lf 16711885013)) (lf 3178801)) (node (node (lf 10256524826167014998022) (lf 8634112140179386712092) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840311491) (lf 5682263782215928414216) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 7674755346455666966554) (lf 15504007363) (lf 15504007363)) (lf 954848891969896476)) (node (node (lf 8338730055520019054755) (lf 9150503897146556252218) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 8781415865796572561416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574767) (lf 936849888569327652) (lf 69826572574767) (lf 69826572574767)) (lf 1026930675532202056))) (node (node (node (lf 11074183301) (lf 1116994970222805016) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 8855446071655795523656) (lf 4228243495) (lf 4228243495)) (node (lf 132505178546321) (lf 792710507210866700) (lf 132505178546321) (lf 132505178546321)) (node (lf 3252619) (lf 118760813297738) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 9150422815860589019164) (lf 3288473613) (lf 3288473613)) (node (lf 12819325083) (lf 9371972930014716657754) (lf 12819325083) (lf 12819325083)) (node (lf 50033282596890) (lf 999880488116797460) (lf 50033282596890) (lf 50033282596890)) (lf 3178833)) (node (node (lf 120407060603027) (lf 1144008871808335916) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 972859992011096072) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 909820593955225642) (lf 1892455) (lf 1892455)) (lf 918828891043889196)) (node (node (lf 1324114368627269638) (lf 9371981919621785370682) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 44535388872717) (lf 972885280778911752) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485287) (lf 7453277330577507614758) (lf 140203773485287) (lf 140203773485287)) (lf 1117004867103031372))) (node (node (node (lf 9740205138888510980100) (lf 1080973869248479256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 9372062992111659581512) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 8781559983183671934988) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 7674737355146901635140) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 8633977032190565351452) (lf 1204243) (lf 1204243)) (node (lf 12819325103) (lf 9150666047623862812768) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195727) (lf 7453250300183650320406) (lf 123710025195727) (lf 123710025195727)) (lf 9059893259)) (node (node (lf 88521223348365) (lf 9150539918246993887276) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 101165808287752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 891820489096872004) (lf 66527500755045) (lf 66527500755045)) (lf 1035930178205564986)) (node (node (lf 12416589961) (lf 981901273039798336) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 999917873659625480) (lf 5436465223) (lf 5436465223)) (node (lf 62129789796432) (lf 8781587019075087368230) (lf 62129789796432) (lf 62129789796432)) (lf 1144034161180262490)))) (node (node (node (node (lf 1335429) (lf 1080992562489983082) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 1117019159478976576) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535523156041) (lf 8781316788803793485836) (lf 44535523156041) (lf 44535523156041)) (node (lf 15168323762) (lf 8781559999676346351658) (lf 15168323762) (lf 15168323762))) (node (node (lf 81000834017446539126980612) (lf 1035951066443415576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3422855189) (lf 8486484175180238897236) (lf 3422855189) (lf 3422855189)) (node (lf 14967054535) (lf 999887088139354132) (lf 14967054535) (lf 14967054535)) (node (lf 3227941) (lf 1071971067906293840) (lf 3227941) (lf 3227941))) (node (node (lf 5704491029) (lf 9150566931048665137180) (lf 5704491029) (lf 5704491029)) (node (lf 8338874188302428700867) (lf 5534653800828964536328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709957996704) (lf 7453223280784909303834) (lf 123709957996704) (lf 123709957996704)) (lf 128652189450264)) (node (node (lf 2886000675) (lf 1080966172667019322) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 8191102041038283653128) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411765419) (lf 6494019616045590200356) (lf 131407411765419) (lf 131407411765419)) (lf 131950455947328))) (node (node (node (lf 4630585349) (lf 1080949679992307736) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 8634031099575349706824) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 87970326315020) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826907979838) (lf 118759067811888) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1187979) (lf 8412490002516081475612) (lf 1187979) (lf 1187979)) (node (lf 104465954128022) (lf 9150639019429028773972) (lf 104465954128022) (lf 104465954128022)) (node (lf 123709622493385) (lf 7674737328758622568468) (lf 123709622493385) (lf 123709622493385)) (lf 3244351)) (node (node (lf 1677901844) (lf 8855491083462813499420) (lf 1677901844) (lf 1677901844)) (node (lf 112713432342661) (lf 7453151213295266594824) (lf 112713432342661) (lf 112713432342661)) (node (lf 8634112179769926238370) (lf 972891879056736282) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1026906486276390940)) (node (node (lf 6778298373) (lf 9371900854828492554298) (lf 6778298373) (lf 6778298373)) (node (lf 129207314784459) (lf 972874285662470152) (lf 129207314784459) (lf 129207314784459)) (node (lf 110620845065368920025317422) (lf 7674737337554715590692) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080973869248479239))) (node (node (node (lf 1105927) (lf 123151745286168) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 8855464086054305038408) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609906966672) (lf 101164465848332) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178761) (lf 14497022056) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 981870486714056732) (lf 5436219409) (lf 5436219409)) (node (lf 1532077) (lf 8855491117547673960538) (lf 1532077) (lf 1532077)) (node (lf 122060489244826) (lf 747685509140365334) (lf 122060489244826) (lf 122060489244826)) (lf 3277151)) (node (node (lf 981870491076804746) (lf 8265042159511796252716) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56630151012419) (lf 6051225685288554807304) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273252903) (lf 936845490254381104) (lf 57731273252903) (lf 57731273252903)) (lf 1026915282369413164)) (node (node (lf 15503581351) (lf 9372062984415078187066) (lf 15503581351) (lf 15503581351)) (node (lf 43985633050636) (lf 972886380290555912) (lf 43985633050636) (lf 43985633050636)) (node (lf 140203773452463) (lf 972881984257245222) (lf 140203773452463) (lf 140203773452463)) (lf 1080980466318344199))) (node (node (node (lf 13490004101) (lf 1035940071326973976) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333678096) (lf 9150539935839179931724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704925252) (lf 720658413683654676) (lf 5704925252) (lf 5704925252)) (node (lf 3293455) (lf 118760409989188) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 8412634117704157593628) (lf 10134659219) (lf 10134659219)) (node (lf 139650796044462) (lf 9371981942711529554020) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202833862863) (lf 891813891356016662) (lf 140202833862863) (lf 140202833862863)) (lf 85771235328024)) (node (node (lf 720662262378037388) (lf 9150566939844758159404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 909815094786473992) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 909835987118014534) (lf 66527500755017) (lf 66527500755017)) (lf 1116994971498381370)) (node (node (lf 101166882275464) (lf 1053958868151468096) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 5534689831825006821388) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 972874287944171562) (lf 132507191877809) (lf 132507191877809)) (lf 1080987064931844192))))) (node (node (node (node (node (lf 548869) (lf 1080989264223535204) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 1035947767908483136) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 6272559594774731063308) (lf 14027448523) (lf 14027448523)) (node (lf 16174940336) (lf 7453340383171314171946) (lf 16174940336) (lf 16174940336))) (node (node (lf 352267) (lf 1026937269984591896) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 8855464088253328293964) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 972862191839690772) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211543) (lf 936857581124190278) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 9371864809538799108124) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 9372026978707803340900) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 972886381230080022) (lf 1843297) (lf 1843297)) (lf 109960223064088)) (node (node (lf 6375596055) (lf 9371972904725949218860) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 6493992579054663139336) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044900) (lf 118760813101130) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 109960491499584))) (node (node (node (lf 1204363) (lf 1144050653854679160) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 7822338331533634011208) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 7453160222693544607756) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121139304) (lf 7453340386469849055280) (lf 8121139304) (lf 8121139304))) (node (node (lf 7526974222789667537028) (lf 1080989262411497496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819308723) (lf 8855446078252865290324) (lf 12819308723) (lf 12819308723)) (node (lf 122060287918278) (lf 7453232284685629177876) (lf 122060287918278) (lf 122060287918278)) (lf 3309863)) (node (node (lf 954848892909928580) (lf 9150593952646429409308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505183301) (lf 6493884492663606050824) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 8781442897289941483546) (lf 7181475939) (lf 7181475939)) (lf 136348770959384)) (node (node (lf 12013838499) (lf 8043681238323460374586) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211819656) (lf 7010528434717234380808) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 129207784521898) (lf 972870989006585892) (lf 129207784521898) (lf 129207784521898)) (lf 918844284475113544))) (node (node (node (lf 9463472261) (lf 900822184887795736) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 8412697192288196706376) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 7453232280287582666764) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114579134) (lf 909834889216999492) (lf 17114579134) (lf 17114579134))) (node (node (lf 1695883) (lf 837755296893321244) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 8486511200076538052698) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 972888580119150612) (lf 1794139) (lf 1794139)) (lf 3227975)) (node (node (lf 50031738724379) (lf 9372062967922403770396) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 5682272789415183171592) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531914428452) (lf 118758262964260) (lf 55531914428452) (lf 55531914428452)) (lf 1116978478555529244)) (node (node (lf 15369347237) (lf 8855446063959214129210) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478226456714) (lf 999900281473581064) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090831) (lf 8781559996377811468324) (lf 132507192090831) (lf 132507192090831)) (lf 1117002667811340360))) (node (node (node (lf 1122439) (lf 139646432968728) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 9150620998433449492552) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 7674737324360576057356) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 7674755366246876266558) (lf 3326217) (lf 3326217))) (node (node (lf 10805715081) (lf 1144000075715313692) (lf 10805715081) (lf 10805715081)) (node (lf 35738356244527) (lf 9372063002007264231514) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701915) (lf 118757994446870) (lf 69825498701915) (lf 69825498701915)) (lf 3162479)) (node (node (lf 1946370068) (lf 8486421102795223040044) (lf 1946370068) (lf 1946370068)) (node (lf 12027736546106338197510) (lf 7231817306008113594376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 111063023747146) (lf 127008828350631) (lf 127008828350631)) (lf 1116987274916986924)) (node (node (lf 11208532105) (lf 1026930672914726976) (lf 11208532105) (lf 11208532105)) (node (lf 114362968260804) (lf 972888579313844232) (lf 114362968260804) (lf 114362968260804)) (node (lf 9372026984762097385646) (lf 891803992664358950) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1117009265149542484)))) (node (node (node (node (lf 548875) (lf 1080990363466727526) (lf 548875) (lf 548875)) (node (lf 90068884532267570048622602) (lf 1117015860944044096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 7231790286609372577804) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 7674737340853250474026) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 1144030862041055256) (lf 1400971) (lf 1400971)) (node (lf 483379) (lf 9371981929517390020684) (lf 483379) (lf 483379)) (node (lf 118761551708308) (lf 101165808386068) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326231) (lf 999907975907491910) (lf 3326231) (lf 3326231))) (node (node (lf 1677893651) (lf 8486457122796149047324) (lf 1677893651) (lf 1677893651)) (node (lf 13624713411) (lf 9150666050922397696102) (lf 13624713411) (lf 13624713411)) (node (lf 794704) (lf 936831192845123606) (lf 794704) (lf 794704)) (lf 116557561364504)) (node (node (lf 123156108116112) (lf 9371999926323713490988) (lf 123156108116112) (lf 123156108116112)) (node (lf 119310502125765) (lf 8781388844198808289288) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 114359947558992) (lf 1925227) (lf 1925227)) (lf 119855827861568))) (node (node (node (lf 1597587) (lf 900805692213133336) (lf 1597587) (lf 1597587)) (node (lf 26391299309580) (lf 8633995070778330677320) (lf 26391299309580) (lf 26391299309580)) (node (lf 62128917192777) (lf 972862191302819852) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040024) (lf 891809490222497840) (lf 2040024) (lf 2040024))) (node (node (lf 139275) (lf 1117019159478976536) (lf 139275) (lf 139275)) (node (lf 12819308695) (lf 8634103163766457532500) (lf 12819308695) (lf 12819308695)) (node (lf 122059885166742) (lf 972874286467776532) (lf 122059885166742) (lf 122059885166742)) (lf 3244331)) (node (node (lf 116558702747780) (lf 8855464061865049227292) (lf 116558702747780) (lf 116558702747780)) (node (lf 117111478853827) (lf 8190984947447971807240) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 972881983451938842) (lf 15369789635) (lf 15369789635)) (lf 85771235622940)) (node (node (lf 15235080355) (lf 9150485882748046737466) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 972870987127537672) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574827) (lf 792723701350400036) (lf 69826572574827) (lf 69826572574827)) (lf 954873081494143048))) (node (node (node (lf 10000375941) (lf 1035930175722176536) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 9150566955237920948296) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 765688909446594572) (lf 132505178579089) (lf 132505178579089)) (node (lf 3187075) (lf 118760544862278) (lf 3187075) (lf 3187075))) (node (node (lf 927837190414745734) (lf 8264979100320919928860) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 34088820293658) (lf 8486529214475047567450) (lf 34088820293658) (lf 34088820293658)) (node (lf 51683154083914) (lf 972891878654083092) (lf 51683154083914) (lf 51683154083914)) (lf 3162443)) (node (node (lf 85232590831888008332066826) (lf 954857684640202796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412634141899923931268) (lf 7305586267904576503816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369781412) (lf 936839992696242214) (lf 15369781412) (lf 15369781412)) (lf 1144000076588236828)) (node (node (lf 1368103) (lf 9150611983537613340730) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 8781505937789120135176) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 7305676356389798494246) (lf 132507192058031) (lf 132507192058031)) (lf 981896878281670732))) (node (node (node (lf 1122313) (lf 1008916274136809496) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 9371999941716876279880) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 972888579582279692) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 8781560010671462629438) (lf 3260685) (lf 3260685))) (node (node (lf 14027071633) (lf 8265042150715703230492) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956063) (lf 9371981940512506298464) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932668928030) (lf 7453223278585886048278) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3252619)) (node (node (lf 88521223397525) (lf 8412670155297269645356) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503794375) (lf 738678308946083848) (lf 15503794375) (lf 15503794375)) (node (lf 127008761233574) (lf 891817190561988670) (lf 127008761233574) (lf 127008761233574)) (lf 954865381221548043)) (node (node (lf 12416589989) (lf 1026932871938015296) (lf 12416589989) (lf 12416589989)) (node (lf 114362968211596) (lf 972891877848776712) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856913457) (lf 909818391173873702) (lf 62129856913457) (lf 62129856913457)) (lf 1080983766665396314)))) (node (node (node (node (lf 1106053) (lf 1144040757645852679) (lf 1106053) (lf 1106053)) (node (lf 129205167022243) (lf 1080989262411497536) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 972858892767887372) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 972888581595545642) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 1117012562409111576) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466515) (lf 9150666036628746534988) (lf 1466515) (lf 1466515)) (node (lf 14967054547) (lf 909815095591780372) (lf 14967054547) (lf 14967054547)) (node (lf 3277083) (lf 1071975472126869578) (lf 3277083) (lf 3277083))) (node (node (lf 1677893637) (lf 9371900838335818137628) (lf 1677893637) (lf 1677893637)) (node (lf 15235342531) (lf 9372063010803357253738) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 909815095994433562) (lf 123709622460577) (lf 123709622460577)) (lf 125353654517784)) (node (node (lf 1335331) (lf 954865381221597242) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 7453232278088559411208) (lf 119310502125705) (lf 119310502125705)) (node (lf 58830449360938) (lf 122056528953438) (lf 58830449360938) (lf 58830449360938)) (lf 126452897726528))) (node (node (node (lf 872488965) (lf 1026906483658555416) (lf 872488965) (lf 872488965)) (node (lf 11879686315) (lf 8265096218100487585864) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298487312) (lf 891800696545394700) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826438225983) (lf 8191264192615101841456) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647199) (lf 774704902110019612) (lf 647199) (lf 647199)) (node (lf 12013854871) (lf 8855473099850629562452) (lf 12013854871) (lf 12013854871)) (node (lf 15101272265) (lf 7453367392674450538516) (lf 15101272265) (lf 15101272265)) (lf 3211569)) (node (node (lf 1252017190627065862) (lf 8855473069064303984668) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 125908377182403) (lf 720657313366704136) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 972888580521803802) (lf 15504007331) (lf 15504007331)) (lf 954848892238331932)) (node (node (lf 1351717) (lf 9371864826031473524794) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 7010555456314998652936) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 7453340379872779288612) (lf 69826438324327) (lf 69826438324327)) (lf 1035937874518523976))) (node (node (node (lf 13221666949) (lf 1144016568389681176) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 9150593976835685220424) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 8781442889593360089100) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293443) (lf 999910180299456586) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 9371783744745506291740) (lf 5435957261) (lf 5435957261)) (node (lf 12550758555) (lf 8634112174264247173210) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066955) (lf 720660612841160726) (lf 122610245066955) (lf 122610245066955)) (lf 3244369)) (node (node (lf 120409073885339) (lf 7527172396562072010796) (lf 120409073885339) (lf 120409073885339)) (node (lf 43435608825923) (lf 8191029983444245594120) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616135) (lf 118758665617450) (lf 61029942616135) (lf 61029942616135)) (lf 918828891312324652)) (node (node (lf 1368227) (lf 9150639005135377612858) (lf 1368227) (lf 1368227)) (node (lf 43985633099844) (lf 882780300735184904) (lf 43985633099844) (lf 43985633099844)) (node (lf 140203773485263) (lf 8781442903887011250214) (lf 140203773485263) (lf 140203773485263)) (lf 1026937269984591883))) (node (node (node (lf 9740205143286557491204) (lf 1117002666804314136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446929) (lf 8486457149184428113996) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 972891878117212172) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 972886384317087812) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 8855337961075482624028) (lf 1543675923) (lf 1543675923)) (node (lf 17114325179) (lf 9372063005305799114848) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862875) (lf 765694407004733462) (lf 140202833862875) (lf 140202833862875)) (lf 116557292929035)) (node (node (lf 10805813397) (lf 9371900847131911159852) (lf 10805813397) (lf 10805813397)) (node (lf 1646665) (lf 855771899257929736) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 909834887606386756) (lf 57731273498697) (lf 57731273498697)) (lf 1080966174479351866)) (node (node (lf 101166882275492) (lf 1008922871206674496) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376005711) (lf 118756383457288) (lf 6376005711) (lf 6376005711)) (node (lf 62129789796400) (lf 118758396723238) (lf 62129789796400) (lf 62129789796400)) (lf 1144034161448697946)))) (node (node (node (node (lf 1597573) (lf 1080992562758418538) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 1144040757645852736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 720658413146783756) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523817079) (lf 936842187961401386) (lf 8523817079) (lf 8523817079))) (node (node (lf 112709673787525) (lf 1080987063388209176) (lf 112709673787525) (lf 112709673787525)) (node (lf 409636) (lf 8855419056655101018196) (lf 409636) (lf 409636)) (node (lf 14967054487) (lf 87970863185940) (lf 14967054487) (lf 14967054487)) (node (lf 3162407) (lf 130856380121192) (lf 3162407) (lf 3162407))) (node (node (lf 83418980732527781374738436) (lf 9371927859933582409756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 7453232287984164061210) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 131950455947288)) (node (node (lf 3422871587) (lf 1116994970222854202) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013001) (lf 747672311913824264) (lf 119311039013001) (lf 119311039013001)) (node (lf 129207851638955) (lf 828755800930730020) (lf 129207851638955) (lf 129207851638955)) (lf 131950724382784))) (node (node (node (lf 1409392645) (lf 1116978477548142616) (lf 1409392645) (lf 1409392645)) (node (lf 11879686285) (lf 8855392028460266979400) (lf 11879686285) (lf 11879686285)) (node (lf 132505178595533) (lf 828752500785184780) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826371108926) (lf 1071975470382039088) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1187975) (lf 8486276978811053899804) (lf 1187975) (lf 1187975)) (node (lf 101167016493206) (lf 9371999948313946046548) (lf 101167016493206) (lf 101167016493206)) (node (lf 136904298930389) (lf 972886381095862292) (lf 136904298930389) (lf 136904298930389)) (lf 3309887)) (node (node (lf 1677885448) (lf 9150638988642703196188) (lf 1677885448) (lf 1677885448)) (node (lf 125908377215173) (lf 7674512142180183867400) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 118757591416858) (lf 1876069) (lf 1876069)) (lf 1035913683047514123)) (node (node (lf 10773348923200854310916) (lf 8486484160886587736122) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 8191147077034557440008) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361578709332567638062) (lf 891802893152731172) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1080973870792310856))) (node (node (node (lf 73735) (lf 125351036977176) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 9150611991234194735176) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906933904) (lf 7453340366678639755276) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211529) (lf 122058139566174) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 1008892084880932892) (lf 9731940489) (lf 9731940489)) (node (lf 1532061) (lf 9150639022727563657306) (lf 1532061) (lf 1532061)) (node (lf 122060489179290) (lf 101165808402454) (lf 122060489179290) (lf 122060489179290)) (lf 3318163)) (node (node (lf 981886983818403978) (lf 8412616112101741101100) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12027628456416746422278) (lf 6125012661583527231496) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 118759068270640) (lf 61029808136231) (lf 61029808136231)) (lf 1080958477629521964)) (node (node (lf 1892519) (lf 918844280247222336) (lf 1892519) (lf 1892519)) (node (lf 114912724082885) (lf 8191246156226359771144) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017742) (lf 7453367402570055188518) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1080980467862077524))) (node (node (node (lf 13490069641) (lf 1080976068271767576) (lf 13490069641) (lf 13490069641)) (node (lf 11879702701) (lf 9371900864724097204300) (lf 11879702701) (lf 11879702701)) (node (lf 5704925204) (lf 7453160227091591118868) (lf 5704925204) (lf 5704925204)) (node (lf 3326223) (lf 972888583474593862) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 8486421093999130017820) (lf 10403094675) (lf 10403094675)) (node (lf 4362584112) (lf 8855491123045232099428) (lf 4362584112) (lf 4362584112)) (node (lf 17114587355) (lf 909828289865531414) (lf 17114587355) (lf 17114587355)) (lf 94567060045848)) (node (node (lf 2080595991) (lf 9371927868729675431980) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 936836692550746120) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 936857584882286662) (lf 66528037642341) (lf 66528037642341)) (lf 1144016568389681159)) (node (node (lf 101166882259080) (lf 1080980466318344256) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 5682263784414951669772) (lf 7449731147) (lf 7449731147)) (node (lf 16175186128) (lf 792726999885283370) (lf 16175186128) (lf 16175186128)) (lf 1117015861950873696))))))
set_option maxRecDepth 524288 in
private def p27790 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abc10682250d3f34740f98d288d2f0674043824b0592084435786ef0d46018c1258f0a8d1306040318f6c85e3011c06f80671ba2347c67880610d2e02d406e8de905e21abc37786c701023ad41bb83951bbe3784183835e85e333c407d82c9010e037c125820f0d1209cc0b182f08d2f33c407d81811ba20b24043824b0d3e058c0a686970dd21ac4108819b1b361afe0f98dd88d3f011c03380df0102022c125869f014e1a2411186ad0de61adc13d8d4d032237bc22385f31bd11a26043808b0422083c0cd82231e82366a276c0fb0302036402f82c9010e092c3448151029a058c2768ded1a9a03847e28dea89db195409b84ed0d1a1afc179468980be021c34a86970dde1ba434486b11eda083c09d82231a9a3c1c6534c7f810a058c0ba814d01f231fa7e3c51708bd3f16289818e9f87145c6f54fc18a2606427b2cf6504213efe2828fbd88e213827b2cf650d2d1afe36f86be8d7b09540c082c91e160bcc35186ef0d793eee22483e68d231bc434846a78dde1bcc34e86a30d6e06fc0e9857304f5195e00a86570d4d3ee60468fb09f6f0dbc2554f539ea60842757c08f1d5d3ad60268eb4899b133430a4fb580c6074a33dc0671f6902ee33d80ba9f6b12dc0404f7980c63de27d9c0f10812033a7d8c0f11f5f102c06748bf917e02727d6c19903a13eae14080ce8d071ba43414fa988a2181a7d3c0870ca93e96361865c9f47058c0c64fa181f605fc32a4f8586163e12792cf2501753e7e1278f0a9f3b1b14368c6f30da13e5e047825b019d0f1e04883c68ceb017c05d86750de2197403a80051e1d19e605d86750cf21bc4377865d0d8e3e5c1af43cb81220f2a7cdc06b04ba033a7ccc44b0c0d3e4e0c080851f253e5e00380749f2b03b42904f9381f619527c8c03701393e3e7a586ae9e7703641fd8f3a9f1b0fcc02f830b07020d827c5c0d90802157479d4f898daa10d27a7c24f1e9d19fe33f80ba9f0f02ec33a86f10cba01d27c2c59107693cee1c1805f1e753e0e16586149f0319d405d4f0f9e1e074a7bfc6a70dbe1a3409b4f7d80aa0492797c05f1e5d3dee7a586b880f3017c03c4f2f807601ca78ac05f1e5e1b7c35381d10022001478a4f2f80be19943468f2e9e4b3c940ea4f7981f605fc04382c9029a3db47bbcf290d293c5e00a80bb1e2e19427bac6df0d653dce13085e885e3060404282f08d9b1b0436642f185e205347b8c6bf0dbe1a6245fc8bf017519de33b80ba9e330b2405d8f1902993af605d84391d7a19d27b7c2610bfd3db607d813284170b241054f6b84be0bf27b4c08704153d9e17582fe9ecb1ba43584f638d661b7c338488b8116038c11e8f408cb3196436d483b9076044c08c89109077222c08e883a8caf1b7c32b4f6188ca11fa7afcf290d5d19f633e80ba9daf0a3c15046ab8d563b5c13c4f5d88961812783c0e11e0d3d6e20680ce9eb310642824f5781be1a7a7aac28f053d3d4e05d8f170d593d4637886aa9e9f02ec7928f0a9e9b1bbc3514f4b8dde19827a1c0631e85195603086549e9303bc7a3c5170329195605d86790caa1a2409b4f2d8d5a3cb413d4f4580923b527a1c03900e519ae379866a9e133c2413d4f4180a20292799c08700c60674799820d0d423cfe37986ac9e4b3c943514f2380c63cca45fc6750de219a234fc08b008e029232dc8bf037624aa32cc0bb0cb619fa327c69f0d4e193c32c865d0d963c8a79ec67901753cee05d86750cf2193c32a865d0d8e3c8e79180749e731bbc3634f37860e3ccc1b08f358d4e1b7c3654f33833a074a798c30b06cd3cbe039800302653cb637986b69e57024420380ce9e4f3c9c05d4f298dde1a22793c6891e4b1bbc33c46bb8cb21aea791c00706c13c1e04581751e0d1a1637886849e431ba434b4f1f871a0d3a78ec17f02653c6e378869e8d271bcc34946c38de21b0a78cc6931e2f1bcc33b415f811a057a09ac0bb0cf2195434481348d171a2c37486a49e2b04cc03986850de21972340c6f30d013c360478f0c9da302447684f138cb21a9a788c5270b253c3e35380bb0cb219f2786c26504393c2e0ce81d09e1302ec35a86f10ce93c1e02780a49e0b188c31d4f0388360f9a0b0c08d02c13c0630f86289dff172c32241af867212320d6c1ad035e1872260c4c10c5d3bf6310857d0c4d3bee0a381669df3187c31e4ef7834e00ca77ac46509a13bce20d85fe9de3041c30e4eef8c3a00b4017853c9ddb06cc133821a9dd7099410c4ee984ee0c0a773c263043511861a283e688b3116406184609dcb006c017834c8473069411c82189dc704040924ebb862a3aea770c091081e0c541e54edf81fa049276ecbef06fe2f7276dc27b1db31a7c76bc6f10d693b5603380e701011b263648ed38dd21a2a0d4c0c7019600ca0d3c1a703521872768c41107953b3e03380ef073e0202766c0e703193b2e2ff860704c23b2620c80ce9d8f185c2544ec581ce019c1ce80809d8702fc0c94ec192a60b744cf4ebf81da0a2a75ec6f10da93aee048840f07853ace048830f1d653ae6204806d071a0c341ba4eb78a2a102c2824eb580ce03ac1cd80809d670f7c20383c29d630ec42674eaf84ce0872756c1ab043113561d884d488a7110422980ce9d5704240ae4ea988da11bc0194ea78c56183414f4ea584ea17ea751c27504593a86214842f1505) (q (ReplayFast.packedGroup 6 0xb24363419f82ca3dfa0a7c14f06ae35520a7c4ed06ae34840e98c4b029e381c0cf81a117551076077845a834300dc06a8181010a092403184c90d423c4c33586650cfa01d41f883770ab636940d0809b079a107470a80ef08b63e1470b455b806e0354789866500ea3c6c35a86a10ca619ac1248199045606fc377827b064e10a41eb44c9830209240e881d5002206646d281a101aa02141248063099219dc349855a899300dc06a84c90cba1a442adcf550299132603a8f411c2d06860b181650d6e32aa0cfc69701aa0924020819904560744350866b1f9602620a7ce07058233d40c080fb0492053c7c881d4829f0354124818101f6377c5d58f15027632ac7c981991b4a385c0cf81a10dd6386c0b1855d0ab638347d98695029e127470c84c90c293ece79481368dd7064425886ea9f2707447c8c6a51da604da6efc2491bbd1ade07e8f7c86af13b40ce824903a60d5c6168227041a19863578f4d1f3d0d5e0ce82490d6e084410682c9044e317a0e9c4ed1c4e074c27686611a422eac1ab8d549e6f3e0470d43578492036479b8e07030202147f18cab01f20d5c0cc8da51f1701440bc8fd69f0b144c28b8e1907ee38527a0c35b1e810d5e7f18cab00720364124806303a21a8478986650cfa01d43288e1706ae3d062508e0c9e6f381c0c08cf51e2a04ec65581751fba0a5c161466189da074c3308d71033a09247cf86a11e7e08441648d168cc30674043824900c619845e68d2d01b23e7c3508f131e9a3cfc332820d04463c1c65980f900723d0c3288075027634047348f371e7a060c24f8e6a9e6f0d5c79b466181c206741248f9f0d423cfc108820d0592088c1128d1d00a20bc60bc80a483a713b4713866109da0bc46aa8f4103a634b27bfc0f91ec93d060ce82491f3e1a8479f8211041a0b247bf42f189da0bc41608f411c0d198627686611c4f389c6918dfb1e170944705c2c9033a1b1e10886b78d5e3d340e84661808e037c2768063049219846908e07010a060404083770d6e38140ca86c70a0e1aa47898f1b1c361b6c33e86b51faa386428a8e150be609ec21d8223079a02a235bc377049202d406e8e151d6a0e547058e1b1c1a0c1c2ae81d50d3f3cd41b0466189da09240ce8f9f0d423cfc108820d044a1984164869e8cc3011c06f8081010e3c2a276cd1f1bb637446ea82c904a213b4623822701aa083c3578f3f1eea3d2c35b86711a9a37643308b97006e1bbc04c8163031a03bc6f4827b085201d2351c0fb026d198662380d51ba2089c68f81f31d9a366c0b1819b0d4513b66ed8dd11baa3e145cb8d4d1fb213b40ba8ca689db347c07c80e109da33c40c082c90cc13e167d68d4c8d57091c35546a384a21a8a45fc083117d3c3e0318f0e9e4b018c7924f3b81123cea7c0c2491f15193e032864e9ecb09447b246bd80c61af2105c08704153cce0448f849e6309547c946f387fa3cc2378c06d1f651bbe0418f908ddb093c79946eb80aa04ba03ac05f00e901ce02f807280ef017c03b414d810a05320e8c06303a10276041809c841b021c106414f810a053a0a8c08502a10d8e032836286c301941b04099810602621afc06506bd0d9e032836686cb01941b241d580c6075209bc061026d04ce0308132876702241d9409b8106026a374c42b07ad08460438210876b02241da420f810e083a00ac6ef00291a76377869c8dcf1bc47c0464d8de21932372c6f10dcd1b3e37886ce8d831b0437646e38d821b92370c6c10dc11b6e36086da8dbf1b7c37546dd8dbe1b8a34dc6e90db9194637986508ca71bcc34d40158ca60052328c6510029193632680149f3f018c7cf4f1d81f6018478e4eed811e3bb2773c08f1dcd3bae0478eea9dc701547714239811e08e21e1c091078502b604580ac8153022c05443c581220f121e4c0910791088604782208433023c10c421b811e086a10ec08f04393ab60478eac843f023c10f437580da0dd2040c0670101029e04580a6814b022c05240ab811602aa755c08d1d550576046815c82b702340ad4ec5809a3b127f1c1751fb13f861368f5a8d571aac1064f7f9efe390a79bc4a11cc93c2e78583770492018c05a80dd1cce3ad41ca8e631cda39942ae8f369e173c2c7214fdf8a7200ca7eec04f02493d0e06c8f429fb705e47ecc0e10319198601c80d900be021c0c6819502c6053434a86ef0cc201d46f584a10a2e37841c08de89faf0384045824101493f561fb84011c2a0e5470646ad897618ba353c0630d5e1a9c3564fd3844e316a7e7c0f501fa3d94359cc3902ca325a351c0870592084435986df0ce23d94001809883a734a40ce8087049607cc68e8225041a1ab437986b70d5e1bbc351804701be018c12580690102074c7e780dd1b0a3f466c583950aba35f27e7c24b04f6362c2ae85f31afa0e546c24fcd841a1acc36f86711f4602627e5c1631d993f26113822518813d96043818105923d940a64fad82f23b327a0cf7f008e037c12480671e66020473483971e8239b27bfc22503e636da7b6cdb703e6390a7a0c55d1cc93c2e02380e7033a092403381f31b6e020473682251e6615741068e650d5a0e543798e670d6e17cc13d46979b4a07cc70242f184960bc434b8d2119ea060470280fb1bbf018c7bf86c780c607cc7d68da48d2f092c34b819d010e018c78586a30dde) (ReplayFast.packedGroup 6 0x31b27fec1631ff93f060c08d709b37058c7ab8b7c97db0024130824f033a021c03181931b3614547668bcd17da2fa41648181080a3d4a6cdc00904c2021c6cd8fe71ffa2f347e08bec9ffb09fc7ab4d9b801231b411f8d9a9fcf021c62f8c751f830b240c083f91ea5366e5f28f5718d9083e1078d4c8d230f3404d420f801237442118b971f82311c107869104be034c01b80ed1b3602e41298df100e6197c333866b0db60264111828b0bd617f46f48ddf1fce10e26cdc0091ba2108c7e08c471b362e5a7e5c5250a8d37be01b80729b371a4406986bf1b3607bc6ec469182c6353421dc0ed0319083e2118b971f82311c0698dd11a3e376c7d88d1f1ba2108c5cb8fc1188e034c01b800900e6353407681631bb60604164825101a6017c042865d0cce1a447a886e70db6084410780110446025c0a884c71f960a2c2f58def087637a42fe8df1080a37b47e6c515032510ee1c5843b0a0e064a7e5c2611be20fe42028de91bda3f263228eb69f833f6c6a64fb19f6219740398003000a3d927d8c2c904a21a447a88ec90022084279bc1ef1b353b2616481810299108e2118dd89c6f097c7d841d3833608340e981be9c67179c2f28e298a66169a711c4b308d206ba6eac5c7019d108e0fa80098012108c7114d5b88023c3a691c0590699108e00484231c09053e20c814e99f30ad430e4cad849215642f785bc98a309b47644bbb8a5a169a34ec5330add108e00484231a51053e3208fc08013053c7e480091baa1a746ad46bf84521afa34ecdfb1a460214628869d1776034c01b8f37195a0abc67c817f01f638d40bb819d049e018c0c8818d0a2e144c0618e331c6e3fc41fb865d1e7a3c3c03a80150aaa0ddc1ac830506ea38a279bcf3702760abc67c4f37806e034c0ce824f00e619747a8820d042208a47aa469d9bf6093c62880e703e63b340ca8dab02c608a435f80d71c66145c71a4671851e0b32004c00904923f2434e8d21185a345c0ce822701aa08343578f751e9619c479b8b6b006e01d43778f2d08523f340778d349e6f07cc7668d1d02c61afa34ec0090492018c7e4814f010a108c6258d5501aa1a745d58fcb19ea385c24f84a11c3238340c18f369f9702140bf8e171e92312c01b8e151f963fe6373865d1ff201d27e5c3f11f0a0fe41fb8e1d1f96386234ec0d5049207cc7668da502c606641158041013219b4338869d1e9a1aec0df8fb504f615cc70d40099a3e00246e84fc99f923f6c6ad4fe38812116a7e4cfc91fc53fee1ab8f2e9ff30e2c70d4fe39fb635527e4cfc901c23f8a7fbc30d06993fd6018834e9fdb3fc432e4fe38846345a7e9c00706bd3f2621184ed1a2d3b6e12485590bde3b6c7da4f898dce3e227e0c26d0bcd3e4e0ba818c884700240ce8087029e0b9421180d91f923f8c7e484230012053c7f680c101de03640ce82471f26394c62d8227006e083479686af1eea3d2c338807508521bba7c9c0d9033a091c04382e5055e3e4c638c19d00c6021c6368c2702fe03ec6378fc1058e0bf47cf8f130cfa0fdc1fc8fd318e13f0604382110d623cfc7908677029a0fdc0b18fc118e13fce039803718b53fc60ce8fef9e3607427f6cfc9084600240a780d9033a091c7e68c5b033a018c04382af032a309c0bf8c6f0a2e144c6368c7107ee3fae33e8fe99e2607427e9c64118e93f3606c8247010e089c01b8fcc9f9300240a78fdb1ace0abc67186ab82fe03ec7c88f9e8d4f069c0e6469f861a0dd234bc3e51989108e004819d010e053c172869f084630e411380d50d2d108e21180dd01aa2cac6368eb518c6316c0ce824703e63f24620820d008a1abc34e81bf0a8231ca211c19d010e0b942118f931655108e17280e708461aac02580810d4e394c1ca8fd31fa3392c37646a79fa6067479685f31cb1108e073819d048e0b940f98ecd1f92058c1068f750ce21a9c01a809908463102353c6a701011a7e00482471fb62df406f804701020ddc7e880b501ba361475a83951aee362c6be83070aba1a7c7914fd19ace037c0ce81f31a8a362c11286ed1e5a3f442f98d849c9739642ae8e4a9fcf141c0ca44238602108a7f2c19d010e394c72c8cff02fe39541cb8e4b0aba0fd47874fd1808e3f440404fe398723e4e11386968d4f06747e48f2d048e08343768f930d7e31cc35385f3008a31b475a8c629fb309b47ebc417019d1aae0ce8301010e108c355822718813f5622486069e5b091c796820c9f9719047df4f1d9f3e1a2c78e4f939b8a17cc2ae8dc1072a36ea004c0091a993e3e7a580729e830c341a74e2781ca0f940544ddf871637ba375c19b00760834363cf8f00e51afe020819b01323d8c1064423810e08940cd86aa8013053c7ed8c4701aa089c123808705ca1b1c6cd8423194e059401f80990cda19a47a58f51041a002435f8b9700e604ec6788deb093e12846f68de10306100437344239bb20b9462386c71b3603541138247010e0abc0f98cf1172e01840bf80371bbe03bc6f48deb0dd6058c04c866d0cd219c47a586e70d7601d4211827a9bbf00dc03080d5044e091c043818d032a058c04c866d0cd219c47a586e70d7601d413d84231bd6145c6f446c781aa089c043819b0d2f0c04355455b86260c4430e44ed82f20632264c4fb0c850d5e32e86850265074e34e86ae829f13b40a78e268343))) (q (q (ReplayFast.packedGroup 6 0xd7a107c00901da083c6f483599f860652107c423172e002403b820f194e0d6462380ed031a058c79b8037045202643368f4b1bbe01d2107c0ed00be347c07c813b1bb233c46f5818d032a058c28b85131bd237b40c183f7041e0abc6ed420f810e094478c40b3810e09441648f5280f33cfc108407780f2034403b80b31756034c6aa84ed189502ce004835d00ef01e40688beb01a601dc68b84ed185901de03c8beb01a602cc10780771c16317c62d82af1e3a309a057c2230aaa1bb203bc07917d6036c059820f001202bc34483591b0a359c0f78d45007601da344c0af00f2083c0ce80b300120d646b882c904221abc794868919c603f40bd8fdc86b308fc78340af80f22fac1078009015e036c0598fdb192e361401c807784be362c1ac8fed00ed0d6604583830de235f2182c55b069902be03c8beb01b6083c0ce80af0166018c6dc8d71192e361416480f9007208443578f4b1e9a005418280771e460ddc1ac855518c635f26dcc07901a213b2631c40906e92fae0048f6d00f2083c0048c6317d532de0bb818c98eb11a42464c6398c640340fa8d6703ea097c0ce80b50166034465b8ecd03e23fac31a82e11d7e17ac7cf86a10d523cfc360820d0b7e36e463a82291b8d36e62e285d10e3a3ff265bcf1d19fd318e6318fdb16f9318e8048179047e3d5a5f6d00916f92fae5f6820f00f202cc0049009033a2f3416482110d5e3d346318f2317d615745ec84a117cd2fb65f68009041e01e40688f93196e2f1405981f11c16317c6db8e6d01ae010411481d31cce150475a8e62996f067405981a183ea06825f6c20f001201e40688bed196e366a665ce43033a340265bc20f033a002403c80d117da07d4632cbcd1efe2cf2631c19d179a2d4416486891ebe08425f6cbed1f46359a5f6cfa303ea2df203cc00900f22fb46318c651c0932962e8864298cb34841578cf501f605fc0f78ffb1b49318e03c8e0500f2083c5f680091a42381c6318c4b006e01cc0c082550cba3c6c78a8cf503de369470d81991f6a157470684a11c2d318e7038d2101c6022c12a81811e2a33d4034808500c607bc6d28e1b03323cbc32e8f1b0dce3ed41f885591c3a09840674bed80f200245d5835d83ea381203cc20f00122fb41ae807918c91a5e1fc8c74847b19741fb86e680f301e411e824f1fe219747f9423d855e093c7f881ef0cba3cbc78e8cee80f3318c797807300f200d401e8039194a038c6d9888b047a02a40bd8ccb196e0e2c34b4ca586ee07bc6dd8db9194a3714186838b1b86370424583e5069936ee0f78dbb070637121aecbed041e00241ae8c6598ca318c6f78c2c9cd714540ca4c659a2e038c0c6817518ca3212326c4fb0c8d0d765f6820f00120d7407180ed1ae23f04127819d059219341084d019ef2316a375cc41033e32921aecbed041e00241ae81811a0206047e0824f0dd63c1c6598c65807231921aec20f17da093c0ce835d0c9a08441648d0198be00dc632c07318c7197478d8f9e8c9b093c04380630d5e3cfc7a58f4d0cee01cc03c8f2307e200f401b837706b61554631869f18c90d76004820f17da34047d8824f0dd635c40458069049e067404380631e0e32cc07c803900e6197478d86e70c9a3c8c1f8835d019e39941308e6f094a10147354fb1849e0674043806305923ec410881630d5e3cfc4458f4b1e9a19dc797807300f23c8c1f8803d06ee0d6c2aa8db90d3e36ea7bcc19f19613406127819d1fce34041648fb10422058c3578f4b1e5e01cc67780371ef13f9e1278fe71e293de64458c268dd7088c11e86eb1b6d2fb6107800917da3de47b64fad8bae190a7bccf791f5a403678e8b5120170abc5e2500185be06327d6cfad200240260fa8d66a00b14b42a65001849e07d476681630d7e07c46d94fad9f5a400480250078b8a1692800c06704be022c06783f1049e40040c18d8918a238dc20a8d8d1b0a35f42af8f230d521b042de85ed1b154006033825f01164002801c2230bfa0a2a800c0cf07e23f3a7ffc17f19c53eb67d690049fd70b7c17e4fcf849e067404380631fd5395e0c18e5697db00245f68f7981d203b45be4bed80122fb47b6cb6b1c8f07d46944bed841e00245f68e471eda2df412786bf03e207d46d94f6d8126093c0ce81630d662df46b88049059208443578f290d12338c7e781249c8f093c0ce8fa31c8e06860d08bcc9c8f093c35f8f0b1ed92fb65f68e4716fa0024802820f00123f048018047049e0674043806305923de410886af1e7e3d3433b8fff03ea02047918e4b072a12948004fff83ea33fa723cbed041e06747238bcd16563d9407c8f931679391e107824f033a391c0d08c5e9c8f2fb4107800903ea3b340ba8d9b9c8606747b280f919612fb6004820f17da3ffc6cd8e47200b07d462d4e479f82058c127819d010e018c7ab8223041a3cfc7238676a00707d47214e4780ce022c1f880ce808b093c0fa8db31cb2391c2a0804503a540060fa8e5707ee394a7ffcbed02c6083c127819d010e018c7668bcd16560b240c0808b04221abc79f8f290cee1a241f88b511ffb01a40674fe7830205fc6804bed82c6083c0048bed1fce366e595823f1b353f9e7e08261049e067404380631fce3ff462f8c750d660b2402482111e7e19dc2018c65072a02027f3c261049e06740318ffd1fce) (ReplayFast.packedGroup 6 0x3da26c2c059006535f60cd82291ed135de29a861c841b091c0cd8225041935c6201855706c1359e2f8827c9a8b103c6a24d5b896212dc1a6412f8a4a1512094c12f003604a26aac33b0a993536235848c9a8b0c541ba4d3b81ca02a269cc30f069934b627385089a5311ac2474d218c1e11f268fc46b092534761a28492892311a42484d0b867e1252680c4510a4133fe30b854f0a9a0164188834c99eb07040194cf188d2123a677c3450aa1338e29685a099b30ef426d4ccd8a5e1532665c5310065332627384d2998b187c3154cbb84ca0bf265bc47f0c1618aa659c123092532c6298852f006532ae23584da994f055c642c47109b931fe27d851c98e3174c2e880cf0316115c28e4c658ba6033a62fc4b10a35062e0c580ce8ee7084c2d1473f98721cfc3b94c5b8a5a153a61cc085010e309a616c4ff0c8d309e14782d097db02240438bb697d710ac1ec4be9810a020c0b4473f810a020c16f81690e7d2f3e2058457019d2ede2938596972f018c3658f391e263cf40068fb48ddb02241ff86e68dd7022c07080ce8d7f014c05342f385920bca358c3c707960c3c1f7443b81de3f32211c30b07060d761b082599f4a01d20e9c1d3176e09645e0435981de3eba18ec0610de61b2409b4211807a03641c48074841f14cc2d041d3849a092c5e741a798720f546bb41a1808e029a0bac47109b505be082815a826714cc2f240b38bda155c2de40af8c3a069c019852f039901e60c2813280ef11c427984da80e303fc0b7815a808b08940cd8f2c8013002403b80451ba23554702821106ba2eac655813b19ea385c69080ed032a144c70c81830a2e385406d8f85195600e40428063055e381c12a8ff8808b01dc004820f008a034403c80db00e2034c0578d851872359c0ce80b3009e093c0f78d8b1a8a05ec05280a704460f940e985411aed02ce68b80b3192e05d41578d7082eb03e40898f64815f02bc0ca85171fb631ba057cfdb18d901e621d8079008a03440578f471ca902be03c804501a213b42114079841e093c0ce800917d201e415781a080f301e402280d100123d1c057407982ea00245f6804501a2083c004835901ae1ac403c825f031a3fac0ca8513057e190c30d8619052a0a5c5e28c5b00ce3b140458047019e00cc20b831c80f32f140688423008e02041cb80788d630d6406b80d1031a05e40fa8b2a82eb05d400444239ca6035c62d41759caa02be0fa8be6808b011468b8045041e00240ba84230d621afc7ff825f01e2093c0ce80871b12361c7e78b9707e2101437883931b1a00ac2fe8375015e0a2a358c6b11ffe097c0788fcf1b0e362c24e8d7d080615746c690030dd9108e107804508451a762f3869d0bc90e5629d8fde82eb108c1ca81750d7f0abc6b341759ffe05d47e7439588460e54358c2af093e39521cacfff072a3f3a357c5630c39108e7858d70872b36141fa8d7d093a361a0bacd8507ee3622059cce30276325a022c045041e093c03b800901660e546428d2901da06340b1817503de30b435f8d1c872b03b409d80391a52336469b81950a2e144c69a8d39072a0abc696439587ee093c031808703123cf47a58075071634ea059c00900ee083c02280b3042303b465b40b381da0e54059825f18ca0632059c6eb08460e54076824f033a018c72182c9030202cc10883f10d623c843578c7f1a011bae1ca80ed0dd6065428b82af198e04ec68546eb81da093c0ce8063031a2fac0b1808b03de1baa5f5c6af01da06340ca86f102c6145c28a8beb1966332465d8181080202ca357c0ed04c206340ca81630a2e14543578beb81f23d9473446af996633346648181080a02ca1cac0ed049e0e54357825f031a06547f58beb18b600dc7f8865d00ea394c1c58e5897d72fac12f808b184e3ff25f5c42319fd1abe1ca819d1c862fac6804423827632c21cac0ed049e108c12f818d032a058c7ed82af03de31c41ca817f0276331466385131f9e0fdc6644423849e06745f584231966317c0b281ef0d5d108e076818d02c607bc2114c7f81160634067806918fd2fae07684ec808b011421dc43b16f92e5e6c58d7d1b1215740c18d5a80f3093c0ce8e4b1c863c8c16480790d4110ee8048008872b1afc6774045841e093c00480ed172e332c653820f001207c40fa8f451d6a0e5421d817519e22fac78580451a3a08a46164cf181da097c0ca84510516088c7e84ccb81da332c0ca851717cd332e72380ed0876058c0fa8d9b04be31967f581950a2a0b8475f85fd0c852e5e00480ed041e093c5cb8c65194f06340b1817516561afc5c581ef1789319600481f503e2083c127843b02c605d462d86bf1b65311e27d851897d7093c62f8db71cda010411481d30dda15042ae8e63072239925cbc009041e2e5c5e28009041e2e5c694800903e2019c1078b9701da093c0ce826f0876058c5f58ccb0846097c7f582e11d7e17fc2e885c5019e0bfc3cd4beb8012083c5cb843b02c603b4127808b008e02047f28beb04be3fac7fe8195184f0fc427e8e571f9d2fae6cd820e972f2e5c5f4c1f516d52e5e1ac80ed033a07d40c6819502c631941578b5102fe2f9c2898be907ee3f3a375c4230d5f317c35f8db688473d9437580f90d7e304a1accbe503ea394a107cd4d08462e5c004820f01b637a40768358841f083c6ec46898d9a)) (q (ReplayFast.packedGroup 6 0x19c0108017004617f409282e103f212bc0e689890a9a1864296866f05851c563918efd0c5a1c642c18714a0bf2b745c1505d8a56153a82dc57d0b06201282cc61709553c5612a8f14a0ab41641bb8a9f207e41541be9052a0b30ddc1c4838320b13c8606580bf00da3a2c741845f133a3c8282cc06d20b1412e825837700da414482a838920b3416456e8d80a0b32a7c036903f20af2b746ba505580da2b746c1505186fa0e0c828905395ba35ea828c38320960ddc54f903f15ba364a825d04b209f0e0c826cadd193d3e7618583fb019615544ce8505098e3e741b3504b80da393e56e8c949c93393c1c18e5c9c8b39141c4837d1ca1391672283831c91412668a8165186d411e036806919c204ec64a4d1d88d23472822c61f0c71410e0ca8b7aa0832b7481b503f891613127cecf9d07652a360108a8d02b940f6590816516b540e605f8195207140ee0368067207540e681c9036a0772d141bf8b3a86bb004c002835c96b301b4034806716b20dfc5a7503980da0e2c1c08d82a06f01b40338b8306fe2dea81ac65d0d860d7a819c38106fe2fe2815c11909053f9e0368067074d3dee7bd827a9e43032c03680691e4214127c8c2e505853dd60358d509ea701b40348469095504ce2b781330ae13c8623884aa99bf323c09d8cde9dc3093c0ce81851b733e447da4b0b8042005c0954add817e065255dc303036e09bc0fc4a9f858a18c2548c17d151b0b7c0b0499d80da01ac2e585708e6b0e0c687471593121c52386c7350e192626036806b12f714ac2b7493d84923c3a327c64f1f6924de0cc82571f69246e246812a9207011c06f8080912b06a41ba4699882e0dd2337c6410bd1082e18783c281330b241138099029a000c008889481331a647908f750cde082c0028098912b091c6dc46a382fe1a8a33ec061030e19f243fc4730636187240fc057069e0d4c24583a6903b061409b47ed869601542a840a38c9a0b9405187df060226723efc2f70c991d0e1728300824f12dc28c8ddb08a5028e32684c904da13ec310860b0146049c408880f1616175c0678743126e062c7f2851b0a3a2adc25b844d14ca3fb454647438c9a1884093903315b20b943068f52824f193426480a320660b9430685d515ba049c7a9893c824f1934264826d0bb6175440e881f019e13ec305818b1fca146c28e8abb096e11345358fed1521028e326860d05ca39b481984c90b5613ec3108127018610342ed84130a3a262456c902b031a2a3405183ea824f3f94326858f2066132413685ab09f6182c2f18ee1024e022c3f787e320561f4c1f6871f863e11f2093c64d09f6132413690330b1e178c7708fe50c1a0b9473685ab024e1f7c26485ab1fca1d0c170871e8fbf25ec81589688e872a7c8158a7a8e3f13242d587430c161c7c3afc11508fd1d0e44a902b10fd1c7e48d902b1205049e1639035089a033c00b80210fbe1d7c3f68ddb02c20b8428b81270e861c7c0a38fe6a06b14741f586eb01c21d7c170818c9dc30f2c770853508e633e425750338c9a0b9427d860d190a050416750318826166418d83c49fcb13ec264864d09623f9428c82b508d2129c246902f8d5e3ae2816c18b0a3940ae3048f6c910f221c41b81191219221e089811d110d1c3637d811d0e191cd608981190e6940a62e58642a04f1884313502588d21872319c2c50c65408e2938542a04311c426d8d45095d407e19385830a854076295854ca03715dc80cc5250a8534e62a7854d00b234e280bc09707b940560198ea9091e04840c6501389ce133a808c331068600ca807c053015938a6048808f1c5140360698037117d40261b7856ea0070b943224fff8aee150a624c22b18913fee30b84ae9ff3024404684de9fe7093c3734ff18856142a7f6c32508f93f9e08a8c829fcb11a427d84a89fbf111c2904fdb8b8618027e8c11905413f36172864c9f8712f42464fc1838e090a7d8c11305410ebe2588cf0875b0eb41d78f169f5f0244045844b07d53e9629385449f47024404684f709bd3db61d885928e6f02440468f6c8e1f1cdc089811d0e1d1cde37e81190e6d3e4e7a287f09f0b081c1d88da49eff11947bcc11908fd3db623584e085a3081c168442387f6108a7b2c52b0c393d7e10385949a270244046847109fe138a65ac091011e401a61acc351a25324665a816518c130d6648816518693d4e0a382ce9e8f117c1f54f45812202347de4f3785d63be2796c5ab0b493c7627d851a9e33059461d4f0b80a602a2783c5b71e0939b610382cc9cd306c40d9861c9ccb021c123867c9cc734ec17080a69caf0fec18583671f3a0ed272ac3ff0616157c1b34e5381120ff43734e4b84aa062479e4e4785b2056a721c0ed019d386612d8235034a0862705c04b010115262bb85489c0b160c2bf8a649bdf15e42be857514b9376e0348dda9bdb149c2a34deb8c2e15ba6f4c3d1079e303a6efc27505fd376e03684ac9bb3105c3214c7981de038460a4c6d87ea0e0412cc25906c91a5e34b8c7907fe31b218bc49d062e190c2b183749b8f16440224dc587a2026a6e0c4cb076536ee24e856a9b73089c6dc469787e61a5a6dcc0991ec63da26dbc17f01f60532348c4b90c5d10ee06980370876145422d81630d2136ce2c885be9b37023c13280ce9b1b0364039413580c204d26c4c227033a) (ReplayFast.packedGroup 6 0x379473f82491e86197432f866b08761bd474546ff804a005c1ef8eb31a520d3237ac1871ca50d5e03680691a0d08f62438b3500f219b4276806d00d61bfc09d80f70dea2b74289823d0716378c7158e851e86061c1ab423d827601b4035805d1bce3a1c7178e8f0492036c7a1818704791bfe03680691729194603c8b3500da39dc33686508d8f09d418146818a2a376a336c51715b9194659e838707123a1a276c06d021a0ddc01280170ca213b473b834d069e123c30b81ef0a9d194605f84ed031a0b840368cc1019202fc145844b15b913b611f806d019202fc034802315ba063428b82df05c208640f78651071634146de8c6709da383a328c06d00d234246df8e1118d613b609d82290dfd0c8666083e51ced08fe05f84ec80f32cd4243806d1aca01e46ac8321047e01b405f801701522f846c1432180da01a467080f700d6352c086904700720ddc02e8025002e30dc04180d30d8e2d0c336809b079a07bc6a18f2f0332197c32886810642047c6ba847b06992d0e0368c3701a604348238b428d8f01b461b80d300d233840358d4b021a411c01c816320921b1c6b781851e291b1e010815b058e01b47238d530d8e08a40f78d428d8f01ac0368d4b033a093c06986c71ed101e6243806d00d2338407b806b1a96043459a904700423d0c124865d1ea21a1403c8d6f17ba058c5fd8c372092391c0ad8d53058e36225fdc487166a01b45ee816300d2338407b810d208e01ac6a58f430cba1a1403c86650d76092406c80bf002e0294111830104f12f861c583891afe0f946ba4bdd80da01a467080f7021a411c0358d4b1e86197c340866b01b200e41bb811f08f62f746bf8be11aea0e246c14be180da009400b834d079a0f9404d8c3697bb01b41c58d82972b34141c58d08968700e47c74b3580da019c59a8b7a9677021c0ce8650966b2b74036806717ba145c0348b4f0a262f7c0c38bdb07ee01ac0368067172a032405f805d004606340bc82df05c22ca410c808301ae3d3c5d446ab8c2e124a243c06d00ce121c59a8b4317c21aac59d4be180ce2f8456e8b7897c3019c1bd905e97af41342624bd380da019c5e98be117a12f4e59c8bd706f22fc25a1cb35090e2d0c036806717a62f445bd851717c32f6c1c28be097a7019c5e98b790a2e2ce45eb4bd380ce0dec5e9851717052f4e1bd837900ce2fc25a2c06d00d615ba59cc37f17a52cd659c8389166a2d0c5a2904b0a2e01b46c14b4596720e241c38b3520cd2cfe115809c96732cd4243806d16722cf673a838b1cf12ce60368487166a415c0368487166a2d0c28b8d74966b0e0c1c0837d090e39ec5a1837d090e0e0c82885171af51bce370868e890f2d0c1bb80cb017e009400b8bfb090e0d342458b3507020e0c3798cd0966b019c1bb8025002e0d3424580cb017e40ec59f86f39ab6116a243cb430a1a2fec5a18cc3090e1bcc1c18cd10a2e327a379c067167e145c59b44879986121c5fd904f00ce0f34200806b00ba2cfc59c83df167a0c2c5a2855d0de61b1436883b3098e132c5468b3499872fec033838106fe2d1232cc659086d2fee036806717f63c8c65e8cc316753c8e2868b429dbb01b40348ffa97f72d0c5fd850d00da145c64a4e4f85be05725fdcb4300da14347274bf58c3612ba5a1c48709ca376a337c021002e19ba24bc19d1e1d121e5a1849717ea121c5fd83831b2533561278d7c890f125c5fa806d1982121c24b8cd500da14546c04e83849e3c8a66ac06d1d152fd624b8bf500da019c76e8bf697f7008400b817702492fd6243849717ea376a5fccf3906cd2fd60338515170119be1708124892f2d0c24b84868a1b122c585449789622c2a243cb430a1a2a7c7418bf5090e1fec24b837d0ffe15f41bb903f20a5125e2868e83090e1fec54f87ff0afa2fd45a18377019602fc035806720c22fe45cf8bd7092e157c1bc866f17f5121e5fa8e830a1a2d0c82a8a9f0ffe0ddc06580bf00da01ac033857120c213142438cd517ae0de4337cbf10cde117a5facf531d06019c8258bf517aa0dec5fb4bf58a1a2a7c3ff806720962fd4741837700da009400b834d20ca3b743165065879a019c06580bf08be0f7c5f3806b00ce2e6c5fb8f9d0aba1fea790c3830c593a0e03680671d063c848328bdd1cef39dc1c48e8ca0cb2a7c1bb84c49e432d0c790905520c9419e0368e86a0cb143454f87ff00da019c66a8be09e4331d4741cb431e42106c54f806d00ce3a0c830c377207d3c862868a9f06ee41842628377153e1ffc0368e8d1e4215f43fd50618a1a2d0c54f87ff20c201b424583450ff2160c74650638c1a0a82830c377019602fc22d8025002e0d34245806d00ce3a0e5ee8cc19d060e2c7464b4380da019c5a18b3b198232f4661c38b198533065a1850d198141362348492998301b46608cc3197e144454f87ff19ab15f48314b4396860e041c18cd319a23354288904c96872a7c03390611685418e2c187fb13121fe2830c067168241842889062a0c3019c5a0906120c740ec59f506186ee032c05f845b079a117c03384c51a3a11a424983df167a019c0358b3900da2cec5a28f9d0aba416c409450d8a0e1432355c06b00da019c5ca8069169e032401080170046049416f82e102e608645b486ab1751143681c850c97a70dec5e9466f81960324036806b00d2)))) (q (q (q (ReplayFast.packedGroup 6 0xb74837866d12022304779904b12593bce0dd832b1a4334842a3466da09619b26bbc93b11731884315466d85ba0b7c837866d075622e483c893320d6412449588bd878a0c646bb48b99f420eac47e890720923c4483583c50b5623fc18d856a8cdb0eac45c88bd0cda3bca829c2df20a541e61958bb707b608a45a95077a0ba15c40f18602a0eb06dc82e507388c641c60a084dca0df0474687506d8ad617fc18d903aa09739e4825506b8a5216dc2c94ef39e2216ac77983d6a0d311442ff4deb84de37aa833c26f207135666ac821a8463025c1185065812e0f6a830c09702d1417e2d58642a0b7077c2b75057836e154a82ac2a10c261202829c62b0c16187c3168ea708fa15044995051863614f2827c3010b563a3a825c3c52093101c20985fea08f39e41e24e11880e3842820c47902b2137281dc407078940e620d8606a06f0bdc3235033823a32da80dc4270a1d3fce2c18f009aef0a4c6bb4fa1862a103c1e243a1874201341d34f9d91c20ca446c4f8f812605a27a9c0911d521234247830f024200ca7a7c57f0b0623da7a1c3cb080e0fba61bc0910066049461b4f338afe16045364cb3868e32ca038c0710a353c8619c8f2101fe124a797c3df0c053c8e01187c68f0b008c3c247bb80461eea790c339024a124a78cc147184d3af60128ebc9e2b11cc0194eed84de0c0a773c44b0a313b0e0ef85709d7b032c1e54ead86360f2a747c2e50c953a2e08e8ed69cf30c6c73c4d5984b63562742c1b3034a153a73fc617094d39ee19d901c820b04140ae4e79861e153273bc57f0c5939d683186269cc7104c43f83ca9ca714942b985429ca3188c2d9863894cb16bc2db8a649c9b047408c88409c9711d430e4e49898a129a723c475027212ba722c11d023220b2717c0dd1f1138b622586b09c23104c3024e0585ca19c245dc8bb14d537ae20d86049bcf03240194de5823a11fa6dfc44906760e8a6dec1b7054936ee08e82a09b1b04741524d89838e154a6bac8f90afe23da6b7c1c70a9d359e13386029acb0474241473180461cc23d5c0230f55356e217850e9ab3099c3004d538356098c1104d43850a181a687c47f1a13184c1504d07849633f606e8f0899a3099c2f2409984960262661c575204d3306193901a98db03746b3406380c6392a5cfc0db18d90c760c3831c85e7094417940b3880602ca59fc619173d01060208b3e9677018c59d4b3987062ce2648c5751c0931ae12f8e4298d30fec7994c678ae604ba3ebc0e51cc51bbe06986ee8473099411c475984c63ab2041c7d70106021c11887588faf1d640dd87d698b30f1c1e2846b186f0c3c2494bfb83ea180a5f8c55f06b92f862598c7497bb2f7405480ad0186055c1e34bdd803e013c68f83c88cbf14a42cb415782ae197a5e9cdbb0c5d2ece2798baf896e14625cfc2db05ba3bb2178c0e105e12e6e30c856e973303641ae4b9581ca02aa327c41304ce16742f1435d86ba193a5bec4190c8214125bcc47109fe129a5acc4ff1909272e2bf857913952d4e1958dec968732446974b3d9e32346259ac5810af6161457d4b31917629a42d68a6e917716cc2d78a628e6b129415f47158ae616042bf8a668dff297c6f78a588deb066412a81d08343037c0d0466d917222f419588ba8cbf11ac26e465181ae0fe445f45e18c3a156c2efc537006513b60d58ee6890f190c17e445f8072363211fc5df019a178211ec24b01ba17cc75e407980a60292039c08501f605fc78b402380d201cc0118079047a0e0c688423d80d2019c5aa407980f22b740348067004601cc5a4806907020e0c687838300d219b46744079804601cc03c823d0706145c0348ce8847b01e428b806900ce008c5a4407980d2008c033807916b22d4a03cc073004601a41c08734804701cc03c837d07020e0c0118e7b047a19b403c807307060df40118d7a80f3008c11e848700e6019c03c845f0836145c11f445f80462f4a11fc23f06f62de203cc10d06ee2a7c5eb402380460ddc11e8073090e043406580bf00d6019c03c813b047e13b425a845f0ca22dc45bf855d1026416c1a283af08b519461d78adc88bf0ddc012801708be26241a7445f86ee04ec2768485021a032c05f806d00d2019c1e683af095e2b745bf83df08be3e745be44ed804a005c1a8898900d6019c11f84ed0aba2e643368b7089db04643ed423f80ce2fc43368b828047008c03984ed00e60dfc1c08067047e2cc2276c381206d008e81c848700e608f4011810d075d008e01f83770702009400b834d20820f3406b808306fe0fd406480bf00d6019c02e8023206e2e7c2899033030e06340b182e105be026c10c86691fe62eca21dc5c30ae108e6169823886af119423e423d86ae08f4243813b153e1c8a1abc0731e4208f2190cdeb095508f60398067170208f45f780bf031a0fd4035806717360324011817902e20b8416f8b2d16da086404180d7175e093c7d0423d8d022b7203cca9f0e2901ce0368b35047a39141908b35090e01a4036823d19fa04ec03c803906ee032c05f8e510716393428b845b079a0f9462c80d300e6197c335809b02c63b0a190cb3500da392411ec079166a121c03684ed047a38b411e865100f2121c59a835700da02fc00b83211cc633021abc357021a0ddc0368cc118d21bfc09d80d9019602fc036806b00ba) (ReplayFast.packedGroup 6 0x29fc1e5495587563c442d5895507be17fa4aac49312aa101c32d83ca92ab261c1f748c1809e038c05246098c1202744b88ad3161234b4576465b805e007c09246098c12230416f82dd0a7e196a460c09d11820f24187831913e6020a460c0830c1202744aa83ab1181255616e8cc512a9261e0278a79014925564c3895513fa388c2c189ec930f0eac78885ab0a4e165c100816306020c0c172826f130e3cbc4f949878c3611bc0ae82da8c13027416e83ab130e190c2d585930c1218aa4c3c083075625c4662898695070a4c81249879436261c1818293204a148c75382250b2d2316151906d0a8d027604e904b0106231404e8345203a055c1d58a83127214a4835859320be251a541c34508d6124c08684dd0282059a509c5310382153a462c09d118a020c235834513e7124c4b1c10d129f418c31548c5a0960272324c5310386153a04ec08302ae0b7423584dd0c92258c4a78f211b7e027449388c311f206ec7168ded070a143a04ec3ab02ae11ac26e8dbf079a0504163809d130606ec23588c4813b3c445db825302d2059c086811b09260c7c2878ded01ae06ec6be8f630139253e4b185270106055c16e846b208219241d5907313e6241449388c30376253c6f683d50a1d27ce041846b02ae4104839896305ba19241d589f313e2284c4a949f3810611ac0ab904120e6258c16e8649075627cc4c18a83142706ec04b83db063e2f742498191024a415c61849f388d613740a09067209e3c424b1c0830c92055c498846b09ba05040b38113115123166f6906d0549192616e80830c92258c0418157118927be0ec85370369258e235815709ba3c844b189ef07563c442d5864313e627f42c18cc513d927ce4aa8ff3129927be4f38efd142640a46628a1a92c70eac4f78f110b56190c6628ea70c5a06ec2c1896293df11ac26e8141206e331431589870c1205a42cb822706051926041815705ba1924462c9ef0cb7330c6628ea70376196c81488c493df33143158ea712661884814865a8c930b741d5808308d613740a08157208219244f785271e2216ac83d8643096633144f9901f13d927be4f78951012e41ba324c08308d613740a083ab0c923c442d59078a0f712346948057024941e60b38303021a09bc62c84070c05192623584dd02820c040b4816705ca0c0c0868c590826331475386490456261a790c3391e421124249804f07dd41ce83983c50062009400f8c36a0e7030c203818d0a3941be1ed816b20db0c7c0868492a0cf059c0898509116a22a478886370601415e235905380b201542494083810641241e5831906363dca7e5c1bb1f1315dc7d24f73852618727b7c29305b53bce1958329145d0bc616e82f09557101c5554e2d918627f44984deb80b20d426bbc5b70c4618e2665c1bb1d4d2afe08c8cb685e341241788aab88960f1a178d049078e147482483cb05e238b253fc43f0bfd27f60dd8fa485e3007c17849719cf241241e5494f84660f6477985929183417c78848bd8dba1b2a041c0830f572d64336c2d50c8d11fe144860681072a7c23f8083194e245c66289148107020c23f809105ba19b482088c10f560eec2dc88bd07be153430b8619039202ba45ec7ab0b72058c303888b12e20fba2dcc5530a9e0d24665408388fe19b40418a9f08960eac4a785b9198a22f4559494f957e22f455a4083953e020a3f2c50f083629fa041c3ab05ba19b423f8aab0106253c50083ab13fa27e40dd8fa50b06278422489f903763c446f685ab063e37ac3014083879a17ac04185b9998a2af2041cd770106331455987e5155206ec5db8f110a123e946f682030b72143c2758637070a3e2413982fe9aef33144ba4aab957e2ad455588bd12df106c287447f8cda0b7c6df847e916f3dbc303447f953e11fa3a3cf730c0d11fe16e866d116e0b7c0489041118211fc6bb8cc520820eec04883ab127e1d1c83589390a5615341a48033053225ba6bbc9471aee41747cec1b71d4d36fe2258dbf0a39230616f88c09b7f063407686069a43148c67ac1b70a9d11fe08e816720e611fa557c11d08fe120c309831f20ae0a8a4b7c4c512dd230619d844907de15347ab86191b7e01b44604971869233d24b7c471094e3d946a248f58a56416a460c33b07de15342a9861700a202ba45bd06f0cda0b7447a8971116e0b7c46048b785be25c41d588b703763c442d5896f1f3a37b24b8c2df11c123d6837866d05ba25c45578ca7118323040dd8d21063e0ca447a84491faa37ae1f7826f012608ca557c2df125925c6557906f1bd60eac4b84fab823220ba6f5cca7153e24c2557d06f20a529fe181826f0c0d22f629388bd0bfd29e6071860294ef06ec6c64977889614724b9c2891f5525c678885ab1dda18024b7c4490bfd19b681b866c922306ec7e544c3898618ba486c643117b16ac2c9466d85be19b445e891712223e841d5906b121e25bc4868e79078a101c209907692df0eac488906b121e3e8478885ab1d8522f682582dd0cda22f44b98a79012e0eac55781bb0466419c1ec48bda09619b416e83ab12ee0eac835896f117a06ec78885ab12e2025c1ec8deb046525c67d0906d14ed22f65569049117925be7d083ab12de25c478885ab20d924062d5890092ef29fc4bb8ab5012e06ec78883d904663bce2d58dea920309bc301466d85be)) (q (ReplayFast.packedGroup 6 0x17a488343bf85020a2405782df0a5a153c0db8dab21aa0efc0b8830580463d543b541718e6e033a057c2df19fe43b40b88a95203a154c2a68619060a2c0c3008607088a17a47b880c50192076c1618139015d2c0e16f90ed02e24074878830582e2153430c855305be0a040f181ef216d05c677290fd02e2428c3038ff71d7233fc18285170a2a129a182c17105be43b485186071c4e3b940be816109e631320b8c2df21460a2478582811dca43b467f90fd060a426c581909f02e213846de84dca13f05f404690c096070b7c7fb8b02860b0b7c85182891fee0a0467f81ef0a9e18641828019002e2c0c860818b02e213d426e4b0384de42b46628b031ece427a856c30321594306067844509ea1472851c2df21da3fdc8788ff705be0a248798f0b21453fde82e852b03be15bc0e48ff6a1470a041448cff2146072487490c0a1470a041448ee519fe153c30c830500ae44142f4903121d2136c8515105a20e4414851510788b617fa882d0e90bfe136c203845aa207186485b51018b86173c11050ff81820652851d0a5214543f602b812aa1d342f42ff84190bd1439e05f80cb08b5385e103822c99bf13cc6424b7599be2dd22f0c4690bc1384611282fe9bfb0cdc23684929bf3170c2d14dc3844a19c26d5d0d521ca438c0d290e69b4b14b42e185a30eb215b26cfcc411b56089c6d24c6f98de370c1148e16989337e46248d9e9b5b43143014da7812243a2626ccff09b638448234c43988637f462982291b59310e621822504563132621cc43044e369a87dd0bf21ed43e612d821ca1ef11c430e50f58a5a41742e18e190b4543ce16f90eda1da316a878d0c3218a1802877c1a5043d43b62968d3921a943ae1038c268e0f438438350e9861e00ca873c0cd043143868708c9aa1cb14b42d185a70b8e438e73c83c2a1c3339c09d8b80a1bf0c641e150dd889634ea86dcd45186e129a7b8c26d0bd10bce07c8ec91ee20bca86cc41506e9435e1758300a1ab14b467185a7034a431a869c4750215434626d84dd078a05540d450c38c0e430c3004b9f80762e7a867cf551375433685f861ca1970a3c73650c981820bf2863c5a70b92086285fc295217d426e03580c92135389e0298e26a18b030406185e8a187103422d50c1869a0c3472450bf852e00ca85ec40b08b542ee7108e73059234fa85cc60b08f942de17e82baa16b4044859c475052e1872858cea90066048424750af8c360aea856ca25143e3bf44f650ab85d60b32581c9bb138226d458189aea153282c2738a0ea14f0404081861ca14b030c0ca50a382c205f2850c19502f9427e4f88a0b14022c0c4f5509d8c42287a84dc06921330bf416043b787d61ac41db8ed0a12f06ec4c54b0f8aee2c3a84ac2f71dfd4236195908ca12713ec8144fdf896e3f7a848c4b71a01329e2798ca6a11f06ec4c8508d865228ca638c32b18e10be617c85d30c8931c61948a28889b31c4321443d889a10f4067508b86e215aa844c4b3126a33c2843c61d0bbf14d42ef4fbb86723eea0ecc53703b142161998492a10711a4840c1bb208141fe2728508a0830a9414f810d0c224104249507d896633c21b4c1df0a6a0da42b7507b9d4e0d5c2a0862ca0f3172c81486011c6e17fa367c6cf0cd141ce06e85f1049a3c22837c28908aa180a836c32b065228c2833c4b519e1418e30584d0a0bf0dbc761504f8856143a825c1191a1d412608c82a4a0830c7c2a3501f8b5e3fca801d0630c793fce29385949faf01b47eb4fed83760a7a7eec32b20452f4e2958bd29ec716ac27286429e8f09d475e82ff1e8716ac8014f2f8b563af2781c3ab1e050f1e20883c69e4311cc30e4ebd84ea17e2486c2e50c8d183e1d884d509a6183c272890c9c5b40442a64dbf84ea17da6dece79186f10441e24c3186de0e9a0ecc1d90add25060d2894097bb14ac8044b0388ca3fb257fc04d03f12bce1d883d6952b07242a94a7f8116024405e80c71e8d29e60118706931f14a42d6859485370a6414d8032930f10bc75249719e860fb24a0c25b043524d608682a0925b0c3c1e247bb83be14ac2b64609821a36f22a4c611053d055e11582a4813b02742bf858514b5027657f858314d5020e041860901060274235904102ae36fc839409d813a0f24041409d8106055c04e85490f76412c16e846b09ba05044a0902912e224b4661893492e311ac26e814102ce04346528c588f770b74041809d02ae11ac26e81410a921eec4a0ca93127e41844c647bb810602740ab85490f7633144a047bb88d613740a08cc50f7641844c747bb998a2a52336c407208d1526041846b09ba19b42a44747868a15322a4c747013a020c235815709ba3c843dd83b9077641040488971130e0d1c019829905ba0c7c2358a7912aa3314580898d14da2c340dd854894f32c5c5818a6f13e7160c31649878106055c820846b0e8e124c7ee83ee92e311ac1a282dd203a124c1f7804f014a030407185e90c051d1e04e808308d6055c26e8f210f760ee4048844f019e1d1c2e986428e8f027420d850f15e6331457846099d7a0b7c82483cb006200bc00f8319186d0276041809d079312d431742f18e8e17fa04ec09d05e20b7c04e860901060f240188319003e00bc75e8c368c1340dc16f860892ab14dc30e46098106027430482dd07563c442d5895508da) (ReplayFast.packedGroup 6 0x24528a2c5d30c01450e82385fea2831154303513f8b9e180244fc5330b45210e2d58ff28e27210c44d8713113e2a7c73b88a0a27b12742b843198632135c1e550a3a14e00ca7fac10d1dad2f4e734821a910b17542b5487b803a3fd2389c7f90e26428a421c8430a5615341a2888506920cd418f87130ff20d5c87d8890908714ac421885d83be4022421c7f90e26428c44f887b0a5621bc2148d6f108644f42c288a117a616ac75e885ca27b44f443d87f90e26428c44f886f085217ea89ec52b0ff21c4c851889f10ba09d46b7884297a72f4c321513b868a1232546ca8d0065411e20c9046a27317542b6513786a612f41a74b4f80be2d3a899c0d9226544d614882a0a26703745bf4b4f80c201945a740a98c8638dc3224047808e02a2898c3af096244be02b848ca25b106488f4df98a6637e2895c0ff02061372894c5c3041d427e0478267213d39ae07581f31cd635aa857c25503a9246e075804b01fa3ad404081e703e60e7c857891aa24f076488a803297e3100c5f8512581a601d2891c23f0bc61064323506384ce0882740c4e720c618e26f8c51901de146a6f0ce811bc2155c6f84e818aba15647405121901606ec3b3511f84da179288ece6904312f1e2658bc697bf2f7c2658bd8a22f40a441e4eeb9cd23baa496c407125941be04b88449e1f006c7874f7b89621482787c02f069d25b60248ede92d3039c0ca49678ab224dc35486e30b11004e00780131e1d25961de84e08eaf03647bd80748eab259454f896b12ae16144b487570eaa15f44b390a3198a25b24b2ca9f12d641bc4b4857912ce0dbc2bf88f512c941be54f896b20de259c3109116a2370fcc21a5117953e18ac4b5506f8eae1d54837896d153e33144b5506fa052172c8379116a23301640e6511786de140c2b881dd019d445629a911386e215ba888c61709ba138418d8c36a21f10441e1510d8a6615b2885cea90919442623a84aaa20f01646d3417589fe05d2486c50909ca24341804d9f840208a46cf4b9984922e627c3c05f1f0d44160478263019d440e1fd830b06bd087610e821903661682668c187026d0f862ce8cd0814f039420383e1014e007c1e150f38a5a168a878c5c50c0143b62e285a2a1d307340fc50e781b201d2871c06d00d615c2401c1b703f11ffe06e83028ffb0a3c16747fb80da01a423884ff095d1fe654f87ff0ff222e43fd47f9953e1ffc5a289891dba1fe427288031cee1ff286ec13b170518561478614a1a301b403580690ade1864161480380da01ac2b8899d0b5641144014aab867e407237acaab0d61195e0cc86570de931b61268c6c8083035402043ad81120eb20abc1570605431e32190c384da191a860c1c720b942de0898ed6a15b177432250a3a0f23bfa850c54d1426404284fc0ef1eb531962e88c64a1371d0c326509988ca1d7a823c2611c853bc627b851c98c7014c02b817c8ed7030406185e48e0f02bc38382df089617fc2d58c630f0a3c8c01187cd0ed6187c175863a98c702bc383844b0c0e0a2445b85ff1f5e033c27c84130a3a05e41f54707815e037c50982df0e0e0d1418285530a9a185c30c849302421f5c019806901920bf462647d7811602441f64707815e037c26287d70042019c03480bf0256065401187068faf02bc06f8a130fae40742a6852f16063bc46314f0b811a02442704ef1898a3d146f3d059027200ca631c0af0fae407406f8a130a9a14bc2968971011600cc58184c51b492c0e6a28c6307cd1f5e05780df14260cd4581852b0fad369609c90588faf185c3eb84c51a7704e425590d9095131be09c82be989b0af40f282c29607284c05780df066a1f5c0138a8da17e392a3ebc03321fa1076046808b017a42821dfc08d01223efc7fc40df86922a52057c2e1015d02a606f80a8860b14bc19b854c8133035404c41718aa6153c297834c815f284c16f80af077e12240b8901d20ba14ac6d28337036e0c1430086070b9a173c22b90dd083a1f5c7538f550ef91076242848b0a22145c868817d011a2a34067430582e202bc80e83370a5612241df8a13060a10743ebcb452161107605e90c2860b05c418285cd203a02bc2458485077e0cdc29584891426181c86190e71a76107405e80331de205f2182c3bf0c0105c60578489077e284c3eb86010c0e11140b8854d0c2e14bc29684930bd204840628de682e31f5c1df8607088a1804057848914260cdc18281710bd2031406490b0860b1f5c25880ae82e302bc3eb83bf0c0e115c222860105be284c29690c70b92153c8718171036e0c123ebc0af09120efc16f8a1321e2180430390c30a5a431c3eb90e701de15347598f531b4e122c0aa817c89130d2c54a43bf815e0efc82e81ef091233c40bb8d6a89130efc82e81ef03c614ac14082df0ade128484c43bf85be0efc87c8489103714c40e081d7052a06d2244c28905be0a046268f0b015e0d2c19b83bf21f22c0c090848b091206a444a904702e6138440d803300d212aa40dc81b0efa31bc713c1b71ea9206e66288b9103531be3b387d50fe220841d88c6e96070b7c1408c4d16060ebc0574c4d8aa615340f181ef22052c0e16f83bf21f20a0414480af16060d2c19b8281018e032c85f82fd189a032c19b834b018e42fc0d48139057a36f60f482c29b57186415e4c4d8a6207040eb81b49607))) (q (q (ReplayFast.packedGroup 6 0x2344b4817d21ae1d2c3be811305ba30040ab8766857701041518829011e023441087a305763dbc3be82eb011a023c7b7877d0116006401482cb03e6079c0e681f105820b84303874b1d9a246c61a42cb8116023c165839d850a090a165c08f0ece44841038da08577202c06280910116006401482fd1fd61d2c16e87672242073415d87d507d63ad43eb42bb8122022c04b8c4116a60ec48b087e685472a7c15182bb104a3bfc40a8cb51042064c3be82cb03d60a141ce42cb953e0aec41282a31dfe205440585770f96191c045808f05961d9c1218607073e39aa165ca9f0576209440582a31dfe20542bb87cb1faa1f540c9877d196a20841da808b011e081c16584c183ce31221dac08b011e07d40f981ed04860e761da82070ecd0aee1518193153e1df4405808b011e15cc40a87d1057620840fa81f3048644843d18767040e09d46ce42a3953e202c048808b011a0a8c40a81df0ae215bc2e586410c2e209427185810fe21f2c25384b3073e0e743f3835707d20cac3ea42a38326022c0138019011e202c3be85770ae61f2c4128cb50e4e208415183b5040e1d9c14282431f5207cc17089690e9604940898c8e876b202c2b988250aee1f2c16587d50892210c2ff42cb86a6458c16543538122023c706855d1ba10b2e1e6880b0056006404787e706a60cac704855d1b990a8e045808f03da07ac0f382430ece081c6244193811e02340c94041811e02341da804103270bdc7b74041876a01043d3808f22ba15742ab8a9f10161df42bb85730f96209489b8cb51042164c26081930d7e2e420c9c0bd0116023c04682cb040e1d9c1428243036e0b840c9874b207a0a8a35fc6350122023c5d58ba7176a0fec15c864116962ec407d817f099613c43798cd08b270244045808f011a2d8458f8b6b040e459c3b38b671e6a0f4c3ea44c185923fca1dac04122ba0ed43d38557153e20a43be87a3088f0bac78243b580820314047808d1ede3fac16e915d076a2a7c40543b5803200a40e680bd0aee2a7c2c991210f9644dc0c98b6e8767024404785a682672e442c88ba08263031c062813280830ed402083b302623fec82d43b581220234270861720b50ece1d98f450083130402087a7018e00ac00c8505110a1af41da84b70a220d4459c87ca876b202c22383b48d7b11a425884aa89830104063802b0946127c7a28505110a202c22383b5091a33c440f8eb71701111e7d788250b021f2c22383a6876b1f9c405802b00320d4c3ea832b17a90ece35e8091011e02341d98b6117562d2c5d884cb09810ece1d986bd076a024480543b58d7a1e9c1da84c18122023415782b90ade185c27186310fe10ed618583fb0aaa02341b386cb1e260ae47418b5f09962e721d9c7a716ae02445a8830b011a2d1c20084cb01162c742aa86bf076a0ecc1e683d3098245945a646bf88022fe436944c181222d440458b1d005600641e683d3169a0d3c26083528d7b1afc35e4885818e1a4428246c5811e2e9235fc2c505751af602085550f4e0244047808d10523dbc3be81df0f460bac5e68ba717260fec18586bf1d05010602086bc8577077c2b7861905751af631a80bd011e02340ef864d032a2dcc5ad8b770d7a2dc22c9c7a3104a031405e801900520a2c3b381cd224209d45c340418fa2010431888210122023c5d28bc50b2616445e44593808202445e2808d16ca18c43208ff9178e1fc2020c2c50fa21e9c40588210a4e22142d585cb104a16042c987d1104222143208ff90fe2155404583fb06160d8436286cb0cd63c4c5948e8307622cac2658b2f173a07940f48b8d00822efa595c08b011a2d7c58f81e503d22d740208b6296530244047808d16c22ec4265915e910b022c047857103ca07a41218767110a2ca42c88b25964a2e141158ba296532ccc5e0822b171d2216048808b011e2cac6cf8baa8fa314cc44247a78f4e1f445e1808d16d2023c5d480c5017a2f7c5948bd90c82172c5e5882505921df416e87a305161d9c13a8bb896533efc045808f165218642b781e503d22e241219120965318742998b2910413efe30b861b0ade0ab40468b69011e2ea45e582db05921df25ecc08f175202445ec8be30ad61644299882097a302440458fa30fe20ec43ea844707d52ca60478ba901222f642c88be31016031c0628fbf1c663ebc89b87d522ca1f2c1938bd08fa302f434890428f4f02f4015801922ba45a43d387d116f606547d79137069d1f463e88b290d5a1ed2594c5730d5a1f0a3e8c5770af6201a3d3c09101162ca45ec8bd107a61f5c3e885770d5a1e9a8b4c08b165202445ec880b0aee15cc3e58825226e3efc65a882122ce2f441d183d308921f528b3c0910116459422483eaa2cb00ac00c87d506a6458e1d891618e6e1fc289bc02b003211447d783a7226e0e8a7dfc0c7012202347df8bdf811a2da40488bdea2bf1fc423884e297bf137c5ef87f0a2bb2a7c40a510188920cec1f7855311163f52677c1df050a07e448182430c0e18040759101003a0202355c3450d5633ba27ac3b909ea136a5ddc08f01222eea0e1c531038633ba8adc4ff0c854566450842b1101455e25b8c469e6b0a147ea46bf9e6a0d9a1f2c3e50d7d45560d29106a2a7047447c515198ca13228a7c5031949453651c857f147d452e27c8126a29306ec45451478232) (ReplayFast.packedGroup 6 0x64014806f05c20732037c0bd031a05dc05e818d015e0b047d486070a2a07fc00481f903be0ab40378647198a2032057cfaf017a063405782e105be2eec7a282cb21361e443b4879b0ea20ec41038f551a42165a165d09b0f1102be05e818d17763ebc7a280090c4a031c05784511f520bc4137901d063e0cfc181879106ae1e320c7c0090ee215fc3bb406f8012160c2ba87b8808300243b0857f0eb9002654f8f93153e0104369877d0e96022c046800902fa0b8408687670f460c040ab806e801302f4004819480832a7c00480bd02c6063c02082cb02c61c9c0138019011a049436242cb8e4e02f40b1818f0596009c00c84cb024a044c64e849d19350b2e0b180910116009c00c808d1a2e0494359428b850a0732117c33f17c1080e048808b06760fa2098c0c7077d04b6114822719450026348808d025a002409882030ece0a2c1658faf0faa023c6fc8821076208bc83487ca85973ebc3ea808f1bf220843be820705961fc41d890930efa1e8c0628091011e20a417e82eb1c0d0d5609283ae8597023466f428b826200242e588290f46080c3b38faf0faa023c6fc882100820314048808d06de337c3e587f1076208bc3be82fd05d6081c703422f85be1d2c04b83d9070a0f6a101c1310012424c41487a304060b743be420385d61bca098c825018a1e8c09882e504060bf416e86be8407002471488210f46209406280bd0122023c0c9877d0516080c004804106de002411780408517064c3be813105ca01040048e29104220941028bd1045f1f2c2c084c91016158c6b74205a1961d9a098c0091c521e8c047808d1ede1df4326813084071d9c1458275040e37ea099c33907d904c64108825018e0314048808d105217942d782eb1cde34c42d7808d0c7e132c096ccdf0fe101ce32682e51bbd002604680410056205400c8029004e22541aa8091011e01cc7d784510faa350c3b3812d0b1e2eec65a83b30b4a202c89088290a463ea42d5862304de15841198547039e0f4c004412d88a2350c3b3808d19be1fc47d787d5102a20841d882050efa081c32f4073811a031c66f87f1102a0314412857310162eec41085e30b5a1324414862300e604b43b340738a5201cc102877c80e70244047828f040e0b442668e1c80df022c047808d18560b246194041953e1e8c54f808b011e01bc02082dd050a0b2a020ca9f017a009c00c80290082077c4bd9121039a3d54393877d05be1d2c092818d098101060208a9f0ece01bc2f5808f102a0e7c29f8bbb00e6080c410826f040a1df41038133045e17f409883830716383a1cfca9f00de024400c808f005202344059121039a0e7c4108cb5105216942d584470efa3dbc1728f04873f2a7c3b3808f040a1df41038da30aae3fca102c08f011a207a101ca9f102a1d9c29f8bbb104201cc13781e9108601bc2f58041011e08bc09883831c0504c601b858d224a1b8c3334073953e20545dd88210a5201bc442877d040e18042d5859480df010454f805f00de031c06280bd0122022c047808d104a04c43b3828b04ea0ed440a857310162eec41085e30b5a38e47188e011a4e315c1cf83fb0616081c101820501a600dc039877d19f60ae47b743b5803200a40ef897b21d104c60208a9f104a04b44058573102a077c2b885ab02621f4441082dd0efa02f404683b51fe63c4417282c91eaa1934774803b032a108c68a43b5953e0b74379877c825b071c1da905d02591bce045808f05fe3d5413781b704851b4e16f874a8d8b044c6414593858a323a260c1131915010654f804086a729fc0f3c33b0fad04ce1a985590aae373a020c04102660ed43798bbb011e208440a87670f46079c260877d040e1b4c3f386070f4e07cc75a855289831bcc40a80411776208409980c7011e02347b781931ee220a42db8885073e09d441241e78f46010409983b50ece1bcc40a8bbb1042031c062808b011e13042f188250b5a09d47008c57178208a40f38db08983010409983b50ece2eec41086f3110a1df410384c10b26079436244c18116023c0f684c0910b031c047808d1ede064c7b886008fcf1bcc40a80411776208406380c5011e178c41285ad06a7384c2ae8dd282670d4c0208a9f0de604b41428767102a2eec41080c70122023c04681e303e21b4c103877d1ede064c7b888291bc216dc099855d17c50d4e0208a9f0de604b414287671776208440a854f0aa6185c78587f10fce1f541d883531087081c3be82df10851f9e18f834506ae1f9a1a9c091011e2eac0f583529087023c04682e3103f3dbc0c982e51e0e20a2096ca9f102a2eec41080c7018a02f40138019011a178c14588251ade0b740e3857b0b5a1df42a987cb05c20cec19f91110e9604b43f387f1023a051c64447a79b96157470146f391ea0102369cba90aba2e4235fcddf0ecd164e045808f09c72c942718b23044a2c9a271c22704522e1a1dac08b011e3f021cfcdd70aba38c2165c2431c4e1df2160c019017a0204045808d02fa3ea44b442bb844a3022151cc030a82303a020ca9f00820a8c40582bb104a15cc40a813183be04c215dc0410546202c41480270032023c15d858f1bf220542bb87cb0f460b2c160812521ae0b7c3be42cb8122022c047808d1f5e3ea422887d503e207ac14281f50012448461f83d11b690b063d187270116)) (q (ReplayFast.packedGroup 6 0x30546088c1301221bc2385c2611eb51bce7898e828dc70e2c60d4589899a2ff206dc0db0b111b7e1cb8c168ca7012c60045c18a6616742b645bd8e66351221cc38b0871036606c85899802012c58d427d849a09f22c3c6d3181910e61fb8f86880b100c2028c11093a30620dfc1bf16350dee0438c0686c307a4605427d8bde09f20eac06d0012033c6cd824504d2097c6038c051812021c0ce86df1f6a036449e86a903aa1b041c58cad182a16442de8c128577095c1f884150812103c2e08c19182a304c1c580db0c7e13ac21c42a381da3ff20f5c1eb0dba3022025c04b037f07b4605404b9836039c602804b182e3b1415d8c11072e1d6c76a8e0b180e007c01a8c03054606740df42bb980a306c2ae8c171d8a303c1bd83070e1e306420083610d963c4c7418c070096302c0f981f518061c2c60441bf8d32155474186a10ca6302c0df81f50575012e0258ec5182d012e60b8c1d0de6303c60d8c050ab2012c60182a30ec224dc1bb83850d52305437185170b0e18945eb404b9836039c0258e0b1d9e0e5c60a858918211bce60d85ef0de51d8660182a312cd1d761bb838906ea0c34607475b882e039c033808f04ce033a385c267011e039c033909f182a1c2c06746df801215742ac8c111fb2307206ecc1d0be20fe406e8555048a13345fe8061030a1d4c6028263180e399436f85c10c6e1ca23a9c18500c21d4479e86551e9a00447da4751801600346dc46758be20374122826904ca3014603867518063a0c76c86d88e8b17c471747298e5230623a0cbfd0572303239ec0ed18011cce1c98c168e53127460b47218ab2306a38ec06701d2033a38dc381182a144460b455b8ab63612388cc0b05622ff2387c51312d11c2e0cc82490826304c600837922063fa436547018aba306a37cc0db00e9162660b8ec5181e0c1c60e80b30bda30240f885888de730240fa8c0a8dbb02cc60d437987020de458d8c171d8a303a36cc22504f51b5e1588c0a8b13155c60782a306f635c445e85888633104418c46d3855a302a24bc087092d19d633a86c581ba095c1c08bf08b770f7c496458b8012306a21ac3df181d075605885591d061aa436081d50b2210d460941d585ca17bc2ac8249195a16ec20281d50d521b8c77c858a847308e46034435816e10d420d85bd0d7f31e460045bd881e01b42f785590492366c603819d1d063b6c3548f1b044a1b0432e8c030b7a163c7d083df181e084433acb1b03e6302a21ac0b7182a02cc60884350d7e19d460646bf8312060460c84d917fd10d618a840f0bde3aec1e583cd0b1e10d465686df0db119d660a80b3182219d45ff817f03061ace5fe84a5183119d626c8c19030e2ff41578c0a8c7f02241f98674816718fc636855706fe09342f880dd07ea019435f83610d963ce436e86df0dae16242c580b30b8210e45f686b31e791afe2f8824d01ba155c1bf83f500ca003c1b286cb1e721b7436f86d71e7a162c2e084390d670bbc2758ef88c7f155c1bf83f50d723ce41b245af9812093406e838117e230142c6c58d0b2f0794605458d9836155c5cf8c028ac3127c60b44cd8942305a260c55f060e100c1b344bd8d463ddc6db43e9819e3194652840b0c090f6e144860701d607fa1dfc4990c390ed61da8229044a30921dacc21044e33b21d9ca01023a23921cfce4d111d0e7627e8ca485970f3c88d425384a636ca160c5c322190a2e41c8119121d09ce083815a84e31724300420394760d5c52441b981d2063e026808082fb14a47b641178766185c78540af8be6143a020c449040500a659e8c9a8013010401480090122009c00c80af0e6e05f40b18125031e06e408b810f1f761c5c2c18708837305f408982ca822f002404787110e160ec438e8bbb022d063e048808b011a1acc68b417d80520024045808d031e06e40be8ea7117206dc82e8740831f0104014808b011a063c0dc817c83cf12f468041b9821a0b2a0c7c0090116023c39e8ccb1d4e1ca40db839c822f1c5c6fc85750e3502be0048029015d01060148009008202be00c80270256022c046817d0e1e253a020c029001201042c28579022e02bc045808d129e063c0898b3d09661c220c7c73315561d02099c113129d045e00480410afe00a438b894f01160234086811302fa1cf2087c3450fad02be00480410af200a4045808d02fa043416f82a1051e0a943ba9075031d010601482cb01160234086817d058100a60048029008202bc390810f03ce1f0c2be88110a56153418f834520561f8a087c029015e010400480910116201c2c187c3021e04cc3f1410f805202bc3908f451efe1fba057c0411e8a00242bf85850af202bc38b87b5021e388c3ec410f957e0022057c1e70f721ec4295854d063e0d141ab87ae808302bc0148f45001202f40c682cb021a0b7c170810f0afe161402086c70e0a1e543c3811905161e32020c10d0e0201043a9811905161d6a087c0910116023c37c879f0e421fbc3e987770ec20c0c08b810f1eaa09c41398301044a08ac0dc82e9075a312a165c94f00110b0639081130e890a2e25e8d0a815f02f40ca406f86de23d2014c0bd032a3d1400480bd011e3ebc057818d00de09bc01482e105be0c0c3ca87890aea1e646fc8091011e0c0c3c887950ea21da43cd81bb1f0900a600c8029051501be05e818d015e) (ReplayFast.packedGroup 6 0x303c02c8033061a0c4c60885a90706155c0ee8a62816701ac0598c151e56304c0c181371821060e0598c1500d610240c141378166305403581371832102c0c1c58b019d04de0598c1500d6306c031865316360024067840d183a155c1268f3b0213060c60540b380d6018c13786531636306c004838b019e042460880b3183a10642098c19182604dc38886c92206000c366866701b507ae12386d883071d6c0c38bfc80c7018c60440db87021be2031cc1b06c2018c00485590aba307460882611fad018e3298b1b00c601ac0368795180a30441c18c0b03de300c0cc803b00ea19743618f1b1f6a02e41b2406381b6307400481eb04a630142b881831f2e033c603879504be021c7418c0d1e9a305c24e840500c63062129c1eb00123e6c1b98c1103c6300c3ca825283d707ac1b042538ca62c6c1c1803b07e209620f5c0db183a194c58d825703063e5c60387951d063c6c32e81eb1822100c0df41eb8ca62c6c3ae8653163601d401e8c0f182e0c341c783748307095c0048653163603341f88795037e30443788415081e305460c8c130bda0e2c31f82bb030606240ce8bff181a301c16c8e190332300a0dfc38306b9036e00486531636012c1308c15019e036c1f88417082610646088c1318323e3404486cb1e723c4c211803b1806078c60280631d0608e460641ab80660c3418a8c0f18260e1416541a9893a3042084cc090be6036420b840f183a304c08481a30356300c6e38c068213103c60984151832105c60e80d9001e04dc0df838b021104de0c381890e81042602f8089049a0fc43a28f871bd200d418681a881eb14b42a840b58112304a058c06b220a301c33286bb0cba1b9402f8009019e3e6c13582691812307460680d90bde0ffc376827d05de094a025c0f10e15003e01780b518221c3c5ff81070212003c1f8840308020fec60e8c19182613643c483ca801f0084013800f183202c407a8c1d0832033c35f8c01016a30440f58c0506f2009c01080f5183a003c60c90471812012c58d8701173103d6058800f183200843878bff01ea30247dc8c15016a30440f58c05063a0b4c600804b0d3503d605a8c1103d630140078c19016200840138c0100960d6458d86c5182902c60f58c05016a304409c8bfd05a60974058835f183a157c3a98c0d04be09946048c070cea3a0c60a86a90d9a39542608c131d66303a058c1eb180a02d4608813917fa03d405880d91812098412d8137183a301c346855f0de50d7e09c8bfd05a603d41368267181a301c0c28fa684bb003c60c870f17fe04e45fe82d301ea1364609808904ba0d7c60e826d181a061432a435f84ba1c3c5ff800f1832136460984c703d6301405a8c1102722ff4169855f0ea6395c606859104ca301a12ec00f183204e45fe80f501620364604826104b604dc60e8c070d0e1b4412e41eb83d6300212ec70f17fe02d460884c709b231a460941eb80962c6c0f5825d04d209ac60e80c1001e30643878bff016a304460b8fc50b5e05547e48c1483d7003c60c813917fa0b4c07a831d03d630741b38655030a161a0f5c35f03d62c6c05a858d182107ae05a81eb18210d7e0078c190042009c60a835918010c76010802701a2036c067840b1829003e3458c05001e09a409c8bfd030e1c3c5ff8109020e0b4c07a831d0caa021c0448c0718260b646a9859f0c390c7605a8c110f0e30743bb831c801f003c09c870f17fe041c15e400f816a304407a813917fa334434786cd0d1630140c382d303d21d44604835f01b2003c32a475183da306c1c18b1a8d171da460480b518221dc460e855f0d160c743a8468b82722ff407a825b180e1a2c66847718ed2302409c8bfd030e0b4c07a82610f0e19541b3c70f17fe00bc01680870112301c1b38c128027157c009476981b21d4609c8bfd030e02d460882d30e671c0400943678826167411081590795004e5cb801306cd0c7605a8c1102722ff407a8021004e034406d80cf182a102c2038c19063a304a387c1410dbf04e414b90d2816b04e45fe82d301ea02d41f88415081e102460c8c13182a061c04480db0ca902d63c8872901b600bc05a83750aaa11d409c8bfd05a603d40c383f70caa02143a88bff180a041c2b340b58ee23b4c33186df163602d4602870f1812305c1c7879b181d1c3e013873304ba3e6c378870f0ed2305205ac6df16361dc476986630d1a3c4c1bb82d30f621e9c60480b50e651e9e1bb82d30f4e01d23d8d0e70f4f00140e8477182722ff43b881870e511dc609c8bfd01ea04da399c13917fa018416980f5005e1dc412e825f04b630146068c07030a021c7d98f3d01b6305439983750aaa3b82345c68b1d051dc601080270e7a033a1b0c36118091da61f98c1d182615a43b887688f3f10542078c190996304a3cdc21118351e662aa8e82899b1334608469b86f22fc458d40bb81761a6c278479581b61e4660a8c011e92305a2b0c56118311e361c78c168f13166430e47878042009c06880db019e103460a47778aae306a2b3c5670c390b4e16983611812092c2c347718b3242ca364c1370d92440a3b4c2890bc513b616e84ed05b50b4e6028255049e303460382d3180a09141278c0704ae307401682210b3642ca3b0c59b0c391d6e0c482af18190aee2ac82571f6a1aa436d86c105751c3e1fc840307fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9430580b5096e02ca05ac60b0a3e039c61880b390da28d43af88ec816300245638a4909f619341368126811318842ea85c515b22b1c7f2864d153a0b9450382ff0c42183413a897905c236ec48c407581462b22031c1190226244a029c11902262422003c00718aa31141128c4e808b044c4a1403b8cd2197435a86ef224a10a413d403588d244ea012c3390929004e10985a680230ef42d3400f87ce0fb4006c0e50149002e0948b74800f001c6ff82291b5d001e11582271b51001637f8c910e2a29c2001c0531b4d0006600800301da3024000824b181a09243698c048003000c00080051822300463c83f70e51001600183f50d7d00060028c050da60002002c005180606640038fef0cb9001e0028c030ca62c6c01d800301a201d460086e318f1001600180bf0ca62c6c0078c0118f2002c32e819b181e00143548f130d9a001c0438089180e455460940078ca62c6c001800717fa300463c8c1701a219f460c849d18220e047e980da800b000c3298b1b180231e4005865d0336303c02c81d10ca62c6c0cd8c0f000602fc05e800f032e001401980db061a3042005c0011e363e7c11c4001981a000c0068c0500221afc0058001000e2ff4009865d0d0a2072009c6531636000c06886e300e900460038bfd030a000c06886531636017c373865d0f2200440cd8c0e8023001c5fe81850ca62c6c00180d1017e02f40078c0b05520044601803b0dc63e1a008c1a30ab500363298b1b0006001c5fe8c01182e073c606818501a2030405f80bd001e3cc43a982c317fe155430d829302c2003424e84db20420c541bb838f217e00d402d81c51f0e44741bd400d8ca62c6c0018c79000e034460884af070202c426c80b4800f000c39e84cd000e197436b8c05182e1c0424f800d1831001e60486d7180a158412486531636000c2008c0118f20de406d87b1000e1a24354400d88021b0c001865316360d941c086be8007000c608800d002210540848c1880230044606800d004a000c608806d0ca62c6c0098bfd02fe061c5ff8c19011a31440598c1c8023003400181831821003605b8c15004a018c0228c050492194c58d80d90022303c01e838703363e1c32e800d1fdd00460d58c07011e02dc60a8025000630440368063008a301412486531636036402f830d00223cf40448c13081e366c0678c0d04ce307406e8045180a1c8439f40118356301c04780b7182a000c608806d00c606a400883751b36033c606826701b900467a686531636017c03180d9004a01146028249000630442078c13011219dc34981ab180e06fc60681d50c6a32ec16382d903a22ffc008879f02a107560318045180a092406c86531636017c01280031822103c60980890cfe1b0405b8c15082e30742f88f09044603340d58c070b7e305c2c7849917a506fe0318045180a092406c86531636017c01280031822103c60980890cfe1b8420a8c19082e307431b84ef1802141c85241ab804a018c0228c0501b23f3a0d4c653163602dc60a8f4b0336303c001878d1821066e01e83870df102de0128003182201b40318045180a09243298b1b01b2017c20480b7183600240678267180e021c0cd8f3d092e3d2c2aa82111d72303a0cdc0b700063044036840918360024067826d033502de60d80b71826022460e8003182210240128063008a30141248653163603642ac81d51e4a066e6068183830a062435940b7800630442de8555008a000c6088063183a02dc6068025180a092406c87530b1102de0018c11081200943298b1b0167075460d4025982e0fc40018c1100da101460e802518320fdc1fe8c1518260e4c7958d450b9e3f1c6004025800606a2009c4cd0007004c05b80028027194c58d806301b2011460282490e0206fc60d4003800601a401283fb0802304c0098c18804b018c0228c0504920364399401381663054205865316363cac009837706fa1c6c21a845a8027018c0228c050492194c58d80d917e2307460d82670aba301c74186a91e361b3432e8363000e439a001c0b3182a018c0228c050492194c58d80d917fa00942aa8013183a306c0048383037e100460c8c010a2a000c6068add18a104de82c8b44800742bc3528f1b1da6197440e800321cd004e0318045180a092406c8012804b018c0228c05049203640128c1d0027100c0094025816630540318045180a09243298b1b04de306c206855d07061cfc79d8f81182630646008515004a301c7418f1b0cba084460b8c0f07320f7c22d4025a13e193c2ce80250f6e3f5461b40b380c6011460282490ca62c6c06c838107ea1c041ae40b180be19e2022c06304de194c58d80b304d630740228c15016216bc60840b1830602cc1358c1d00c6011460a8269181a098c603824501b2194c58d8c1b071604dc0ee8c031a8a02c20c1c0b304d630740318045182a17c41fc8263180e021c1348c0d048a031403580d90ca62c6c1bb81371806068c36e8c1118361ca43298b1b00be003c0c484390dce00d436a81aa826f021c02f803b044a066c03a865d0cca3d4435d820d1ed207ac13c82e90b621b9a022c0b304c6301c1358c1d00c603643298b1b183617bc2cb8c03008a07ac2c785910d72304c7a585bb0422303a058c1a300c6194c58d80b304c6301c1358c1d048a0334062806b001e304c2c880b10422) (q (ReplayFast.packedGroup 6 0x451a139c00305c20b741398cde838b223408e883e80e30b7400182e107c9016e2588071075d000e1be82dd05c20c5c0e2800300b60c5c1c9840f10810e4e4a7835d82260e7a001c1c508e2000c26e84e506fa0b74170831706ba0e4c25983970a1204cc45143979252235c47d901b120e3b5c0868d1d13e624ca1c9c9631a510d76272831706b90716238800309ba0df4662839308e21374272837d05ba0b840e282eb0c7a183428489271f6222821c9c4e50a12283a005c00b1d8109e64e385791389000e13c8cc504f20b74170800309ca0c5c28488a3026624a213cc2e105ba000c272837d062e09e41aec50915ed09e616e82e1000613940a0837d038a0a3c1ae41c58a122722005c3b31dad000e17082dd02de05041be831708e212a400184b30016016c1ae828f086a26ea02dc94713ba3a2c561400b88e20b8416e816f095e01b426d83150952000c1c7836f072e12cc094819102820c5c7858cc50016016c85f90fb04f23e742a981c484f309e46de41c589b60b840fc81ad0a7a167c1df824280b7050416e82e1062e0e4c0e2805b077f024c0b4893b198624ca005c12900160e7c647435d86ba23941bd88d486bb0a84089886506f62152001c2e105ba05bc810837d062e0efc0018af713ba29d47aa850f036e10bc2138cef07c62a62001c3bf05c20b740b7902103be11c416984db095e0c5403684a906fa0c5c785843905ca0c6c30c8107217e15b40e284c519de0d744a7810d0926000c121826f0606239c099886688730efc17082dd02820c5c3fe830113410efe17082dd02de4084860847105a6136c257831500da12a41be8f0b077e0f8c0db81c5219a00cc291912b17ae0c7c662854706f10f8e23882e105ba05bc81084db095e12a418b837d087244ac14b8bd706360f8c7b58cbb048510e617082dd02b50efe1be82e105ba05bc81090c103be11c416984db095e0c5403684a91e163e8429985c1077e42cc87d856d1bf20a340e285ab098a33141bc82a105c204342498003048609bc02285f70bf216048ac811311f1011602288b2886318642b6437d85c20b7418b82e105ba1ab41e4862f0d220df42188439051e36ec15081191c9a116e86b882c88733b5c21c891721ae236a21cc113073e435c42d4431832204a421a88cb109226f44cb89a50ede26e43b681130a1e142463e830102ce1a8c1fb843109d60bb4793443587e2343a1c4cc9f19260e2459b4423822634243af4417851e3f42207d04b122d103664f90dd19d110162028d5d0bde3642202c5f30bda358a201c3291ac90e4e23884db05c20b74642816f095e0c540368f0b07263d9482e81cb217d0e4e23884db05c20b74642816f095e103c18a84a906ea0e3c6c4431b8ace0b0a18bc47109fe456c5ac864707260bec1f084db082605bc18d90310b32056c257802d062e158c29e91010bc5100608e885a87fb047441643f187e2232c08c882a87e30474089884887cb13cc1f243e188e213fc1f08b5887cb11c464283e182de12a21dad03109b50e5618f8d64872711c45ac82730c390e1e1be9020870b24bc558903316090df624f816f190901c666f84f300e10dee17587fc86f324c445481131dae273a1b3cf4f125d0d962818dd886c703bc7f042d585aa3bfa04cc18101310d86320912c86bf14cc89c435d88260f821acc46922610c7607283e485e70fe483942d983020bca16ac99d20f10b4e14a895485970e347f142bb80aa3bda154c4d91da10a2e22185cd06da41da143c1230242177a13ec30d1e3d09e616a8f6a84d3140465242638832179212ecd4d0b7632aa12ccff72039095e08e81668467025c119420f8baa083a110c5330a6e0882129c24305ba418a124c52d1aaa1c1a11cd1430c0d06ae0d583b51845089e02b848b1dca04aa112c46919e2123402b834f06260c3425582ab204902d617280b4842713fc2388cd8842315242a240118022185c4b2420d872a169a0f5c5810afe29d20ead06d147e0c9c53d41d18c320a5c14a8e2c839f044c08c88da837f13f42ed86428357024c1da8ceb045633ca0d4c0c10319068e145819b823a044c4444199a17218aa0cbc3fd1b81036e06d83f52069060e103898e8207040c78a415181fe0572002c005166a05442c1857d15f1054659a8151160905864f58a7521ae26ba0a8c53f166a2c3a093c53b002104262e2864481bb0a048a240d9a142284c6589011152902de2e48dd481630d1c2494075816201d43108ac70f762b1482f89f3148902d610082cc816302c403a84c8816301d430f862115b6417c30f80b115aa27cc52840b38a6a422a058c61f0c421eec56d40758c42187c03a87f5159a2b6c3fb80b10b862b84059852b20ba407402c81df0382445454640b38c3e2b5430f87f70c422b6c3fa81df222a02cc2c18a5106de12dc22881d90ade0e846f340b38c3e188456d89fd12fe0a147d48fa5036e0b7467740b18c3e2b943108adb03be18b430f862115b615fc2c28ad517ba2942044c3ef07d60c3c1e540758c5a0224310860d001202c403a85cb0ba6174456387eb15ae13ec326903705ca26fc06784571cda25e4143860681630224310857f0b0a02c40598a4500de2b12059c57f016626243f440b38bb617742c2857f001213ec32382e50c1a40dc05984531496269c52390c11cda256a059c0cf205a) (ReplayFast.packedGroup 6 0x2c0a2863500520d641d781250cde196c016802701fa040407f804319b6017c0298d1880bf018463a835908d214642908d3d09f206a480a86eb05fa390c06880e7185e34bc6928b6d0496061401b82371a6e082c1e68e23117e19441fa8d411a661abc1ba404385c2088c001800b00520ebc33780430352051431a8359024a03f4029851909f21bac16e82fd02b600b432d8027202a039c7218085020231d42348507079208e403280a700be1ac410583cd1c4600d405c8375000a2d3c7398e991c7a31ec5fb8e9f049600dc32840b985ba4094110889e814f0384255406581a218d41d580650ed638cc2cd902480cb0eac0ad808500ca31dc6148b2d18f6314c630869700c20e2c11e406580ca02e40e980a707a21bbc33986db086610dc1c585b51d3d029e738824b1c75017e71a8be71d2e3a4402f82f280cb056c05383f300c9056e0c0817f1a0501966868bef1d3605fc1ff806481c31abc2f340a7810a01945f78b55177a2fdc1e880610be61962032c08500be00dc79e82371e521a8c68640539d6e0e5a021c3af06b2049408080fd004e31d423485211d663ad418e80431d72429c295827d079a10f41228ce71b0e2e0461d806102fe0e248064043875e0d6409280fd0d7900a60a2863502b6002c00182e102520f8c27c802900d212940218cbf1936019416e82e102be321c0348223035214540c68ecd0dd60bf466780d101da2d045a1800107ea32bc01b8181049608dc45f823b198d010e16e82e102be04a431a804303521bac16482fd1685010e16e82e107e200ec0a3815f1a3100ee029811d110500a616e800305c2057c09481450c6a056c005803b21920bf465d818d04da148401480a70b4a326c1f88d19028e014c4498d571b2a16446c3403b85ba000c17083e302be13e409481450c6a056c0058223008614840c680d101ce03840768b430592321c6408caf199e2d04000824b006e1a8c342803a85930fc417581130801090679486a284770f341ea820b197108de1e8835c80870b7400182e102be04a475b80290116029c11d8241063a039411b80cf008609ac2d28c9b1a3235cc6c38d571b2a0b242c8811310a1010e64d8d19010a03e46738d731b0e351c6bc8d5100c20c240218656846f04a43868c9a828b002c170816f028a002c18a82dd00060b840af84fb02b634640a390b71131051600583150a42000c16e84fb05c2057c0ad82230efe1e0442b87831386044c68c8c9b028a050c0948469091a0d647598eb5063a04946c38b8118760404069803707120e4c1d889d90636357c11b804b0b490c6e18d824504960bf46b943938f061e043bf89b7117e091421e438987f60ffc6c0902f1b290c6e89a83ac862b000c16e84fb05c2056c18a885713860c6c1d7909913790d761f988be8637056c27d82dd05c2063407080ed062a215c08981a902520d640928edf020213ec16e82fd054a06dc81282c3048608846a989d50792316c4ee8cc313a10c5627d828f062a0d7415043159fea0eba0adc00b00060b8416e831507c6139418d82e502b63be431788d482b7002c1f182e105ba000c18a84e507123cdc1c983af0c5e056a1c9c00b05c20b7400183150c6a0c6c864818d0a420bf4136825f0192031465d81290cb611a42468359217e0c74092861d048636942a5838d0c5e18046c988f9126216044a1438980160b8416e8003062a18d418d90c9031a148417e826d04be32ec1c4839f08d212341ac83af063e3acc18e81250b4a090c85988e3036e152c6f688e086370b7400182e102be002c18a831b07260d641d7810d024a03f476b8d19097a339a1c9ccc507250c6e16e800305c20f8c00583150712063405e80bf06360efc46688cb07e23d8218dc51506b20ebc08681251dbe040435e846909ca0f2411c8ed711aa234c82285b3063623421f1c2e1001605ba1dfd0d7073f237446d81cf1ec10e4e348815a862b0e7c1c9872d11ae1cac18a439f8e761ce418a891e87270a3c0b784fb0726245c49a83ae872f11a425443939c9a3d821c4c6fd10561bec22d8841062b13ec32180718c8e311c1b18f1c8017000c17084b90962002c0388cc502b724740e28f61122901c60058071097212c400182e105ba056c86b8315198a26ea18ac11321ae32dc7b089c082b7056c08e83f106f6051c441415b82b63b5c424415b996e3d8444b400b80e212c425c800305c20b740ad8315023a32dc00182dd00163b5c4e0437d916a4264573431586020b94326835d137a3bec551415b89720b8425b84b100060b740ad89171196245447584fb1dae18ac4188621034640a403182738b0a18b20adc15b1066105c466415b9ec2071465b8e4d023213ec4178efd0c5a068c2c2911680e312c425c800305c20b7403888db11ca2afc4164071896201c4819885b216e265a038c4b10972282c50081c51ec1002e2328de480070b8416e822306fa000c02d80710016231c416828f039e0a82005c05b062e056c662800a82df37c40c6851a82b7280c211886680e3000c16e805b19be0504170831700e2056c089839f06f60fc20adc15b07e204641bd891680e3253c038415b90820dec415407185c20df416e800300b601c40e284b70252337c0b784f300ee0c5c23884af20420c540ef90c104e60b0c864815b031a006c33d8351071205820e2c1c50226))) (q (q (ReplayFast.packedGroup 6 0x115c302415b9c9e0b6a0a1c0831955014e0298ec68093019c02490a2826b06ec7aa406380c6047441e412d87f21d1206dc12d0001035674d85ef1c75021e04382471e79028622580798c0e0fac07180608087010c324901080c30fac03c83e68077196c62c402989ee191a005c46f0249000e17082dd001600ec0308a9f000623541478029122a249c0508931045e23e4150810d1a3a406c48240a1927224d4292846920fa124c47c831f1ffd00a654f82e1007611ec0e2803b05c22a7c00182dd1dae2352001c00b0076000c54f82dd0052272405081131141028677d8aca805300ec0018a9f01420b744e0828f1b7600a2050ca9f00760b7406a81470141035612b80298076000c54f82dd00522a844dd80e100762a7c446402981b611a4014800b00760b840018a9f00c20b740c8814302be42dc44b88af0e4a21dc0a38efb021a04442498cf10602435c17282e905ce22d432380d1093e345466b835b02d20c0c06a81348287036c147908881b7000c16e8a9f00762704050c02906020b942848d2d09ca191c4ee40298076002c17082dd0052266446f8a0f07923a2c4fb402980060b8401d80a1141623741e489f501b62814201802881b7028400182e10076282c1e489f511ba0e546c440a18076050c0ad8a230142019614281c718b6019430040a1828600ec50c81430076056c51180a105c2036c1118ec1028e1e843d1816b13d60a146a1860108aa16ac0bf8e81144905fe06e83e882d7018401d8143143a056c51182e10142036c1118ec1028e28042bb806100762874292846904463b041478c27118a08042a181b7063e124c142810d0486024c0b5415b807602840a18a0100c228740ad8a190ae6406418f8be11ab627aa0adc2e10076018405080db0446050c76081471402287411789eb0af610bc61385f5040216ac2d690f31441050e16e82e10076028406d83c9132e216c070c1131df5036e06d88e481430b847bf83fd1ec1019617081c71b12181c324806480c3002c01d8003153e056c11180611d82282c14781470142280416782e51dea139485486471449028601d8a9f04460184760815b0006282c0a3800b141e028451282231d82309c1008e81199216ac2c8889f1441028601d8a9f04460184760815b0006282c0a3828f0016283c3d087a3059e0b9477f86470c8a42b451184e50a0616ac2ea80cf09a628841d583b113e2388c05083ed13d60d142178a190b0217d2030c00305ba2a7c01d819b02b6002c4e4817f01c2088c0d489c113ba139c0b381430ef211a415282a10c260a347b289cf00c206f4176850b02da035c11b9012835305fc23482d302b6038415282a1036e0a34812853306020b940b683030c8a024c13782528337038476b417f81c2002c01d8003153e056c16e8ed7139227044dd890d1a5a0df2070c15b0226000c01d8a9f112e0b7442a814701c1056e01d800305c2056c54f891c82b700ec00582e102b62a7c493415b85ba0b8401d815b0d5a235414782a1021a41f40e2415b85c200ec0ad8a9f11f2356c4a1415b85c200ec3f288e5105a3dfc06dc3c911b50346186836506e900ee01d894e81730c1c06d405fa17e00cc29d90248077043400182e105ba00ec06880b908d2124c1178dfd0696056c3c2805e82b71cbc089870480bf42fc8128cb102be017a05cc2e10076073c42d800305c200ec08e88dd08ca034405c81b70e3e154a05ccf550171034601d82e11c8a00ec17080d102b6217c08988e082b70b8401d810d20fa27cc0a2c8d902262162068c2e10076073c42d403b8172043400182e101a241f40a2803b01c105160a2800b05c20434068907d02b62434485415b82320b840cd817f02b5066e00182e1106505fe08c82e1218241ec41b414580160b840a28cc5125105161708003017205fc06881450e9a1d3c31586211276066c4998e77128a25bc6a1419b8c92407429590b482ff435c48f40b58baa191405a889e828b139c79b40e186063d54613826f036e08047c7824281a302e417080e101a20c0486b82e50c5a18ac31081450b063d3c47d8eff11e5051647889331256161477f836681a3051408c80d101c222e4170810d02fe347486088f3203623fa0bfc2e12182243a0a2c2e101c21cc4086882f028a20dc0bf8efd2182068a0bfc6fd08d2124c6fe834b217e3d940adc8b91071051617089f3105d038606880b9021a047408980e1028a056c77e871721ae22ac45282d51ab6229a0adc10d0172034408e811301c2051477e90c1021a066c68e901b10f9051653c870910e221ac6fe846909260d2c85f8f65117221ca070d0d71cee27cc384887510f218b42ba82d510e5034605c800b00060b84068889110de20d40a3837b11461c4c77e889c81a3002c17080b9022623bc86b892906020b9432280d11dfa248a068c5cb04e6249205cc00b05c20b7405c88cf0226213205cc2dd05c2000c08680b919e212cc06880e1028a056c425850909ca139c42b90291dfa213a0adc113119a142427284e711ae40a477e88d0828b214c08988d281c309cc068c8c90226211a05cc2e105ba0fc2053c413078502160e382850aa618043248c5b0c0e019618e82528087010c2a6403b828e00ea030d00313b9017e30c86170272042a029d0d920b1010e65881cb0aa500a635689e28017000c17082dd0446) (ReplayFast.packedGroup 6 0x14cc10785d50b460eac10084cf09ca3814325412f825e330c10bcf61037601b41708960830b26b473b89ae8297291c0a5818514b108260ef835e830b083c1d58465030a133a0a5ca5f1bde409a043c265043a085c7754015953e0052034d00700d243b200ac015010e289c51484651456268c0a58eff05ca088451785270c2a1834736816b8006255a0a5ca331456330c5164087810e291c51a8a4f18e20662043c015010e0b243d78a4119860b5451d414987623c420a3c0170b8a17fc8788cb50c8638dc0844087810e005451c8a5f08ca051c52d83b109aa3ac4272902914b218842948f830cbd051e2e287b5025743c4054c5ff002e02a2043c9a9134e0b244d24015802a28a451384651ef221a200ac147002a28d46388483023221b200ac1470256095414682c9147e278416487a90f5a0ec47888bb70b5616c4104860f0c8605240a584e5099e119c2648a370dd205ac1968277002a021a146c147025628f47798356828f04ac12a8147147109564d589a9134a269c4d683b1065606547ee419b9d1e0b3a0cacf110bda0f5a0a3ca5b148e119426a8eb1028e1394478803d040e0b844af418589ca019a095c12b042e083c09582170c2e061451489a313be28ac5188a2d0ae616842d385ab040236fc4ab82e11e3223a20c2c12b08c6065451a8a3f147228ec001895913c215cc7298f47079e06120cac19b032a066c1648a4c832b0cac164819484431f4475d820e842f437c1108fac8337095452341959ca62922095ca9f025506166df8f63099d04ae0958ebb030a28cc5188a2b0afe18a431087d1145906160958ebb0fa2065400281850592066a095c12b042e000c1468a3112ae28b44ef82cd14550a3610b8003032a0a341648a3f12b2278410b8a3b059b15cc7968dbe85930cac1ab428d947209562328f7910e1085e29985d50b5104ae09586451cd2176400182188337001452f902714b106565238a35149a29246388e52830b29048138a3a825709940018219043a06c43b040cb802e14b41de85a7042e032c0cd83492009032e1de852d0b4e0b5c4b240c9813e0faa05fccff09b502e6520908d14bd01c600b84f71f4601c4035406da2a62902035c4f70c8501a629c910e80cf1754321405d89ee146a01ec6470c860b942d582cd0c221652011c333091900862168f16802f005c17e80c911721c6200bc2f3019612dc3fc896f00d602fc0ca803d05e60324065806d00ce12cc00b8b7b1706157481587da802f01a409d80cb05e612cc16480bf032a00f417e802300da019c02e8021002e04ac1808303196e325464c818504aa44cc37b83f50cf101ae179806d00ce0a3201ec069004602fc036806b00ce0d740ca8d4b16e204ec64683151a9e0c846a4803d01710c8628680ca8637131c1e140698636032417980cb017e01a40108017096612dc3ed81950256046463e431b91720bf617980cb0966032c06482f306420d6c39180bf00da01ac033831b06ba065417e813b16f62dc42ae90dc86bb032c25b82f286b70bcc25d80ca864312ec409431b85e6032c18d84b70ff10c6e05f8507032a01ac0108017063604ac646431b817e141c0ca806d0042005c18d812b19290c6e05f8507032a008400b855d0256327a17ec06d00d601a466e8ce10aba33a2179c0c900461edc54f802311721f1a09bc4f3204103260648137153e3c8a09bc0cb168a12dc76e907f0ff10326065802300da01ac2b885ab019226745a28edd09ca41143e684b705f90326035806d0ae2008c064856f131204dc17987b2826f04dc035806d0ae215bc179c4b70ff63b745be90d0826f008c73b87be819701b40358069064204da064c06b00da15c406580c90d3904de09b831b05e50c1e1d5807685e718bc17980230f6e019c03683a70d0218bc036806700461edc1d2880f0e3201a46c990e1060e201419f8b0a85e7019c03680230f6e0e9c1d2880f019602fc0ca845d0676364c1838804826f0c6c011806d00ce04dc4ce87b7074e0bcc18ac41b0a1e1fe209bc31b004601b4033862f026e1f3440c83a5074e0bcc87183150bfa16ec1ae4137863601b4034813706b50d7605f81950636008c03680671eea2e046c08d871abe0fec5cc435b998a204a18dc62f063622e4404852500ce0b24035835b1dda07e21adc80900ce01b401187c7074a0c7c18ec1b70a8d0c6e45c82c9019602fc036806900ce0c741d283a70676106c18d845d06b60d746ed905909f635bc41387650b663af21aec31d0636019c03683a7074a0cec05f80cb0d2211721adc69110450c6e18e82f306350c7645c862f1e450c6e05f806d00d606546a88d810aba364a18ac06d00d610ea183c57f0ae6204a179c4511fcd0b2618382c90f4a0bcc3ce899d0f2e18bc45c87a0860f1e1425987030f160b243d287fb1efe1e3a17ec5090ff10bce54f87a10c5a15e43cb806d00d615fc4bd879285931e143568cc50f410a3618f83a284e7295c2c08af484a716842d382672239091e12389a3085626b2123c427085e26ca122c0d10955090e17b8108847b17b42f98e3e8477276c2c089ae813b02745808f33162908de04680ce8443135c20890de83a712ac82c861b0395073e754849283973c8454641a98c3a066e23c8477006505fe01f81651b8905ae21585f90b56190c2728ff082d3004c209877282bf)) (q (ReplayFast.packedGroup 6 0xa7616f80ae82670a1c83e40af815e2484099889a815f02bc4978133114d02be057858511e23a9c4a7829d07e502be057813310bd0fce15088871c46413c47e43f180da042486b89e687d30db42ed8ec287cb331408443e385fa072a1f0ca530b0a2baa1eaccc515f90e7e6628b0685d309d47b342e783be14cc804427791722be2139c473071108862999024843f0c7c8264213896231d2108c44b0a41083e103901e83d73c044d84109802a29840f58a72807700ec61b40879cd2087a034c5c500d2042200ac0150792021a0ccc46b210106167aa89ae810f021c43b803d010e2164438830119860b9477f8872810f021c0cc818513d6044c16e89610337055c0b64199810e061485b89ae830b04cc043c39f010e236448688ee810f005404382e108d206648408184833342044a64185921a2572043c19913cd01a60438068828b448c322403d807a18cc1f0803d0c5e00f4107839f030a09dc0a2839f033608820c2c221032235d46c94145830a265410781451dad061601e862f0309038605a848e807b005401e89e7096a084a01ec01501c200f425f8211121a1b1c16e895c807b00f413980e1033609de43a813314e1066e73b819a84e709cc1cf822194a62974057822081c3005425a80e0830b0e7c01e82e707aa06146b6827714e2295c057c0af060506161078184807b083c01e88f085cf0b14070c39f041e038403681851aea09dc85b887684ef15fc0998874830b297c478813310e1038611081850426083c1108635007a18b43e487c514e221dc52b83010a120c0c28782e905ce09dc212867f0dc2038427843e18426279a13fc27f0506033a1eac20f073e06421e7c0c303190eb628180ce84e712d400a420f85be083c1e48014841f083c004862d0f95083e1cf8015075a001403681df08d20f3c139820e879b0a1c1b3427385a60f34139857f06061f043de8a5519960c04287850905d20b9c1fb8cfc84e729c4139904f14650f3e52e89e714a60054169904f14560f3665983cd02420a1c8898032879b123c190cbd7222a0d1c17e832102720efe3a182c2875b0054234822105c218b4840896083f73abc786864a83ef07ec07481f6837307ec0dc81f681d303a4040406d80da26ba1cfcfe5002907560fb871d03f5073e08e8faa807b23e473b88f6802b00f44f081d50d220052051c0e30155005600a80a3007a28e45208cc3212a28ea01eca9f0079005e00b81ce846f005c11b41d3802e074a0d4c0170351072e00b81ca80bf005c02f42bb802e0aea021c01700850a1e00b828686c7005c1b14239802e08e21cbc01712e5083600b820c83a3005c0e84103802e040a1cac01720590e4e00b85de8713005c84340b7802e02da1c3c0170ab50df600b91068097005c025437b802e0fa21b3c01721990d9600b8cb086bb005c885435b802e449a1a4c01722a10cb600b8c6481b3005c06c4321802e178218bc01721f50c5600b90b0860f005c21e42fd802e42fa14dc01705350bce00b85b8859f005c7a942cd802e4042164c01718d50af600b86ea8317005c0c54265802e2f3a10ec0171d95033e00b80ce842f005c2294033802e00ca05ac0171d5100f601e80b510ee40cc41740b5807a2afc21188f88147028c4f08015147e1b1c16e89588147028c00a829305ee40dc31782c50169028e13280a3042727a473b89ea814700540518a7103371b1c0cac2dd12c1028e01e80a3206623da051ce7704c900f616f8015953e005401e8195002a00f4051847109fe05d48148d451c91065627f9029070e0f820b5c19b21d504be00b844c8147005c7d184f7089900f601e8317002900f6051812f002a00f40b582e1026a25320b5c01506020b94616403d85c2257c27f821314b6081c01e40a3814600540b5819513d208464868a5482d7005427f80a3002a06540b589e103ab243451b416b802a028c0ca816b13be413c4f2416b802a04bc0ea864705ca377c0b5864705ca0cac23e84630c2641c416741d5814600544f38195033324345294195897201c2051c12f002a0844051819909fe190c32385ab05ca19c43fe82010282004426f819514d9066e0a08b588333005427f812f0332005405182110c561834238821316b2136c535814107563c442d5819a833339dc108419587563c42051c211014628fc73b8a4081470844051819514e207540cc4195802a39dc51980b914ae1ba41d581748147065453880a30c5506561088e77002a13dc51980b91ca6299c0338a6d20460c1c0ca421184ca28e2097c9a52096211a00aca9f002a269451c8003026a256200ac003002a291c5278ccb12b5005600a812f0006084483d813512c1084652f87b511720b5452c414b8a8211f2097c9af135204bc6658948825f0b8481988c8816b127c15e4015953e005204ec1bb042101b64d4857f1359005600a806d147e27844d28a39148215fc04e8a3d20460c7c0018959040e3a947818bb6813b28e4520828f198602d451d406d80da0874523406d829604bc1328217013a083c83d8a7100da258413a81bb1c2d01b62328f550a8201b42404217825e09943168a6d042e3e92036c2e100d90a36001896084cb297c12acabf10e108863168a5e829706144d4412f829604bc10eca4d1cee293a097c12f04120012107c9e90afe27aa097c46502960614097862d14ce) (ReplayFast.packedGroup 6 0x359a179c62b060242720f0c5c7041501562e781e10ad901260248055198a0bcc45c8a6885eb33fc02984ab0a9a0c3412a42f38afa2bbc80d8a8e859f0b3c2be8a43206623ea167cab9206624ea12ac54d1a46153a112c4850c39062661b808280ab015402480050012284c06f8189027207de019836503cf0cd42a6418981be284c004805303a615341868188822b00242a9833505e501560248625000a1c1c00484c5060a0d1468e85530a9a2c0c02a8ee306ca04e472384e5189a0b9477c83010229014e297805283133ae434c85fe82ef113c21f80ce822b287c2be89ec8167059416c40498c4a001480e905d00b214ac0048049203a417402c8009066a0bf402c852b001207040e5404980920c1403ec46906cd01261a68cff098a4454059837100fa129a002c049022a00141ce800900c70d241cb8208809309540f38115000a01241d781770962018c2348c7506b2089443d834f059e0c3418984a7150613e41708063069e0c4c43d911903ee076c3ac81890b4e17a20f3c11504aa001417a84b106b20ebc63a80631e1e04920bbc17703cd0bd600481e7079e0e5c7d44047a01e011c1d44255800a045412a8451001212dc84882390a31095617a836d0afa28e42be825486db012417a8aad157e229208ac36d071200141b481148713001408a8049002a160c2be838520362a121b6c36d009222e4574412b8b8a04aa1c2c0dd00120dee8a78373872e033c227860686db001408a8583002a0da6004914f072e002430380dd08aa0dea08ac8b9022a01241ea4321865e0c5208ac575009204546628aee822b33142ba8049143e205c39f80050bd6045217ac0490aea160c168ccc514d10aee23484ae853b123c1cc8492852b17341b9856a8507170c2ff4277816a0d9a132c44308aa033a131c2fb019d084617a80ce8313002413280cf1f2a180a057cf9901c60eda03ec5690aca12ac15b90f71eb101ee897848e80c700242258ee704720842024c00500120b54024807d198a018a036c3970c01012603e8049015e33140ef857106e610c4002800900da062439a849d072e3e64112807a83130014036807b09620622057c005009201f40ef9115198a02ba104c4570c0d02be2e6800900da0e5c7cc807b06b212c41a78c7480f72afc0574049998a077c02485710862001403e806d157e02bc03d8189094a0efa0c4c1df0ae20dcc2b68617222a00242548139072e0e4c084849102460aec4b681f880f7077c0248571086212841df4049998a00142e6807d03be00240368abf015e11a402481890d5e3d643a182c30272127c03d835a831317340ef911500122e6c17e849d1eb201ee00490571a9a0e5c57f4049800a01f40368abf015e012423485cf0b9a077c88a80090d5e391c1ad80cf072e01ec08481f902970aec249404980fa01b455f80af08d2077c88a80090c320a5c14a82fd00123bb40848493057601240fc410980b22bfa03ec00503be0dbc82f8109173616ac2e585cf00fa13948228009019e01fc0028455074e12dc272814b0a1228420a5c0050012033c03f8455074e127c1df407da0be173c0ef810906de0024723835b019e0e5c03e845503f201641d141098b9a0db42b840af9486160c55a406d9156160c43c406393da160c50d404b88d6012a01eccc5162100163128063000a00f42ba857f00da0a0c55b406d8afe15d455f88ac80c7189401e858300c6098c1f240638c4a00f42c183e500da00f42bf80af096606242bf8063196d01b601e857f0b06052c4f4803d0b06189408490d705be01b2057c85d0c2e077c1b78b9b20be00241048da507d217741c480cf00fa0e841d280f1015d052e01e857f0266052c0c4caa70fba1f8408a89fe829700f4315860b02963a9a08acccb0a12143c181830103120fdc683403d822a00f413b4287876241aa01ec115007a0a1c14e839e854704e47c8429d8c4a3f941c2428783be045401e829d1562229c08c8f61082e2b4465389cc822b15e414388a5007a189400284b705460f542bc8fe50c9a01c455682f7159e045477d89ca850f0a1c2c2862507c90a8e1518579007a1894002892b114a0b445678f7f155a41f408682a1051e0b7c4e542d1896e15e403883d4854700f42c2828711e221c40ef829d229a3dfc20b8a47194e26a214ed115001211a41d7835907990a1e01e8263896e08241b784b70c9a13ec73f84ad057215ba104c36f0012077c1b4885d20be07642998da51cfe00cc131807d04c20e94057c05903f100f6057803d15d60f842bc8ae902662a9455f889a807b00f410488a70c4a001455f8ab10507258c83e420983be00f405786250012285c4539115157e2ac423482d3026629741048cb306ce0c5414383208413406c5434133801204ca025d0570d4d00f614e85790c4a00f400289cb114a3b5c086811920fa2ab201ec29d0b0a02bc00481df07e200f410483e90096266c42f8a1510ba0dbc82f86170c321774067828305860d84257428380fe217429b86190c2e0dbc147836903be002409c839307e607e4151828301e225441d182d10282318a1f9c1b7070e0aec824849313f1012e3a18585007a0fa40ef800910ba0dbc82f86190bba0b0c067813900fe0e4c7ce81f900960e8424f864687e30a742c283f1198a22ac825904f156a388c54543f18c4a0fc2099c13310b9)))) (q (q (q (ReplayFast.packedGroup 6 0xe8c4be43f7936a25ac8758a9281eb0c7c0db80f4843b0a3c10e43f5a00a316c0e8833104a90df6509852d07ea0df20fbca1301be07da1beca1318b6074486a837d200901566a6805507950fd614983f38a9a153c02c81ca87e302dc2ff40db927e047455e40018002036c1158ca886bb126c67c43499186044c422432186922642168c29718dd0b3e32d824c835f0a5c07e81ae801b014400642bf85a22bd41678a70835f077c15f402586420d72005c1af001600921f4c3ab0402169a1d2c00305c5098e1d286430c8a13f413143678a660d9a1f2c097076231ca1f0c5cb0c01032e5dd80ca84ef00bc13b402388da008a01dc41100750f6e279851c87ab17543224169802605a41e142d388a22eca02ac73708d635341698054877f2eec07a852d06960efa0f0c52d0b4e078487943cd80320e5a091c6170246124a1e5c469066e34ec1e0c34b066e070a037c46919e201ec32d806e877f0cdc03e43b594fa025c4ba40cda1e6338c10c80cd041506a61b281a8875314448638306874f225c1d88880874b17642eb80ce843b081c7368f430b29005e10e80168747025c54043a1860e0faa026c04d03f10c9605e808081730c9405c439f88ea3bba1cac001164204ec60f438f931a408c4c241038066040c07e84a8871325c4027800d014a0f9c0618eac849f09441278ddc870f036c65042c183be0b021c2c45122ad0dc60158091017a1f5c030844906a1083601983c1041901a62e280690c850db62e284c882bf43140af4369891a01ec7a0435b94da28cc1d88a4e835706ac09d84e2865343e430041f19c1607c4104404d809a3ad423f8080864b0d6c559832506522a221adc327065229f21abc767040e1df2168cea105a10d262b9898a866b394458443139d2a0c4c71042cb81e20b2a139ce4b04e600ca168ca71146610ac52b42bb85a20aea191c26704310c4e2c88e9e846b08d44a0430d97162e3c2c88b8485a32cc416842f597e62f942c88bac85e70d1422c40d581aa3a7c71e85f11d310b465328a72859f109c54b42bb917629ba15cc3970c0d0a0e19f828283870d9403e40178d56043c1a28dfd12e2014400b81c3014a030c07283cb08c100861918020843b0d1468f40af815e087215bced10105048e091812106c906fe132860682ff3e8c0df40538a56014a06bc0d702fd0aae00a8a6083cf14bc0f3424d88da4212096c24d025908f6002862c81ab08f406a41bf89ee06fc32185dd07290a5600481d9016909e6259849084b30dbc1ad424781ba033a112c4a9071e12ba101cffb0a9907f61968644836b119475841a384ca180a023cb95008d052e1a2814a822b04a400040d98a96089203ac61709ee0ed4035404982ee181a01ec4a3058500160028075045e01d40028009009209641a1833105fa07f47ce803d02720ae40da81a2807b001403a8259007a00242a780d91d8e0e3c723403d8092045401e807503fa002417d82e50a06033c03f81ff04de0bfc31582030c422afc4fd41fd8012001403a81fd0012001403a803d00920454129825906860cc417e82468347253c45c81a2840721842bc886283ff07fc15681f883fb04e406c41b98a9642ca08ac07506d200f2085c289228101d6024800504a600f412c811500120d2c19b82fd204a07f47f2846906ca04e469d848b021605040dc834501a20aec2728247040601d2123c2c303b60512101c03d05ca0bdc3fe824704f107f608a8469000a09641a58009007a0cdc17e902506ca04e40248d3b0916042c0a081b9229e03441cb86070576106c27280758c56142c30584d100e906e627f9020822b0014024803d001209640fe864d09f603447238115038209541c38473056a12ba08ace47022a06e467f84ae83730abc15c81b883fb096418f8005009200f4312800903fa131414a81c90382152c0e582fd061a080a14ac625098a0c7c00282950a9e14bc155420396f2080a155c625098a0014129803d19fe436c0ba8202852b0cd408a827788ea34ea0fec259009200f400286250012453c06e838514260e5c0678ee50c0e03ac26282f504ee0e1c15b82ab03f909de1ed82b103f109660028f9d0aa5015619b8054807b00f42c2857904ee001412c822f05a1052e68e85530242052a145c6090aa50a0e7e1855308da11bc12a404984b2001201ec0050092096445c803c84ef3e7400282590625094e004852d18b640140e88d6f142609541be838706220a4c129420384ee15e42c2820284ef09dc5268357147d09de2be8ab706ae2b6212cc52b03be4454859800920ba095650981c9006506d61a18c5b00120b341b28649036a0b7c7864085a23e0b0a02ac52b069609da024c005009201547d484510012036445b808508a212dc23a81d1027212a427c82f0810b0a2414580ce80ab001402a83050092189438380091426122405a8085001214ac1b3414b860a00242a6861702950216182846909620ebc1ac806f9a76049202ac625000a1c1c0428049000a18943838055198a0b3a02ad01d04b20cd482e80550c0e222c141901d00b214ac14a800904aa0c5c35880a080ab14ac02a82950012115c067404980920014117806e83a314b4859406f8092001400480d9027201bc0e882f30627154c18f8cc50c56182c310847d15710bce6268cc505ca0bca037c04900de001212dc21b04b6) (ReplayFast.packedGroup 6 0x16611e8059003a0144036808308ae000c0558115076a42641d1405980a20074336823d0032001c62f8129038a325a01bc00700a200743368d8b00b200dc0038b82806f0074028823d00da01e402c8007006e43740318113010500de028802b0032001c6cb8c9f00c2058c0bd81730a3630f468d82271af6034c01b809a80c3001c64f801900c1020e49f891d07622412031c23d0056006400e82df05c21c1c194864700c60abc1ab8cf680f3001c6b6406d874e22c2030cc5f0251016e00c80070a3901660158019000e07c42a98eb50a3900ae00c8451175d006600e801920d23ea420c826109f617a482e852b03c6402200cc0591426007434884f909f61c1c0328d5900b6181c30084570032033c2e7827702ba02dc1d2401980a21a4427d8707003a016c3008019004e00ac026901d06aa0d3202dc01d00a21a4427d870700ca13e41e383970146020a02cc051003a0f1c28885ff0c0e1064142805909f60e5c383808b0105016628885ff0832181c02884bf0c6207bc1e6817080a3001c22580511de225dc7d7801d015d0146348800700a23f7c383405180a24174225801d00b201b400180df014901660288007089625dc00e905d07d610441784051800e25dc225801d00a20f6c1db40518896222c303400780b2145c3038007003a08d4032805b01da22dc02882e3079e08dc05b405180b6018c02c85170c0e03b445b869100a1016e02c85170c0e144c0038faf1ff207bc00480910116023472f8e5b1cb234ac1e884cb0f9d0166348800700b2145411c8607011602440048faf03de08f43ea83d11cb501663488007036e0074773851908a21114336805900c201e41b1826d0012028416f82e10e0e424c02d90271eaa1dd202dc351104214a402d40a1800e3e2c348801d0006020e11e80090ece1d2c41087d507ca1fc203cc0610c02097c24382df02dd018600381c700c2146422882e30d22193438340619be24002003c691000d016612e866d017d001e82e85530a9e185c00385170a2a0162003c0070bfe00740768281031a0b7c142854f0a4608f402d80c70ba2014202dc5ab031620841ab859480b33ae4253405187f61c1a026c0c5018e17a2003c601047a417402685d10ba6007402882df02f2062c1708eaf0012001a028c209031901367d4801d0e0e057c0c6401d803a112c5dd804d05120fc2026cf990039007e440906f107d007600e852d17760a4c79090f702d20df200ec52d0a9a14b42a7801f003a0db4296804d09e6016c23883de809b14b40f08d6f0431007e2968c5b1f5215341698e1903c1007687a8fda8023252c4c982eb12a5003616f801d05ba00341de8011019608b419e801f20ae0282006c083001a0c6400e82dd009a007c15483b900c201e4353805100b20fbc22780b784223dba03cc1a51ab1003616e804d003a007c03c804b001902860068deb07cd020e00e82dd009a007c041814300f200362248deb001a0fb2026c2dd003a07046ac847103ce00740e48f0b053607dc0ac84e105b60ee41cb83fd06e5007600e80cb0a9e154c06f86170c3214c478581a902b213841dc85bb057100760d8801d00230ef408b8011024e169410685c9016e05dc064401d85ba007416f804d01ba01e40bb806180321cdc1b8404d803a0b7416f80a102620134144828102ee0182026c2dd05be007405081311faa1804303817704d607e47ab804d07d901b60718dac803b06c404883b90776020c26c82d7003a0a644f7830f085e01b216bc3b901220b5c1b98397227d0b5e828808306323dca0d8c2dd05ae0ef46ac81b30362020c18c861c85af0b5c7de43df89b6153469c83df09ea33641784115838a0452229c7ff0a1d073617b829302b500c630b854b0925007e018801f0399113629485b71ebd10f654f823d155110e60c5843789ee430c0354435811e002441087d51a261fc40c9800307620d5c70d4007800e1d9a219cdf31d3a157c74344319bea1574744442f883219047b843299d5e0ca2212ce7b0e0d08761d284ff0f55073e0e7886b022623aa0cbc21d032d03d682a80f51b19065e50e898b06a224e40cd8351032e24e203dc52d00f50f4e12490e4843b08742124351843a0b7c4e9421d86a20b8410e8afb212e3d5210ec98b1eaa06dc1e98b1318b6153c10e8b0c885b153c10ec5230439109616e89d287a7435c50e420d82b208321c3c11302d90d4614789390542065e08988ae81370c241e981970d9e026a0d5c48506a100060d58001070d0f4672c83d118b9108e138854e882f105c54f800514e1105e54f862d14e10c9600c8324881f189c780862114d1101e30c8dbd1b550c3e14d82da8417082c04886070bfe104c1cb420b8cda401462d8059061e101c105852d01220c5a19ec1a50892103c116833d00a20fba207c4491aaa14b412d427185be08660d282191c3209c4877422d834a073203dccf5045900d6422820710a9008e234848d063e00d4576807b0046388c40082fd081e09dc1108af11bda06ec20b440f88d2123418f803515da01ec011840f082f000c4c1440f8376200402f8ded15e1101643f903a878721fc1e1440399322dfc09d8ce488034524422435786ae2082102c20510410ffe2028d8f1b3217c46b043fd84da1802091c33f024615321fdd14b019d018e1ce806287f301c41d48ef08747)) (q (ReplayFast.packedGroup 6 0xa92011ce530669002e002802d004604a419f800a8047001409c801d22120e441c68475044a03fc086812906720cfc09c8027003600b404c84751f6e0644011823d0c5e07fc0cb8397029e35ac1568d931aa215646ca4023832242cc09c84751f6e009c1bb82970586101c31781db00460eb40798003008d008e11e8191004624c450c8b0921ae351c6af89cf0136010616e8984804708f40118196807f0b7420040239ae6351c6c98d5f049615cc89981bb037a09ec3ab86b916b609045a4401d800a12cc0944005800a122c0944005800a007409c8297189900760178027003600b408181392212105413b8005025200740118055000e0b542824023805a002a00ec01b004e00bc23a827706ce00b40818361003a006c01782770f760d3a00ec02d068a002e0019118800b11d409c8297005e006c013802d0252122c884810300de139411081af20ba3c3c35780051d6a07d4005808101ce2fec00180c10252086c7bd8c4301aa14244c04005852e04a40378139221211d401781af004e006c0168103082a077c16186af058a08842aa81f90592097c13f821b118200141638d471b2a354449b86a11e7e30ec66a8d56800b13947b584fb1b2600142848022800301048a7803f05aa0e5c030860121e200042a68553003a186409c808f1899000601f80af229e0e5c30380e501d618042d590f114262a7c03f80031ab2024414982f7206e0b7c1f98b3f09fe148c2a58151020a08f40508001016625aa050c0bd1101024601f914f072e43c450980af0c0e03940018d5900fe19b407586010b56010416a8a9f02ea024405183c101420a5c859822701b2148c36f823d02820fdc0598001017b22c47b68896816726347b6897c81470244020914f007e0b541cb90f100fe181c3368175015e039400180ef153e33fc77282e3048a40fc5484091a29e00fc1cb90f100fe181c3368175015e039400180ef02720f0417190fd1521023e217820280ff00fc06e837a807f01fc0878041153e0024262803e80ff2a7c03f40418d5a00f40c9804105ca2eec11e877d00060812020c03d00820d4c356803d0082344c0c980c7017a0244047808d0c6a1174051823d10021fc43be88250faa0a3c1d8842b0542385469a8beb0166399a051cbbb047a2082020c03d008200f4356807f9776024411e8434807b01fc01e855280ff01fc01e8be080ff1ab40db807f05be08f40e282a480ff3a9c021d0cf1eaa412442a403d81920d0c198807f008614c418b803c80870d0c19882fd059a04e423a82c3044a076c1d6403d805a02fc021834306620bf4298861d00fe028c40d8d53007a07ea05fc02d018a0d0c19882fd00fe02fc051815b042a0512064c0c500fe02fc05180c1028903161a1833105fa0dbc29581d904e502fe08581fc80ff0d0c19882fd05ee01fc85981cb1036010c0518f0c80ff0bec17286ad067e0d0c19d861706ca14b42a58139047a089427284ff075a01fc0ff826f05fe28045058a21036a27c204cc36b03a5022e76b80b6809f15fc0cb404d865a033c322825f0c09002e0d0804f0252002c481403f9cba0234047808b012234fc7108c7b007e344415882af1bee39cc85d819d0302026466980f902ca067c0a682d90b1e0c4c34a86351e9a1e6402640999cba00fc688808f1c420ac4157824f011a42ec739808b18f634fc05f86b702c602640f78e3c817f37dc6e486611af900fe0458c7b011e38840468d3f004e397435180fb0d0e3cfc349803f19a602fc1568e7321763b241288d7d02c63df46e440bf811a34fc351868d1e26023c7108f9f1bed00fe0468d3f0d461a3478986870cd603ec0488e95011631ec0478e211cba059401f80d7097a3a6485d82ad1bee2cec741830b061215547468eb91cf902de54f8016815f453c1234017847a2152007c00d059e005c1a2805907121fb400740ab953e08f443b405980b20622052c3110355028e5dd83f48043107c01040a1867e0f2a04dc22b02d9020e089816680ef43cc1008ea2806301c403b8a9f010600c4050831f01360d1405180051e0239d447d811d1485028e47c8d651481028616f807681370b7c18f823d05ba0a4c53a896111f228cc536906507560d6c6b28a41195611ac2728f651aee065a018c0710a9a2a7c298809b0e0e154c0db82a5021a00c40e7409b8aa614ac041823f057614bc54f80770526071c0e4809b01423984712800903c60b4401940a183de07947208009000a00cc53a81970c460a8c31d409b882e026c002840e813727ac13a8960810701dc0e88bbb0a5a0a4c79082550a9d01de54f807680f3389c62d407782c200140f58f55036e41742074075a1ae27aa038ca9f14be3314155402b81d600aa035c1230e0d019e11883e920c9018e198901c80c30dd40688ccc80bb2c641758a2280530874014806b0bba13dc03386471f4605fc02e861b09b60c1c15a8fa117e901760148fa302fe01c41d48077005205fc27b8067080900a60308ef11f4610dc10b83f900ea00a402e835d026d01860358fa3043a10e4209807680b7044c4934059801a0ada028c323019900de29687468033109c1ee40078032001c03b402b9d6a382c2a940079cf2001a00ec5530a9a14bc12a400780a2001c00e8c372076147200cc69100b600ac00c803700120164097870680b30164003801918bd) (ReplayFast.packedGroup 6 0xfc8028e8500a100d60188ae312fa010c5408a0b00da2b7c02a806d15be25f40188ae3141609d40218a810c6a00d421487f104c6030c037804f0bf501be03783d480db25f402389c100622b8c5058043150218d401a842900ea3cbc3dd405580aa2b2a018c03105be1fc40188071032e0b54036870680e3282c4e080710002008a038c0310c6a0bac7838adf0a5a022a021c031008618d40388ae3008e270403b8ad304920b842128adf12fa11340cb40778062023c0238135138101c6018807115a60b8404e82df15be25f44e0807700e902760388ad318b6011c71389c0811f0b844be4071808601c400e8581002a02244be80471382083c1738ade80e300c4170807081130b84018403f8b5616cc01f4043808602245714043808600d40478ad30b020272047c09f1596023c01a803105c2052c4be89871415027e0118fe5011f003c8258aa08113008c01882df05c227044be828f00023fb456940758306065a023c2df00632a7c11e891d00ea270416e897d008e00c40474075847a028448e4071813a25f2033cd5b0029003612182f70326191419685d11dfe0374149800d02ee0224731809f07ce0ccc0c98293073e2a0c0e681b30065013e2bd8585032d00762b9804e802b2a7c11e807111f2019c03a8a75002a01dc0cb801d14da3d540db80a2803b01c447c82e112c200740c18416814701d453a8c5b002901c603880a1851e00c41504071935e06544f5801d0d8e105a033c2df135d007600e800700e202a44b081bb015623e415280318226003a00ec0a305ba00740008014803b25844f58a57015623e40508a4f0f8a29d4273803103760c0428582a5053e0bbc176811b0222184430682910606151c31c801d00cd02ae16f80a281530b74051c28d135e028c09a80708143028416f800312c202a403881bb030902a605080a780021c1a050c0a1014714fc0008030814323e4001896100e229dc0cc8a40803f007c11e8abd025220ec0c88592803f08f454f8a21127e036c11e8d651dae095c180831f0656275c0b6814105ca2a4c04982dd1ede0fb481b86450632007a04dc44b1f5e00a41b68c7f057a1bd41d0404d8b8a112c7ae8289009902662928529160101fe03f84328123191c20c8644811f026c152408b88460f4a03fc4310ab2155c6f1407b8152180203cca9f047a280203bce2720b901be2ea8ce306be0acc1e1406d818a4072010ca01004210f4363830115820b94181864704de139481c850a804319341728a011bbe2b041c2800706da424c5208ab3157a3f2c0cb401d803a0082033c01d0259018600e8f0880b32a4c4b58207136901562158ebd18b616ac0db8076807f227c0cb40378c6207a431785cb227a40a201ac023006a08f401b8ae3082e130c564890d141100de011823d006e0054356803e808f0c0c505403f8fe2037401f4043800625f201fc0af051206fa01bc007006e278c4868a44806f1ab45058007121a2b2a01ac003004600d411e8036807b080403d403794161b1c4be40358d5a278c48686911489008e11e8ae700461ab45284023804608f45734023913200743f98691141a2b3431784b51546046409e83030602114c2878509030e092c21080ba803f099c2ce8bd2802f102c0674013961200a4576400f90ca000c02188b3002622c401e8845001e22040368017006a20fc00f906507b20c7c20d8037000e008c0c881a702da02b424481c4806f211445484011e222404119403585be005e009803d001e01b445880b7006a005c7aa865f115206dc82e8196801f004c4588845006e22a400782df016e0a3c7aa8e6d05d606dc21688b4801f004c02188b3006e22a441f8aaf111a003c68e810d011500de00988b1108a149c0dd801705be20fc53b82a50a8e2234086821e802f211409a80b6802700dc4408047002e01544598013007e316c0db82dd108a09d41198060807f065c45988a9007e319a009c533007a00dc02a88b3008e005c02c8ebb002601fa030c2df107d0166299905a80ab0b040cb8047002e0b7401e803700aa211444088a90802330448882a510ee0c7c195810d04f2223202ac845110214b462d854d036e0c7c0f0806704e220fa023c079008e3d5201bc003006e02dc02c803700f202da01bc2df00aa223416e8845006e420c4544055907e01544548a7700dd015608e80f4807b015400b803d001a22cc021c00300fd00f64408061116a00a4450804311521c9c80d803d10ed015602188a900c222d402a8ff5011d015602a8ed6811f00a44508d1f063e0cfc1a280ab110205d421383ab07ad01560e280551162023c1708844811f01840b588b480ab010c03c88a88087010c235908100062112021c53f011e0b7c02a8042811f223441f81c514ee01bc0454061a1ae005c16e8061116601fe363884480c3435c00b800d1102018403f884505be20fc00f906102da05040e2846b0416138203fc06500c3435c00b806100df0b7442240619152435c00b81bb054a0b7c0dd81c508d6410202cc4011ea901561708400808f000c200401d847a0072000c0070001008e73c8058803b2a7c00e8be90e91007654f8c3905be1dea00dc0050249002e2d180a70b4d001609c801d2212002c0028129004e0a0c3488475044a13ec1c6801b005a02647db84e5021a0c7c001823d032e0ae40118b05211e))) (q (q (ReplayFast.packedGroup 6 0x6400481d90629007600e800b0032388c05b841b063e000c04f8133202e02aa00ec01900120074787827d0726416a012c0d720810076005801300320024199800301ae007405a9040803b004c00485371eaa033c14d9024802f002c00b8469011a004c02580030052027a00bc01907320d04197838d001211a42558cf101fa0e4c01981ad2011002e00b800b003200240ef801d004a0d1421f80031d6a006c6788397007900960ef8009222a0d3c82e81b904a900760ef8469068e0d2c084801d059612c41b4401d8ae217f408440178032077c23480090092005c20480031d6a00c41cb81f8802f00240248019087615c42fe8eb50026003418f88031bd9002e19f8e23000600641a0838d052a004c22a8443065e106c004831f003a0a7400582c10b75002e005804101fe005c0ee8258803b0c6c894800d0a4e151c57980a280330f24037831f0032023403d401980320f2400080db00120c7c0128049003a004a012c0190792036c18f8037004a004a01bc00100a2106c18f834500ca01d480b808a804b000400ec0031222022a00cc3c901b601bc18f8019006e0cfc00980031222027200cc3c900de00740128019068a02340328019063e02ec04b80a70836405c02a4025803a0f2418f833f0006036c0098525012e06ec2a3401d8792036c18f803707360e641a0833f0026007400180130a4a388c20d8009009e009400985250a8e075c55d404f8026151c05183dd037602a40648301012a142c18182ef05da13a40304037879201bc00c8345011a029c0328091016602f4027803681230f2400c80090696284c05a80db0c46094c00685bb050e16dc31c84e50081023619f82f280df0c7c0378451067e1ab403dc0db0026244400180d880df1a442588019066e0d2c0048a13062a006c070401981b60064009401586fe0052031c3810029015e1c58014809b0e0c00a404b8b020052005c4e10015006e02b801a802f023400b4049953e0132008c001002100de059819b017500a68408012800f0c9c00a4001953e001c00080130006018c02580dd005201240374029800e051c00680010026000c01b800b0052036c031804b01ba33040be80150b56068a025c001153e0a140038063009501be05e813500dd012e8a78396806f09a401b873700020e5c01b873701ba01240018c2d006e012c03d8737025609a406e864119560f1443f82b3054e075203dc0370e6e01ea031c013011204d40314037800200dc0a380dd0052456c6898c2d0bfa05dc13280af01d62a7c0ff80db0026026405c831c806f09a43038d13072d001e003819305ee024415c40078052001c000819305ee0a4c09584ed05be30b401b400785f2051c54f8006806f057475581071ddd001e04d819304ca005401480db001a001c0788001002615dc4018fa4800f064c0bb800704ca00da04dc007032605dc13280eb006f0cb485e864280530b541f0826f1dfe0b9401b82ff018d001e1b68691001a001c0098385212600540148f8901b500a600680290992002c2d5800301360524051c1bb0179026e26485d3229e026a047c427002901c60aa800a801b000c00680a50146023c0cd804f8226003a021c553002500360478071001a028c02782eb00860bfa038c2df00e1004e11e8012806b08f401a4099847a0262010c23d0041016e11e805a80b308f402c400f847a003a02ec23d00b9004611e801081b708f40cb40d9847a0c8206bc23d211d035611e834881a708f41c740d1847a0afa05cc23d0171033e11e823a819b08f40e24045847a0112065c23d0765032611e8762818f08f43d140c5847a267a05fc23d144502f611e896a817708f44f840b7847a2a5a059c23d120902ae11e8942815308f446140a5847a24fa051c23d1441028611e8974813f08f44c8409d847a260a04bc23d12a5023e11e898c811708f44c94089847a1d9a03bc23d163101d611e8a9a80e708f45614071847a275a037c23d136901b611e894a80d708f44ed4069847a26ea031c23d0ef9015611e88e480a308f44a3404f847a2c5a00fc23d1229003611e800d144100662bb8014801b000c11e800d162a1b1c4c6400d847a013c49f805515e2014417b882105f2024416e898d0002004c00f800d15260e5c0df8097002a0c9c00c40558fbe014611e805100aa000c4c64055847a1b1c0008b1480a308f44eb828f0026000c7f6898c809f08f40278a21121a2bc2027c23d144208f4027823d05be275c170898d026a004a027c2e1000e26340398b14809b000403540479f4212ba020c4db001500fe01180d8802728640018985002624c445481130335004e16f89cf0026435c5844013801e004c4988113143201041bc8013807e011c31a8012808f2bb44868a18808305b40ab804080272c2428380131f9a0b8450c82c7101626146ef90cb160a2c041ce804d00d1010e6e18f54807f0b7c4e7403d821207e405286a6806b276c4cf86c7129500c682986a680470cdc1a582fc80172a7c11e800300862a040058ad312fa06ec14f82a50c2204342a3831f064e0cac00a82791541002e044897d008e270401a802300162b7c1478e6d05d6282a005c047138200d40118a0b12fa00c4571827500862a0401f8429002a002c0cb85b3088d002e2968063007a002a01fc97d00622b8c50580350046011c02182750bf2) (ReplayFast.packedGroup 5 0x4003809705ba03140068001000e0b8404b400780020c7c00382df018a00547aa40078002088c03c80551d16001c0624015836e06ec02140018026000c000807321ae001c03440118022004e825800e8023008400180a0801b032c76b400b9dae046400740098006001e16f8005019a001400380050012343c03c4009801e066c825801e800f343c05040058792001c2448007000611a423d8013000a0ebc68e800902c6029c2478493083a11640688023001643fc8528ed5007e0f047b283bf02721b7c0a9869f001a021c2f18c5900e200c400b804d05e9002e0038005075e002420e84690926347400980a701a211640078d69078204e400c84028013001c0028d1d075e003c0098011002a0024287805a8013001c00283af0322002c1828c9f0012070a00ac191001e005459b8057193d005600e808f00b500460058007000a004c1928dfd0385002e0018007000a347405683af0322004c0168027005e04e40e883e30a56014c008803f0036002c074802b01020304061801501a2178c64c83ff008900560008dac801700340078395081a002c20180d1002a015c12d8699166e0c345b9822901a90046826800580220484002828b000d006e234803b008d004609282df000e004c09280a7021a000c0084013845e001e1e4800680233b5c01a40078022001c001801308d242040868ed700d9001e00882df000e006c109400785be0044003801b17c1001e00182df08d23dcc2918013002200cc04e80a9001e006c003850f0a8600940478754800f000c04e800f05be02a40098007017a00961c3850f0126106c1f7401188d2419c0149067000600dc01282df00220c0404b4037a0ce000c1d7809d011211a4249831f20fa003c05480d5006e023c05e803901a6015c09f4039849a11a40589067001e017c36f8141010500de00183af0a1e0272012c025075e000c83e803300ce0272019c46900510096001801308d20092018c00d01a2116470f8e930762016200ec1130165005600e8063002a2e0a00ecb7b00ae360a00cc33f031e030c0f98c5b03da0304192834b1d6a0d1419b8a1320ba0074019869f0bc6048418a84b50031007619f818f03e6030c82e869f06960c9450980b5003a122c76f84aa803b0cfc192834b1426038425a833f031e030c0f98c5b01820d1482e85e30d3e07b475a801981b601fc1d780d0802f32f45ed8d05007203dc09d811f0d06198c22f8d7f1c5643fc75f400b8792005c1ac800b003214ac19b800900f9002e009801d00960e3400c8017065e002c018801300960a5414e8fe508820024092810101fa0d9c0ef80851d8500c61c6832f0732)) (q (ReplayFast.packedGroup 1 0xba4050400785be004c03440018002001c0088076800f000405f863505be01ac02e806b051e0b848558f551c22027a000c00100f2001c815800e800f) (ReplayFast.packedGroup 0 0xa9f000a000400483a48003001c0058003000e0044000807300f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27790 : (runProg 6 (evenMask 217) (s27790,get4 s27790 0) p27790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h54 h61 h64 h76 h79 h84 h91 h94 h96 h107 h116
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s27790 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5615 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z6886 u16 16),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7642,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4857 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1215 84),Z5730,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7049 u44 44),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3413,Z7822,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),Z5008,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5858,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2441,Z7259,Z2441,Z2441⟩,(R Z3984 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5295,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R (R Z6789 u16 16) u44 44),Z1825,Z1825⟩,⟨Z2678,(R (R Z7470 u16 16) u44 44),Z2678,Z2678⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,(R Z5648 u96 96),Z1075,Z1075⟩,⟨Z2035,Z6903,Z2035,Z2035⟩,⟨(R u57 Z3020 57),(R (R Z7683 u44 44) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,(R Z4887 u76 76),Z289,Z289⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5766,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2224 107),Z7083,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3500⟩,⟨⟨Z473,Z5036,Z473,Z473⟩,⟨Z1713,(R Z6716 u16 16),Z1713,Z1713⟩,⟨(R (R Z2506 u110 110) u128 128),Z7337,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,(R Z4040 u76 76)⟩,⟨⟨(R u1 Z827 1),(R Z5520 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1865 u116 116),Z6817,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7503,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4750 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z1119 94),Z5670,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2061,Z6953,Z2061,Z2061⟩,⟨Z3257,(R Z7732 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z321 71),Z4933,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5786,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2282,Z7155,Z2282,Z2282⟩,Z3613⟩,⟨⟨Z599,Z5053,Z599,Z599⟩,⟨Z1753,(R Z6744 u44 44),Z1753,Z1753⟩,⟨Z2576,(R Z7394 u44 44),Z2576,Z2576⟩,Z4104⟩,⟨⟨(R u84 Z894 84),Z5564,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1914,Z6838,Z1914,Z1914⟩,⟨Z2850,Z7552,Z2850,Z2850⟩,Z4503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4833 u76 76) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),Z5697,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2082,(R Z7005 u44 44),Z2082,Z2082⟩,⟨Z3353,(R (R Z7768 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z362 71),(R Z4985 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5834,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7195 u16 16),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3757⟩,⟨⟨(R Z651 u79 79),Z5256,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1788,Z6767,Z1788,Z1788⟩,⟨(R Z2639 u179 179),(R (R Z7442 u16 16) u116 116),(R Z2639 u179 179),(R Z2639 u179 179)⟩,Z4244⟩,⟨⟨(R u91 Z961 91),(R Z5588 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1954,(R Z6867 u116 116),Z1954,Z1954⟩,⟨Z2873,Z7612,Z2873,Z2873⟩,Z4579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4686,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1041,(R Z5629 u96 96),Z1041,Z1041⟩,⟨(R u71 Z2010 71),Z6890,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z7660,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4863 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1227 84),Z5741,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2171,Z7067,Z2171,Z2171⟩,⟨Z3425,Z7826,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),Z5013,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),Z5862,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z7276 u116 116),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5304,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,Z6799,Z1834,Z1834⟩,⟨(R Z2689 u20 20),(R Z7476 u16 16),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5655,Z1082,Z1082⟩,⟨Z2042,(R Z6913 u44 44),Z2042,Z2042⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7712,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z296,(R Z4892 u76 76),Z296,Z296⟩,⟨(R u91 Z1369 91),Z5772,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R u107 Z2238 107) u123 123),Z7107,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3506⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5041,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1726,Z6724,Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z7356 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4056⟩,⟨⟨(R u65 Z847 65),Z5526,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1870 u116 116),Z6822,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2771 u125 125),(R Z7510 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4473⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4816 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),Z5682,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2068,(R Z6972 u28 28),Z2068,Z2068⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7746 u28 28) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4967,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z5820,Z1461,Z1461⟩,⟨Z2308,Z7160,Z2308,Z2308⟩,Z3647⟩,⟨⟨Z615,Z5223,Z615,Z615⟩,⟨Z1757,(R Z6749 u16 16),Z1757,Z1757⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7415 u16 16),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4115⟩,⟨⟨(R u84 Z906 84),Z5570,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1922,(R Z6847 u28 28),Z1922,Z1922⟩,⟨Z2855,(R (R Z7562 u44 44) u116 116),Z2855,Z2855⟩,Z4507⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4838 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z5701,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7018 u44 44),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3372,(R Z7783 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),Z4991,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1556,Z5838,Z1556,Z1556⟩,⟨Z2409,(R (R Z7200 u16 16) u116 116),Z2409,Z2409⟩,Z3823⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5265,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1794,Z6772,Z1794,Z1794⟩,⟨Z2658,(R (R Z7448 u16 16) u28 28),Z2658,Z2658⟩,(R Z4372 u96 96)⟩,⟨⟨(R u84 Z1001 84),(R Z5595 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1973 u118 118),Z6871,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2877,Z7618,Z2877,Z2877⟩,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4700,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,(R Z5637 u96 96),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6894,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z7671 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4876 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5747,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2186 u122 122),(R Z7073 u16 16),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3441,(R Z7833 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z446 26),Z5017,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u65 Z1694 65),Z5867,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,(R (R Z7288 u44 44) u116 116),Z2485,Z2485⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z5310,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1848,Z6806,Z1848,Z1848⟩,⟨Z2735,(R Z7482 u16 16),Z2735,Z2735⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4741 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5660,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2048,(R Z6932 u16 16),Z2048,Z2048⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z7717,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4899 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1375 91),Z5776,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u107 Z2269 107),(R Z7131 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3522⟩,⟨⟨Z493,Z5045,Z493,Z493⟩,⟨Z1741,(R Z6729 u116 116),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z7369,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4074⟩,⟨⟨(R u65 Z854 65),Z5531,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z6826,Z1879,Z1879⟩,⟨Z2828,Z7521,Z2828,Z2828⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4822 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),Z5686,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2073,Z6986,Z2073,Z2073⟩,⟨Z3319,(R (R Z7752 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z334,Z4974,Z334,Z334⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5825,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7165 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3663⟩,⟨⟨Z625,(R Z5241 u96 96),Z625,Z625⟩,⟨Z1762,Z6758,Z1762,Z1762⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7419 u16 16) u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4204 u96 96)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5576,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1928,Z6856,Z1928,Z1928⟩,⟨Z2859,Z7572,Z2859,Z2859⟩,Z4532⟩⟩,⟨⟨⟨Z152,(R Z4843 u76 76),Z152,Z152⟩,⟨Z1184,Z5705,Z1184,Z1184⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7024,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3378,(R Z7787 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z370 71),Z4996,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1574 u27 27),Z5848,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2427 u43 43),Z7221,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3866⟩,⟨⟨(R u94 Z681 94),Z5272,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u107 Z1805 107),(R Z6780 u16 16),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7455 u16 16),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4400⟩,⟨⟨(R u84 Z1008 84),(R Z5606 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R Z6876 u116 116),Z1977,Z1977⟩,⟨Z2888,Z7622,Z2888,Z2888⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R Z5641 u96 96),Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z6898,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7675,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R Z4882 u76 76),Z268,Z268⟩,⟨(R u121 Z1279 121),Z5751,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2217 107),(R Z7077 u16 16),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3447,(R (R Z7844 u44 44) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u26 Z456 26),Z5031,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1703 65),Z5872,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7303 u16 16) u44 44),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5514 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,Z6813,Z1855,Z1855⟩,⟨Z2757,(R (R Z7488 u16 16) u116 116),Z2757,Z2757⟩,(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4746 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1107 94),Z5666,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2055,(R Z6940 u16 16),Z2055,Z2055⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7722,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z316 7),Z4926,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1384 91),Z5782,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u107 Z2274 107),(R Z7148 u44 44),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3547⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5049,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1749,Z6735,Z1749,Z1749⟩,⟨(R u121 Z2550 121),Z7385,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4090⟩,⟨⟨(R u26 Z869 26),Z5544,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1899,Z6832,Z1899,Z1899⟩,⟨Z2839,Z7540,Z2839,Z2839⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4826 u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z5693,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2077,(R Z6994 u28 28),Z2077,Z2077⟩,⟨Z3326,(R (R Z7757 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),(R Z4979 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,Z5829,Z1487,Z1487⟩,⟨Z2336,Z7182,Z2336,Z2336⟩,Z3694⟩,⟨⟨Z644,Z5248,Z644,Z644⟩,⟨Z1768,(R Z6762 u116 116),Z1768,Z1768⟩,⟨Z2620,(R Z7437 u16 16),Z2620,Z2620⟩,Z4215⟩,⟨⟨(R u84 Z947 84),Z5583,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6863,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2866,(R Z7591 u28 28),Z2866,Z2866⟩,Z4568⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4848 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1203 u20 20),Z5713,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z7030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z7801 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),Z5000,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1594,Z5854,Z1594,Z1594⟩,⟨(R u107 Z2432 107),Z7242,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3962⟩,⟨⟨(R u94 Z692 94),Z5287,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1819,(R Z6785 u16 16),Z1819,Z1819⟩,⟨Z2671,(R (R Z7464 u16 16) u44 44),Z2671,Z2671⟩,Z4413⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5611 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6881 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7633 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,(R Z5616 u96 96),Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z6887,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7645 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4860 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1220 84),Z5736,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z7053 u16 16),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3417,(R Z7823 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z422 65),Z5009,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5859,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2444 107),(R Z7261 u44 44),(R u107 Z2444 107),(R u107 Z2444 107)⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,(R (R Z6791 u16 16) u116 116),Z1828,Z1828⟩,⟨Z2680,(R (R Z7472 u16 16) u116 116),Z2680,Z2680⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z5650 u96 96),Z1076,Z1076⟩,⟨Z2036,Z6905,Z2036,Z2036⟩,⟨(R u57 Z3029 57),(R Z7691 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z293,(R Z4888 u76 76),Z293,Z293⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5767,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2228 107),Z7084,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3501⟩,⟨⟨Z484,Z5037,Z484,Z484⟩,⟨Z1718,Z6717,Z1718,Z1718⟩,⟨Z2507,Z7347,Z2507,Z2507⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5521,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1867 u116 116),Z6818,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7505,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4777 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1125 u118 118),Z5671,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2062,(R Z6955 u44 44),Z2062,Z2062⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7735 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5788,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2285,(R Z7156 u116 116),Z2285,Z2285⟩,Z3642⟩,⟨⟨Z603,Z5054,Z603,Z603⟩,⟨Z1754,Z6745,Z1754,Z1754⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7404 u16 16),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4110⟩,⟨⟨Z897,Z5565,Z897,Z897⟩,⟨Z1919,(R Z6841 u28 28),Z1919,Z1919⟩,⟨Z2852,(R Z7553 u44 44),Z2852,Z2852⟩,Z4504⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4835 u76 76) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5698,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z7010,Z2083,Z2083⟩,⟨Z3355,Z7770,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),(R Z4987 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z5835,(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R Z2347 u125 125),(R Z7196 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3799⟩,⟨⟨Z652,Z5257,Z652,Z652⟩,⟨(R Z1789 u43 43),Z6768,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2651,(R Z7443 u16 16),Z2651,Z2651⟩,Z4245⟩,⟨⟨(R u84 Z997 84),(R Z5590 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,Z6868,Z1957,Z1957⟩,⟨Z2874,Z7613,Z2874,Z2874⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,(R Z5630 u96 96),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R Z6891 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z7661,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4864 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1232 u96 96),Z5742,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2177,(R Z7068 u16 16),Z2177,Z2177⟩,⟨Z3427,(R Z7827 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z436,Z5014,Z436,Z436⟩,⟨(R u1 Z1672 1),Z5863,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7279 u44 44),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4008 u76 76)⟩,⟨⟨Z799,Z5305,Z799,Z799⟩,⟨Z1837,Z6800,Z1837,Z1837⟩,⟨(R Z2691 u20 20),(R (R Z7477 u16 16) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4737 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5657,Z1088,Z1088⟩,⟨Z2044,(R Z6917 u16 16),Z2044,Z2044⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7713,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z297,(R Z4893 u76 76),Z297,Z297⟩,⟨(R u91 Z1370 91),Z5773,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R u107 Z2239 107) u123 123),Z7112,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3517⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5042,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1729,Z6725,Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4066⟩,⟨⟨(R u65 Z849 65),Z5528,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6823,Z1871,Z1871⟩,⟨Z2825,Z7516,Z2825,Z2825⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4818 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),Z5683,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,Z6976,Z2070,Z2070⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7748 u28 28),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4969,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1464,Z5821,Z1464,Z1464⟩,⟨Z2310,(R Z7161 u116 116),Z2310,Z2310⟩,Z3649⟩,⟨⟨Z618,Z5233,Z618,Z618⟩,⟨Z1758,Z6752,Z1758,Z1758⟩,⟨Z2596,(R Z7416 u16 16),Z2596,Z2596⟩,Z4116⟩,⟨⟨Z909,Z5572,Z909,Z909⟩,⟨Z1923,Z6849,Z1923,Z1923⟩,⟨Z2856,(R Z7568 u28 28),Z2856,Z2856⟩,Z4508⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4839 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5702,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z7020 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7784,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),Z4992,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1557,Z5840,Z1557,Z1557⟩,⟨Z2411,Z7203,Z2411,Z2411⟩,Z3824⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5266,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u107 Z1796 107),Z6773,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R (R Z7449 u16 16) u28 28) u44 44),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4374⟩,⟨⟨(R u84 Z1002 84),(R Z5596 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6872 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2878,(R Z7619 u44 44),Z2878,Z2878⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4702,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1058,(R Z5638 u96 96),Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z6895,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z7672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R Z4879 u76 76),Z247,Z247⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5748,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7074 u16 16),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3443,(R Z7835 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z452 26),Z5018,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u65 Z1695 65),Z5868,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,(R Z7298 u16 16),Z2487,Z2487⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5312,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1849,Z6809,Z1849,Z1849⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z7484 u16 16) u44 44) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4743 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5661,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2052,(R Z6934 u16 16),Z2052,Z2052⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),Z7718,(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4901 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1378 91),Z5777,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u107 Z2270 107),Z7139,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3524⟩,⟨⟨(R Z514 u27 27),Z5046,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1743,Z6730,Z1743,Z1743⟩,⟨(R u121 Z2544 121),(R Z7379 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4076⟩,⟨⟨(R u65 Z856 65),Z5539,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z6827 u116 116),Z1893,Z1893⟩,⟨Z2830,(R Z7525 u28 28),Z2830,Z2830⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4823 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),Z5687,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R Z6988 u44 44),Z2074,Z2074⟩,⟨Z3321,(R Z7754 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),Z4976,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1475 94),Z5826,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7168 u44 44) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3665⟩,⟨⟨Z631,(R Z5245 u96 96),Z631,Z631⟩,⟨Z1763,Z6759,Z1763,Z1763⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7427 u16 16),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z4208⟩,⟨⟨(R Z940 u20 20),Z5579,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z6858,Z1931,Z1931⟩,⟨Z2860,Z7577,Z2860,Z2860⟩,Z4544⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4844 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1196,Z5706,Z1196,Z1196⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7025 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3380,(R (R Z7792 u44 44) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z386,Z4997,Z386,Z386⟩,⟨(R Z1579 u27 27),Z5849,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2428 107),Z7227,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3868⟩,⟨⟨(R u94 Z684 94),Z5273,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u107 Z1808 107),(R Z6781 u16 16),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2667,(R (R Z7457 u16 16) u44 44),Z2667,Z2667⟩,Z4403⟩,⟨⟨(R u84 Z1010 84),(R Z5607 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z6877,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2897,(R Z7625 u116 116),Z2897,Z2897⟩,Z4645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z5642 u96 96),Z1072,Z1072⟩,⟨Z2030,(R Z6899 u116 116),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z7676 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R Z4883 u76 76),Z269,Z269⟩,⟨(R u121 Z1280 121),Z5752,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2219 107),(R (R Z7078 u16 16) u44 44),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3489,(R Z7845 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u26 Z457 26),Z5033,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u65 Z1704 65),Z6713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7305 u16 16) u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4032 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5515 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,(R Z6814 u44 44),Z1857,Z1857⟩,⟨Z2758,Z7495,Z2758,Z2758⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4747 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1110 94),Z5667,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2056,(R (R Z6942 u16 16) u44 44),Z2056,Z2056⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7723 u44 44),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z317 7),Z4927,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5783,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2276 107),Z7152,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3550⟩,⟨⟨Z548,Z5050,Z548,Z548⟩,⟨Z1750,Z6741,Z1750,Z1750⟩,⟨(R u121 Z2551 121),(R Z7386 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4092⟩,⟨⟨(R u26 Z882 26),Z5549,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1902,Z6833,Z1902,Z1902⟩,⟨Z2847,Z7546,Z2847,Z2847⟩,Z4498⟩⟩,⟨⟨⟨Z87,(R (R Z4828 u76 76) u96 96),Z87,Z87⟩,⟨(R u71 Z1158 71),Z5694,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R Z6995 u28 28),Z2078,Z2078⟩,⟨Z3328,(R (R Z7761 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z341 7),(R Z4981 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1499 u125 125),Z5831,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7184 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3696⟩,⟨⟨(R Z646 u79 79),Z5250,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1771,(R Z6764 u16 16),Z1771,Z1771⟩,⟨Z2622,(R Z7438 u16 16),Z2622,Z2622⟩,Z4216⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z5584,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6864,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2868,Z7599,Z2868,Z2868⟩,Z4570⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4852 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1205 u20 20),Z5714,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2136,(R (R Z7032 u44 44) u116 116),Z2136,Z2136⟩,⟨Z3386,(R Z7810 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z5001,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1597 91),Z5855,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u107 Z2433 107),Z7247,(R u107 Z2433 107),(R u107 Z2433 107)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u94 Z695 94),Z5289,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1821,(R Z6786 u16 16),Z1821,Z1821⟩,⟨Z2672,(R (R Z7466 u16 16) u116 116),Z2672,Z2672⟩,Z4415⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5612 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6883 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7637,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4674,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1030,(R Z5626 u96 96),Z1030,Z1030⟩,⟨(R u7 Z1997 7),Z6888,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7646 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4861 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1221 84),Z5738,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2164,Z7062,Z2164,Z2164⟩,⟨Z3422,Z7824,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),Z5010,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,Z5860,Z1659,Z1659⟩,⟨(R Z2451 u79 79),Z7273,(R Z2451 u79 79),(R Z2451 u79 79)⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨(R u7 Z722 7),Z5301,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,Z6794,Z1830,Z1830⟩,⟨Z2683,(R Z7474 u16 16),Z2683,Z2683⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R Z5652 u96 96),Z1077,Z1077⟩,⟨Z2038,Z6906,Z2038,Z2038⟩,⟨Z3071,(R Z7696 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z294,(R Z4889 u76 76),Z294,Z294⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5768,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2233 107),Z7089,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3503⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5039,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1723,Z6719,Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R Z7349 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5522,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u116 116),(R Z6819 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7506,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4466 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4782 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z5680,Z1129,Z1129⟩,⟨Z2064,(R Z6957 u116 116),Z2064,Z2064⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7741 u28 28),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4936,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5817,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2294 u76 76),Z7158,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3644⟩,⟨⟨Z606,Z5055,Z606,Z606⟩,⟨Z1755,(R Z6746 u116 116),Z1755,Z1755⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7405 u16 16),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4112⟩,⟨⟨(R u84 Z902 84),Z5567,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1920,(R Z6842 u28 28),Z1920,Z1920⟩,⟨Z2853,(R Z7555 u116 116),Z2853,Z2853⟩,Z4505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4836 u76 76) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5699,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z7016,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,Z7776,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z364 71),(R Z4989 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,Z5836,Z1553,Z1553⟩,⟨Z2401,(R Z7197 u16 16),Z2401,Z2401⟩,Z3800⟩,⟨⟨Z657,Z5262,Z657,Z657⟩,⟨(R Z1790 u43 43),(R Z6769 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2652,(R (R Z7446 u16 16) u28 28),Z2652,Z2652⟩,Z4246⟩,⟨⟨(R u84 Z998 84),(R Z5591 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1963,Z6869,Z1963,Z1963⟩,⟨Z2875,(R Z7614 u44 44),Z2875,Z2875⟩,Z4581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z5631 u96 96),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z6892,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z7667,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,Z5744,Z1235,Z1235⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7069 u16 16),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3428,(R (R Z7828 u44 44) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z440,Z5015,Z440,Z440⟩,⟨(R u65 Z1689 65),Z5864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R Z7283 u44 44),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176)⟩,(R Z4010 u76 76)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5308,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1845,Z6803,Z1845,Z1845⟩,⟨(R Z2692 u20 20),(R Z7478 u16 16),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4738 u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5658,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2045,Z6926,Z2045,Z2045⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7714 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z298,(R Z4895 u76 76),Z298,Z298⟩,⟨(R u91 Z1372 91),Z5774,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u107 Z2240 107) u123 123),Z7122,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3519⟩,⟨⟨(R Z491 u90 90),Z5043,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1731,(R Z6727 u44 44),Z1731,Z1731⟩,⟨(R u121 Z2538 121),Z7364,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4068⟩,⟨⟨(R u65 Z851 65),Z5529,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,Z6824,Z1873,Z1873⟩,⟨Z2826,(R Z7518 u44 44),Z2826,Z2826⟩,Z4475⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4819 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),Z5684,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,(R Z6978 u44 44),Z2071,Z2071⟩,⟨Z3317,(R Z7749 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z332 71),Z4971,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5822,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2313,Z7162,Z2313,Z2313⟩,Z3651⟩,⟨⟨Z620,(R Z5235 u96 96),Z620,Z620⟩,⟨Z1760,Z6756,Z1760,Z1760⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7417 u16 16),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4118⟩,⟨⟨(R Z915 u90 90),Z5574,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,⟨Z2857,Z7570,Z2857,Z2857⟩,Z4510⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4841 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5703,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z7022,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,(R Z7785 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z368 71),Z4994,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1562,Z5841,Z1562,Z1562⟩,⟨Z2415,Z7204,Z2415,Z2415⟩,Z3825⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5267,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1797,(R Z6775 u44 44),Z1797,Z1797⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R (R Z7451 u16 16) u28 28) u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4381⟩,⟨⟨(R u84 Z1004 84),(R Z5597 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6873,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2884,Z7620,Z2884,Z2884⟩,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4704,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1060,(R Z5639 u96 96),Z1060,Z1060⟩,⟨(R u71 Z2021 71),Z6896,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7673,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z262,(R Z4880 u76 76),Z262,Z262⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5749,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7075 u16 16),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3445,(R (R Z7838 u44 44) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z453,Z5019,Z453,Z453⟩,⟨(R u65 Z1698 65),Z5869,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R Z7300 u16 16),Z2489,Z2489⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z5509 u96 96),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1851,Z6811,Z1851,Z1851⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7485 u16 16) u44 44),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4744 u76 76),Z35,Z35⟩,⟨Z1103,Z5664,Z1103,Z1103⟩,⟨Z2053,(R Z6937 u16 16),Z2053,Z2053⟩,⟨Z3211,(R Z7719 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z306 7),(R Z4903 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1379 91),Z5778,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u107 Z2271 107),(R Z7141 u44 44),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3545⟩,⟨⟨(R Z515 u43 43),Z5047,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1744,Z6732,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z7383,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4082⟩,⟨⟨Z859,Z5540,Z859,Z859⟩,⟨Z1897,Z6828,Z1897,Z1897⟩,⟨Z2834,(R Z7526 u28 28),Z2834,Z2834⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4824 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z5690,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2075,(R Z6990 u116 116),Z2075,Z2075⟩,⟨Z3322,(R (R Z7755 u28 28) u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),Z4977,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1476 94),Z5827,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7170 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3689⟩,⟨⟨Z632,(R Z5246 u96 96),Z632,Z632⟩,⟨Z1765,(R Z6760 u44 44),Z1765,Z1765⟩,⟨Z2613,(R Z7428 u16 16),Z2613,Z2613⟩,Z4210⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5580,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1937,(R Z6859 u44 44),Z1937,Z1937⟩,⟨Z2862,Z7582,Z2862,Z2862⟩,Z4548⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4846 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1197,Z5707,Z1197,Z1197⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7026,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,Z7798,Z3382,Z3382⟩⟩,⟨⟨Z387,Z4998,Z387,Z387⟩,⟨(R u91 Z1590 91),Z5850,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2429,Z7232,Z2429,Z2429⟩,(R Z3895 u76 76)⟩,⟨⟨Z689,Z5275,Z689,Z689⟩,⟨Z1814,(R (R Z6783 u16 16) u28 28),Z1814,Z1814⟩,⟨Z2668,(R Z7461 u16 16),Z2668,Z2668⟩,Z4404⟩,⟨⟨(R u84 Z1013 84),(R Z5609 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),(R Z6878 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7626,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,(R Z5645 u96 96),Z1073,Z1073⟩,⟨Z2031,Z6900,Z2031,Z2031⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7677,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z270,(R Z4884 u76 76),Z270,Z270⟩,⟨(R u26 Z1296 26),Z5763,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2220 107),(R Z7079 u16 16),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3491,(R Z7848 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z459 26),Z5034,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1706,Z6714,Z1706,Z1706⟩,⟨(R (R Z2504 u110 110) u128 128),Z7314,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4036 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5518 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,Z6815,Z1859,Z1859⟩,⟨Z2761,Z7501,Z2761,Z2761⟩,(R Z4458 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4748 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5668,Z1114,Z1114⟩,⟨Z2058,(R (R Z6944 u16 16) u116 116),Z2058,Z2058⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z7728 u44 44) u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z318 71),Z4931,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5784,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2279,Z7153,Z2279,Z2279⟩,Z3609⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),Z5051,(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1751,Z6742,Z1751,Z1751⟩,⟨Z2556,(R Z7388 u44 44),Z2556,Z2556⟩,Z4100⟩,⟨⟨(R u26 Z884 26),Z5550,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1905,(R Z6835 u44 44),Z1905,Z1905⟩,⟨Z2848,Z7547,Z2848,Z2848⟩,Z4501⟩⟩,⟨⟨⟨Z88,(R (R Z4831 u76 76) u96 96),Z88,Z88⟩,⟨(R u71 Z1161 71),Z5695,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2080,(R (R Z6999 u28 28) u116 116),Z2080,Z2080⟩,⟨Z3351,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),(R Z4983 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5832,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7189 u16 16),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3754⟩,⟨⟨(R Z647 u79 79),Z5251,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1777,Z6765,Z1777,Z1777⟩,⟨Z2623,(R Z7439 u16 16),Z2623,Z2623⟩,Z4232⟩,⟨⟨(R u84 Z950 84),Z5586,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6865 u44 44),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2869,(R Z7601 u44 44),Z2869,Z2869⟩,Z4577⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4854 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1207 u20 20),Z5715,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7038 u16 16),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3388,(R (R Z7813 u44 44) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),Z5006,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5856,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2435,(R Z7250 u28 28),Z2435,Z2435⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z700 u110 110),Z5290,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1822,(R Z6787 u16 16),Z1822,Z1822⟩,⟨Z2674,(R Z7468 u16 16),Z2674,Z2674⟩,Z4416⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5613 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6884,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,(R Z7639 u44 44),Z2914,Z2914⟩,Z4662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R Z5627 u96 96),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6889,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7654,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,Z5740,Z1224,Z1224⟩,⟨Z2166,(R Z7064 u44 44),Z2166,Z2166⟩,⟨Z3424,(R Z7825 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),Z5011,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),Z5861,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z7274 u44 44),Z2454,Z2454⟩,(R Z4002 u76 76)⟩,⟨⟨(R u7 Z723 7),Z5302,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z6795,Z1831,Z1831⟩,⟨(R Z2688 u20 20),(R (R Z7475 u16 16) u44 44),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4424 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z5653,Z1079,Z1079⟩,⟨Z2041,Z6911,Z2041,Z2041⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7699,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z295,(R Z4891 u76 76),Z295,Z295⟩,⟨(R u91 Z1368 91),Z5771,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R u107 Z2236 107) u123 123),Z7101,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3505⟩,⟨⟨(R Z488 u76 76),Z5040,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1724,Z6720,Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z7352,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4044 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5524,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1869 u116 116),Z6820,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7508 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4814 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z5681,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,Z6965,Z2067,Z2067⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7742 u28 28),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4966 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,Z5818,Z1447,Z1447⟩,⟨Z2295,(R Z7159 u44 44),Z2295,Z2295⟩,Z3645⟩,⟨⟨Z609,Z5056,Z609,Z609⟩,⟨Z1756,Z6748,Z1756,Z1756⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7407 u16 16) u44 44),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4114⟩,⟨⟨(R u84 Z903 84),Z5569,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1921,(R Z6845 u28 28),Z1921,Z1921⟩,⟨Z2854,Z7556,Z2854,Z2854⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4837 u76 76) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5700,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),Z7017,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,Z7782,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z365 71),(R Z4990 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1555,Z5837,Z1555,Z1555⟩,⟨Z2404,(R (R Z7198 u16 16) u44 44),Z2404,Z2404⟩,Z3818⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5263,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1791 u43 43),Z6771,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2655,(R (R Z7447 u16 16) u28 28),Z2655,Z2655⟩,Z4248⟩,⟨⟨(R u84 Z999 84),(R Z5592 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6870 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2876,(R Z7616 u116 116),Z2876,Z2876⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4698,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1047,(R Z5636 u96 96),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z6893,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z7668,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4867 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5746,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7072 u16 16) u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3430,(R Z7830 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u26 Z443 26),Z5016,(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1692 65),Z5866,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z7285 u116 116),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,(R Z4012 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5309,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1846,Z6805,Z1846,Z1846⟩,⟨Z2719,(R (R Z7481 u16 16) u116 116),Z2719,Z2719⟩,(R Z4438 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4739 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5659,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2047,(R Z6928 u44 44),Z2047,Z2047⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R Z7716 u116 116),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4896 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u91 Z1373 91),Z5775,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7124 u44 44),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3521⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5044,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1740,Z6728,Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z7366 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4072 u96 96)⟩,⟨⟨(R u65 Z853 65),Z5530,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,(R Z6825 u44 44),Z1876,Z1876⟩,⟨Z2827,(R Z7520 u116 116),Z2827,Z2827⟩,Z4476⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4821 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),Z5685,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,(R Z6980 u116 116),Z2072,Z2072⟩,⟨Z3318,(R (R Z7750 u28 28) u44 44),Z3318,Z3318⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4972,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5823,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7163 u44 44),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3661⟩,⟨⟨Z621,(R Z5237 u96 96),Z621,Z621⟩,⟨Z1761,Z6757,Z1761,Z1761⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7418 u16 16),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4120⟩,⟨⟨Z917,Z5575,Z917,Z917⟩,⟨Z1925,Z6855,Z1925,Z1925⟩,⟨Z2858,Z7571,Z2858,Z2858⟩,Z4524⟩⟩,⟨⟨⟨Z141,(R Z4842 u76 76),Z141,Z141⟩,⟨Z1182,Z5704,Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z7023 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,Z7786,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z369 71),Z4995,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1563,Z5846,Z1563,Z1563⟩,⟨(R Z2426 u43 43),Z7209,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3854⟩,⟨⟨Z679,Z5271,Z679,Z679⟩,⟨(R u107 Z1799 107),(R Z6779 u16 16),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7454 u16 16),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4383⟩,⟨⟨(R u84 Z1007 84),(R Z5602 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6874 u44 44),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2885,(R Z7621 u116 116),Z2885,Z2885⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4705,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,(R Z5640 u96 96),Z1067,Z1067⟩,⟨(R u71 Z2022 71),(R Z6897 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7674 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R Z4881 u76 76),Z267,Z267⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5750,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u107 Z2216 107),(R Z7076 u16 16),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3446,(R Z7839 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u26 Z454 26),Z5020,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u65 Z1701 65),Z5871,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,(R Z7301 u16 16),Z2498,Z2498⟩,(R Z4028 u76 76)⟩,⟨⟨Z811,(R Z5511 u96 96),Z811,Z811⟩,⟨Z1853,Z6812,Z1853,Z1853⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7486 u16 16) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4745 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1104 94),Z5665,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2054,(R Z6939 u16 16),Z2054,Z2054⟩,⟨Z3231,Z7720,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z315 7),(R Z4924 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1381 91),Z5780,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u107 Z2273 107),Z7146,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3546⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5048,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1746,(R Z6733 u16 16),Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z7384 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4084⟩,⟨⟨Z864,Z5541,Z864,Z864⟩,⟨Z1898,Z6830,Z1898,Z1898⟩,⟨Z2836,Z7533,Z2836,Z2836⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4825 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5691,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z6991,Z2076,Z2076⟩,⟨Z3325,(R Z7756 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),Z4978,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1481 94),Z5828,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2332,(R Z7173 u16 16),Z2332,Z2332⟩,Z3691⟩,⟨⟨Z635,Z5247,Z635,Z635⟩,⟨Z1766,Z6761,Z1766,Z1766⟩,⟨Z2619,(R (R Z7430 u16 16) u44 44),Z2619,Z2619⟩,Z4212⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z5582,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6861 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2865,Z7587,Z2865,Z2865⟩,Z4567⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4847 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1202,Z5712,Z1202,Z1202⟩,⟨(R u121 Z2126 121),(R Z7027 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R Z7799 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),Z4999,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1592 91),Z5852,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2430,(R Z7236 u116 116),Z2430,Z2430⟩,Z3935⟩,⟨⟨(R u94 Z690 94),Z5276,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1818,(R Z6784 u16 16),Z1818,Z1818⟩,⟨Z2669,(R Z7462 u16 16),Z2669,Z2669⟩,Z4412⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5610 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1986 7),(R (R Z6879 u44 44) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7628 u44 44) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,(R Z5646 u96 96),Z1074,Z1074⟩,⟨Z2032,(R Z6902 u16 16),Z2032,Z2032⟩,⟨(R u57 Z3019 57),(R Z7680 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z286,(R Z4886 u76 76),Z286,Z286⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5765,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2222 107),(R (R Z7080 u16 16) u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3498,(R (R Z7851 u44 44) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z462,Z5035,Z462,Z462⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨(R Z2505 u128 128),Z7326,(R Z2505 u128 128),(R Z2505 u128 128)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z5519 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1862,(R Z6816 u116 116),Z1862,Z1862⟩,⟨Z2764,(R Z7502 u28 28),Z2764,Z2764⟩,(R Z4460 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4749 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1116 94),Z5669,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2059,(R Z6949 u28 28),Z2059,Z2059⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7729 u44 44),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z319 71),Z4932,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5785,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2280,(R Z7154 u44 44),Z2280,Z2280⟩,Z3611⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),Z5052,(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1752,Z6743,Z1752,Z1752⟩,⟨Z2560,(R (R Z7393 u44 44) u116 116),Z2560,Z2560⟩,Z4103⟩,⟨⟨(R Z887 u20 20),Z5561,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,Z6836,Z1911,Z1911⟩,⟨Z2849,(R Z7550 u116 116),Z2849,Z2849⟩,Z4502⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4832 u76 76) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),Z5696,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2081,Z7003,Z2081,Z2081⟩,⟨Z3352,(R (R Z7766 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),(R Z4984 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5833,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7192 u16 16) u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3756⟩,⟨⟨(R Z649 u79 79),Z5252,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1787 u43 43),Z6766,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,(R (R Z7440 u16 16) u44 44),Z2632,Z2632⟩,Z4242⟩,⟨⟨(R u91 (R u84 Z952 84) 91),(R Z5587 u96 96),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1951,Z6866,Z1951,Z1951⟩,⟨Z2872,Z7606,Z2872,Z2872⟩,Z4578⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4856 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1209 84),Z5716,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7047,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7819 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),Z5007,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5857,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2439 107),(R Z7251 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,(R Z3982 u76 76)⟩,⟨⟨(R u7 Z716 7),Z5291,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R Z6788 u16 16),Z1824,Z1824⟩,⟨Z2677,(R Z7469 u16 16),Z2677,Z2677⟩,Z4417⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5614 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6885,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7641 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,Z4666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27790 ok27790)
