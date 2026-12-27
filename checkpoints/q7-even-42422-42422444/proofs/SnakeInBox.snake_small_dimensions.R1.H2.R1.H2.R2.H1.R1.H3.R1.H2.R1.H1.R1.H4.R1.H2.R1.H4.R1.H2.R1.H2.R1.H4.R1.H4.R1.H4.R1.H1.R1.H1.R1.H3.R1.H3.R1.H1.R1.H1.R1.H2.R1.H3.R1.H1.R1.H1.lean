import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 100067638165556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 9150666053121420951658) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 909820588183601184) (lf 16175177957) (lf 16175177957))) (node (node (lf 110511187435657) (lf 1053936877918584843) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062946280693858444) (lf 8486466144289054965814) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 134701181108260) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7453367404769078444074) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1008926176720978010) (lf 1466531) (lf 1466531)) (node (lf 6107586635) (lf 6493929528659879837704) (lf 6107586635) (lf 6107586635)) (lf 3211529)) (node (node (lf 14698111123) (lf 10201579544) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 136354475212896) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772475619) (lf 675621310113693716) (lf 15772475619) (lf 15772475619)) (lf 3424565))) (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 11879637129) (lf 1035937877538422836) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792520) (lf 1103503963624030216) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826438291535) (lf 108858631045152) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 94567664820356) (lf 981884783385329718) (lf 94567664820356) (lf 94567664820356)) (node (lf 11745452199) (lf 1080963974583681078) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 1103486374122078256) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986667575) (lf 909834889216999492) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 1053962166686400523) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437260579116744491030) (lf 1117024662405972080) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701915) (lf 891813890416492552) (lf 69825498701915) (lf 69825498701915)) (lf 3326223)) (node (node (lf 35736342749209) (lf 1116976278928293912) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926222913568) (lf 16644030584) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074083391570215076) (lf 855766396733489174) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 8412697181293080428596) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5436448843) (lf 134702523645972) (lf 5436448843) (lf 5436448843)) (node (lf 1974385) (lf 101166076330020) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 1638535) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 119859653066816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721043) (lf 134702925938750) (lf 52232775721043) (lf 52232775721043)) (node (lf 136905708437688) (lf 12348883032) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 963870386017198214) (lf 128651317035019) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076626847213796245654) (lf 1117012562409111628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373654) (lf 7305586270103599759372) (lf 123160269373654) (lf 123160269373654)) (lf 3277083)) (node (node (lf 11476967587) (lf 109962706124844) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1080981566769725526) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 909828289865531414) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342667))) (node (node (node (lf 319495) (lf 1053925884748972056) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1035937877672640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 134701314785312) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837104) (lf 1071957877524906022) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879456909) (lf 123151745384455) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 1638476) (lf 16174817457) (lf 16174817457)) (node (lf 999917328870719638) (lf 134704133898320) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248821441) (lf 999907975907491910) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 963880281621315608) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614280857) (lf 126458199326806) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752589668560) (lf 7453250294686092181516) (lf 140752589668560) (lf 140752589668560)) (lf 3195179)) (node (node (lf 15369281699) (lf 136350985551916) (lf 15369281699) (lf 15369281699)) (node (lf 125357748953282) (lf 8855464099248444571744) (lf 125357748953282) (lf 125357748953282)) (node (lf 1630363545429098538) (lf 855768595756744730) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3293533)))) (node (node (node (node (lf 548869) (lf 3441003) (lf 548869) (lf 548869)) (node (lf 12282290339) (lf 8486322028001467220020) (lf 12282290339) (lf 12282290339)) (node (lf 7896134315035445444742) (lf 1103463281693196296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 104465953177632) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 109963243479092) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 8634058111277509328950) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220432) (lf 134702523793446) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040053) (lf 936849889374634032) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 16107233392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856932) (lf 1053965471529648224) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 675614717875765256) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 10335977612) (lf 963853891597418520) (lf 10335977612) (lf 10335977612)) (node (lf 69823216672799) (lf 131956697071716) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772442787) (lf 738671709728833556) (lf 15772442787) (lf 15772442787)) (lf 3408183))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 981883680853688372) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 1103478675124649996) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 6980042784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647185) (lf 1080963973643681803) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 981894682815184960) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 134701986283568) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 909835988728627270) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 1026943867054456843) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 14630469708) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451415) (lf 101164197412872) (lf 69825364451415) (lf 69825364451415)) (lf 3227925)) (node (node (lf 10625756950164884619280) (lf 8412526040109193527340) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115624272048) (lf 9150566962934502342742) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616103) (lf 6125057705276382412822) (lf 61029942616103) (lf 61029942616103)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 8486529193584326639668) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167996941) (lf 134700107366420) (lf 5167996941) (lf 5167996941)) (node (lf 62129454063665) (lf 828755801064947750) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140957193) (lf 123158724870151) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 128655746220096) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1103512763743715396) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 891817186803892286) (lf 2007277) (lf 2007277))) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 1035953265466703948) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 6272586616372495335436) (lf 1843297) (lf 1843297)) (lf 3244321)) (node (node (lf 15235113123) (lf 1080973873275338796) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8634085152666482901082) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 7305766419586253045782) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244369))) (node (node (node (lf 1368199) (lf 810742494416699403) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1026920777310109750) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 134703328296992) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011597390000) (lf 7453376409769309945894) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14027202705) (lf 8456339467) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 14362935382) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 134705073422430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 1071967769371279434) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 1117002668952191000) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 14362329174) (lf 16711622809) (lf 16711622809)) (node (lf 17181712592) (lf 882806691430170636) (lf 17181712592) (lf 17181712592)) (lf 3391789)) (node (node (lf 11611185285) (lf 8412697176895033917484) (lf 11611185285) (lf 11611185285)) (node (lf 125357547602052) (lf 1080987064327864416) (lf 125357547602052) (lf 125357547602052)) (node (lf 130307900137643) (lf 8781415875692177211418) (lf 130307900137643) (lf 130307900137643)) (lf 3277151)))) (node (node (node (node (lf 155659) (lf 3309935) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 105565196386356) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 1103473177297993736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929839) (lf 12348751904) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 1026919677798285323) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595529) (lf 134701315325990) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147495) (lf 8781541988576371720240) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 1106046) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 1117018065336205412) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489179290) (lf 6272631650169745866760) (lf 122060489179290) (lf 122060489179290)) (lf 3260685)) (node (node (lf 4228128799) (lf 1008889887871205400) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 131956831289446) (lf 12953575599) (lf 12953575599)) (node (lf 1603338648727339044) (lf 101165002588180) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3162431))) (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96768164659336) (lf 119858847760436) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314800843) (lf 134699570364428) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 7453232293481722200100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385031) (lf 109964048203783) (lf 385031) (lf 385031)) (node (lf 62125695688749) (lf 1080973874617516096) (lf 62125695688749) (lf 62125695688749)) (node (lf 12470404365078690807826) (lf 134703329247300) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2039929) (lf 1071965575314260038) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 1080989262411497479) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505339063) (lf 15704342604) (lf 135802505339063) (lf 135802505339063)) (node (lf 105784551419033653416149022) (lf 1071931485487562760) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227927)) (node (node (lf 10625756967207516176400) (lf 8412535047308448284716) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 140750441873584) (lf 9150593984532266614870) (lf 140750441873584) (lf 140750441873584)) (node (lf 108203214782563847118798918) (lf 828753600967917590) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 864774695634010119) (lf 10000375941) (lf 10000375941)) (node (lf 11745452195) (lf 8855473082258443518004) (lf 11745452195) (lf 11745452195)) (node (lf 5167947789) (lf 1103475377260806166) (lf 5167947789) (lf 5167947789)) (node (lf 1657386792259289136) (lf 855785095410728998) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214731785) (lf 128656283328618) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 963875881829974080) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 134703462809670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 999906875724726340) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 48929945346057) (lf 774702707247513624) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184567) (lf 125352782102604) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 891789696731185164) (lf 53332690018385) (lf 53332690018385)) (lf 3227941)) (node (node (lf 29140078338053) (lf 1035922479140929580) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 8634103167064992415834) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 855766399552307222) (lf 66528037642343) (lf 66528037642343)) (lf 3227987))) (node (node (node (lf 9739988966106397196292) (lf 94563100622859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 123157516910646) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1103478676735262756) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 999890383050309670) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 15436677222) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 7453115184498247565320) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 130849266532440) (lf 3318163) (lf 3318163))) (node (node (lf 101165338640520) (lf 117657945423896) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819194011) (lf 128657491050586) (lf 12819194011) (lf 12819194011)) (node (lf 7181492323) (lf 101164465848332) (lf 7181492323) (lf 7181492323)) (lf 3178801)) (node (node (lf 15369281669) (lf 8486511174787770613804) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106338197510) (lf 1053967665586847844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071986469458690250) (lf 765702099425329184) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342691)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 109963242995764) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 1103489669972656136) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324327) (lf 909831583300042784) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797121270329483274) (lf 109963377696822) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702699) (lf 1026920779055136822) (lf 11879702699) (lf 11879702699)) (node (lf 132505178546321) (lf 1103503965905731626) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800663) (lf 891817192172601406) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 1080981567373705302) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 126457259999334) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794701) (lf 6494019600652427411464) (lf 794701) (lf 794701)) (lf 3211535)) (node (node (lf 6375596059) (lf 8855473066865280729112) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 136355146301546) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 693636808134836246) (lf 130307497435301) (lf 130307497435301)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 128654940913716) (lf 1400875) (lf 1400875)) (node (lf 128657491869899) (lf 1103472078591655956) (lf 128657491869899) (lf 128657491869899)) (node (lf 8855513644349823500462) (lf 7231916400593078714404) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187975) (lf 12885426187) (lf 1187975) (lf 1187975)) (node (lf 62125695672337) (lf 963875879145537600) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 16443179096) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 114361558040656) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118209782145171) (lf 125352782102539) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 1026938369496236108) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195727) (lf 6124994649384040972300) (lf 123710025195727) (lf 123710025195727)) (lf 3490073)) (node (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 5570601027) (lf 8855473100950141190230) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526567) (lf 6494019608349008805910) (lf 131407143526567) (lf 131407143526567)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 10200743947) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 134700241453078) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 936849888703545382) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 1105996) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1008911878103760960) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 134703731245130) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018081) (lf 909835983359918150) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233353) (lf 8412580072309605793816) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526453) (lf 136347898544204) (lf 12953526453) (lf 12953526453)) (node (lf 6510288929) (lf 1071933684510359564) (lf 6510288929) (lf 6510288929)) (lf 3260711)) (node (node (lf 10773348923200854310916) (lf 125355869110316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940561512599404548) (lf 1035947769519194202) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361844068098150) (lf 8781541974282720559126) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3490135))) (node (node (node (lf 9731907717) (lf 981879282806915079) (lf 9731907717) (lf 9731907717)) (node (lf 792728653582860428) (lf 131953610063926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 1103492970386636836) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 1071947978162110502) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 15033171979) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1638526) (lf 12148170899) (lf 12148170899)) (node (lf 1549304248956297240) (lf 828743704423596040) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3514795)) (node (node (lf 10404368998033136959498) (lf 126454038577176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752076954) (lf 125359358771296) (lf 12752076954) (lf 12752076954)) (node (lf 15504023779) (lf 891789697939456012) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 8412526040113556504708) (lf 1026915281496997932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 9150639029324633423974) (lf 118210990497987) (lf 118210990497987)) (node (lf 1071985919098699946) (lf 936839987327189024) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457381))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 7896026217641687826484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486173379) (lf 1117021358905032810) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177901) (lf 936845484885409824) (lf 16175177901) (lf 16175177901))) (node (node (lf 13490069641) (lf 1080958476085460999) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 963870384271835190) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1103512761596231716) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 909820589123387434) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 15435874315) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 1080983770759037018) (lf 1466515) (lf 1466515)) (node (lf 6107521051) (lf 828744803935240200) (lf 6107521051) (lf 6107521051)) (lf 3227913)) (node (node (lf 10403094669) (lf 8043744270026546003992) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956079) (lf 15033417824) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007363) (lf 828744804740546580) (lf 15504007363) (lf 15504007363)) (lf 3473717))) (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 12416508041) (lf 1080973873812209716) (lf 12416508041) (lf 12416508041)) (node (lf 114362699776136) (lf 134699302060040) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438291503) (lf 111056580591648) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 139275) (lf 1026920779659116598) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 1116992771602710582) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906933904) (lf 1103489672657010736) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130791) (lf 936856486981271620) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1080983764853276679) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 131954818138224) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 909828288926007304) (lf 69825498701911) (lf 69825498701911)) (lf 3490065)) (node (node (lf 35736342700049) (lf 900818893063749676) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389105) (lf 8412697199984778100822) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820014244) (lf 909809593067241494) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 8486484157588052852788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388921869) (lf 1103489670777962516) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 101166076461092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695919) (lf 1638411) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 123158187999296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106587159) (lf 1103496271069052996) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754200461496) (lf 130854232637528) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 963870385950048390) (lf 131950456062064) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 119855223881804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373646) (lf 675616916899020812) (lf 123160269373646) (lf 123160269373646)) (lf 3326235)) (node (node (lf 12013838499) (lf 13423181868) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1117010363788755030) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 936849887629803542) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391821))) (node (node (node (lf 581639) (lf 1080947482513244184) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 1080973873946427446) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 134701583253536) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 7305766428382346068006) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 123151745384459) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 128656283091020) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553951382) (lf 134705073340504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1157561459784024256) (lf 8781650087062056714310) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 101715094462613) (lf 981894680130830360) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 128657222615126) (lf 12953526425) (lf 12953526425)) (node (lf 15101313232) (lf 765688909446594572) (lf 15101313232) (lf 15101313232)) (lf 3244331)) (node (node (lf 125905692565667) (lf 11543756844) (lf 125905692565667) (lf 125905692565667)) (node (lf 109964384813188) (lf 1026943868799320160) (lf 109964384813188) (lf 109964384813188)) (node (lf 1630363545428901930) (lf 936833390257373210) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3162463)))) (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 9150404814656219037748) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1103464381204840456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 108863999754272) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 12080701492) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8855419040162426601526) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078771728) (lf 1103486373450989606) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007269) (lf 101166881636400) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 16107044875) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 123158725116000) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 101164196823048) (lf 122610245001371) (lf 122610245001371)) (lf 3178765)) (node (node (lf 1212556) (lf 8265123213309972791320) (lf 1212556) (lf 1212556)) (node (lf 11732417495893667069982) (lf 136354743648356) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 828753600833699860) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 1116991671688069172) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090799) (lf 130849266532384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253963) (lf 1116992772206690358) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 1008916280579457088) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 1103503966308384816) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 936857586492899398) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 1053965465221333003) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 15033172044) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451407) (lf 1071957875511640072) (lf 69825364451407) (lf 69825364451407)) (lf 3277077)) (node (node (lf 10625756967207516225560) (lf 100067101294636) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1153027620231119024) (lf 8412724221582542372950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273252903) (lf 6272631657866327261206) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 8855464075059188760628) (lf 11611234467) (lf 11611234467)) (node (lf 5436448837) (lf 1103512760522489876) (lf 5436448837) (lf 5436448837)) (node (lf 1657386792662138960) (lf 765703203097755686) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214731789) (lf 123158725189728) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 131954281152576) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470487) (lf 1103492972668338246) (lf 52232641470487) (lf 52232641470487)) (node (lf 17181868268) (lf 8781541996272953114686) (lf 17181868268) (lf 17181868268))) (node (node (lf 48929945346069) (lf 8412490000317058220056) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614297269) (lf 1053967664244621388) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338137) (lf 7453178237092054122508) (lf 6510338137) (lf 6510338137)) (lf 3277089)) (node (node (lf 8338730055520019054755) (lf 1117002670294368300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8855446081551400173658) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 7453340372176197894166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260753))) (node (node (node (lf 1630343) (lf 819749693805658123) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1116992771199696950) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 134703462531104) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 8191246172719034187814) (lf 974947) (lf 974947))) (node (node (lf 936845489248239752) (lf 14362001415) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 14631370842) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 134706147213416) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 1071967769371410506) (lf 3227907) (lf 3227907))) (node (node (lf 84122707067016) (lf 109961364357144) (lf 84122707067016) (lf 84122707067016)) (node (lf 9150449853405433594008) (lf 123159932829786) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1859683) (lf 909828289194442764) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 15369347237) (lf 8486484153190006341676) (lf 15369347237) (lf 15369347237)) (node (lf 125357748953220) (lf 1117015861346893920) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407411962027) (lf 101165405372442) (lf 131407411962027) (lf 131407411962027)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3342703) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 8043645206227906461748) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 1103478674856214536) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574823) (lf 12348882976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9887652990688889487364) (lf 1080962875676033076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 8634103147273783115830) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 1103512761730449446) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147479) (lf 96764003287088) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243006692703223812) (lf 1032203) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101716973625493) (lf 1053968770064531558) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410617757850) (lf 6493992579054663139336) (lf 120410617757850) (lf 120410617757850)) (lf 3293453)) (node (node (lf 6375612447) (lf 8486529178191163850776) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 136354877866086) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603336999258325028) (lf 882786897804951572) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277119))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 101166211170440) (lf 123157382692916) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314768067) (lf 134699570495500) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 7231889378995314442276) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385055) (lf 109964048785472) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 1117002671636545600) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 134703463465030) (lf 14698602707) (lf 14698602707)) (node (lf 66528440295513) (lf 936859785516154954) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100615582834835) (lf 1080989263955099748) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 16107044940) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658228184424664121374) (lf 1071931485487693832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277079)) (node (node (lf 1335331) (lf 8855256905078282829868) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8486529212276024311894) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 7010510428015306260502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 109961364430872) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 9150620987438333214772) (lf 15772016811) (lf 15772016811)) (node (lf 12248998395249496195084) (lf 1103478675795738646) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107217) (lf 882806693175001126) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288473609) (lf 131954818211952) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 8412697187890150195264) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215052822) (lf 1103512763877933126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1720444884563509310) (lf 107759119564868) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143619751945) (lf 98966247473176) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 1080990361923141708) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018337) (lf 909804095509102604) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8855464095949909688410) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 8781505945485701529622) (lf 66528037642341) (lf 66528037642341)) (lf 3277139))) (node (node (node (lf 1188959098322862084) (lf 11543085063) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 125356540198966) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 134702523777060) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 91266445148198) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 14630469643) (lf 5570207763) (lf 5570207763)) (node (lf 12282405043) (lf 15705112682) (lf 12282405043) (lf 12282405043)) (node (lf 1549291054346977304) (lf 630578720528236552) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3326211) (lf 1071978764487688286) (lf 3326211) (lf 3326211))) (node (node (lf 101165338624136) (lf 119856968712216) (lf 101165338624136) (lf 101165338624136)) (node (lf 12013887643) (lf 131956025983066) (lf 12013887643) (lf 12013887643)) (node (lf 7181459523) (lf 1071957875780075532) (lf 7181459523) (lf 7181459523)) (lf 3211569)) (node (node (lf 125906229502117) (lf 1008900882987483180) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 9150666049822886068324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071986469458690218) (lf 792723697592205344) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 13423247412) (lf 12416508069) (lf 12416508069)) (node (lf 114362699792580) (lf 1103490769484300296) (lf 114362699792580) (lf 114362699792580)) (node (lf 61030076833839) (lf 936853181466918944) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887797121270128132100) (lf 12214919222) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702695) (lf 8855473083357955145782) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 134701583761450) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 936853188446388286) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876933) (lf 1117010364392734806) (lf 10268876933) (lf 10268876933)) (node (lf 1098979476296204436) (lf 1080992566852059242) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 191321466421324) (lf 7453250292487068925960) (lf 191321466421324) (lf 191321466421324)) (lf 3244303)) (node (node (lf 4228112407) (lf 9150620972045170425880) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 15704506474) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260036) (lf 828747003898052630) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 131953475846196) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128657491845314) (lf 1103473178103300116) (lf 128657491845314) (lf 128657491845314)) (node (lf 1080995317913600174) (lf 7453277329477995986980) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433745) (lf 1008911876090232839) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 981890277923455040) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 134705074077790) (lf 14698569875) (lf 14698569875)) (node (lf 206716307046488) (lf 114361558171728) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 819738705199775878) (lf 126452897923174) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 1117010363385823308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025162959) (lf 6272568601973985820684) (lf 123710025162959) (lf 123710025162959)) (lf 3162395)) (node (node (lf 3422871587) (lf 8043645201829859950636) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 1035945570495938646) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 792716003695263766) (lf 135805726941383) (lf 135805726941383)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 963853892201398296) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 8412580088802280210486) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 134700241584150) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 101166210547750) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 622603) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 8634103152771341254720) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 1103512764146368586) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018049) (lf 8781560015069509140550) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330573015638421454868) (lf 8855301930079440338968) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115288703129) (lf 119861129461846) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510223393) (lf 7453223273088327909388) (lf 6510223393) (lf 6510223393)) (lf 3309863)) (node (node (lf 10773348927598900822020) (lf 126455380754476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1459221259480481796) (lf 8855491117547673960538) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 82470352125974) (lf 1925227) (lf 1925227)) (lf 3178841))) (node (node (node (lf 10268778629) (lf 1008900880973791243) (lf 10268778629) (lf 10268778629)) (node (lf 1062946280693907620) (lf 136351656640566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 1103496268921569316) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 101166478983210) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 15301640199) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 981902379933450326) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 666607517547266056) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 1269907) (lf 128653061865496) (lf 1269907) (lf 1269907)) (node (lf 11946770586) (lf 126458870415456) (lf 11946770586) (lf 11946770586)) (node (lf 15772459235) (lf 909804096448970764) (lf 15772459235) (lf 15772459235)) (lf 3326257)) (node (node (lf 1368103) (lf 9150620983040286703660) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 9150666050922397696102) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177963) (lf 91265370996768) (lf 16175177963) (lf 16175177963)) (lf 3539301))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 8043600170231632674868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044291) (lf 1117024657439916144) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 96762929217568) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490135177) (lf 1080958476085461003) (lf 13490135177) (lf 13490135177)) (node (lf 3288719403) (lf 8412697182392592056374) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 1103475378334548006) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 909820590197129258) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 15704342539) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1117012567778066522) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 7010438362724686807048) (lf 52232909905995) (lf 52232909905995)) (lf 3260681)) (node (node (lf 1261716) (lf 8265105198911463276568) (lf 1261716) (lf 1261716)) (node (lf 69823350956063) (lf 126459138850916) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 675621313871790100) (lf 15504007331) (lf 15504007331)) (lf 3522869))) (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 12416589989) (lf 109963243405364) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 1103512759717183496) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 1071967769371164704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 139271) (lf 1026920777309929483) (lf 139271) (lf 139271)) (node (lf 16040452267) (lf 109964048302144) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1103490772168654896) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 107764488273988) (lf 16712130775) (lf 16712130775))) (node (node (lf 30238247673875) (lf 1080983764853276683) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 136352864649336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001951) (lf 936849886690279432) (lf 53332690001951) (lf 53332690001951)) (lf 3178773)) (node (node (lf 53330676293657) (lf 98967589650476) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 8486484176279750525014) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 936831191234117654) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664867) (lf 8855419039062914973748) (lf 96218878664867) (lf 96218878664867)) (node (lf 5167996997) (lf 1103490770289606676) (lf 5167996997) (lf 5167996997)) (node (lf 62129856913457) (lf 1071957877390688292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113261375783046) (lf 117661167050838) (lf 113261375783046) (lf 113261375783046)) (node (lf 11216124835161333678096) (lf 125357211287616) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775721031) (lf 134703328460868) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105589) (lf 130854232637544) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 131949851967499) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 1053965465221333068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269340878) (lf 8781325796003048243212) (lf 123160269340878) (lf 123160269340878)) (lf 3178785)) (node (node (lf 15235063971) (lf 1008916279237279788) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 8412724223781565628506) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 101165136805910) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178833))) (node (node (node (lf 1122439) (lf 1116976279532273688) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 1117002670965456950) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 134701985955872) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464107209818288) (lf 855775195645329446) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456905) (lf 125351037075467) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 136352864600140) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108003719927611542) (lf 16442523736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 999910174259609674) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 1008916277895102488) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 131955757547606) (lf 16711688377) (lf 16711688377)) (node (lf 17181712606) (lf 7453277316283856453644) (lf 17181712606) (lf 17181712606)) (lf 3260715)) (node (node (lf 125906229436579) (lf 8412679162496524402732) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 8855473106447699329120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 828753601236353050) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3211615)))) (node (node (node (node (lf 286727) (lf 3244399) (lf 286727) (lf 286727)) (node (lf 12282355879) (lf 819754096684089396) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 134699301470216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574827) (lf 111063023042592) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 352267) (lf 12080021515) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8412724203990356328502) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078755344) (lf 1103490771497566246) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007221) (lf 101166881767472) (lf 2007221) (lf 2007221))) (node (node (lf 29138736029715) (lf 16644104312) (lf 29138736029715) (lf 29138736029715)) (node (lf 1387137825643986964) (lf 1035953272043389028) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244874) (lf 74772696530952) (lf 122060489244874) (lf 122060489244874)) (lf 3195149)) (node (node (lf 2214846491) (lf 981868290106933272) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719070564040734) (lf 15301853284) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 57731139018789) (lf 747678908983590932) (lf 57731139018789) (lf 57731139018789)) (lf 3473719))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 828759099600830600) (lf 98964502839348) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291179273090748661770) (lf 1103490769752735756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 828753601907441700) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385035) (lf 100064618856502) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 1035937878343729216) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 134701986414640) (lf 6107586627) (lf 6107586627)) (node (lf 16577650871) (lf 108863999901766) (lf 16577650871) (lf 16577650871))) (node (node (lf 84022336846697872777953286) (lf 123153758814219) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 15301640268) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418639) (lf 891787498916200456) (lf 69825364418639) (lf 69825364418639)) (lf 3162391)) (node (node (lf 10625756967207516225552) (lf 8043600165833586163756) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140750441922744) (lf 8486511197877514797142) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029808365607) (lf 6493992586751244533782) (lf 61029808365607) (lf 61029808365607)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 774702707851493400) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 9150611980239078457396) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 134700240994326) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662138928) (lf 828759099599880230) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288473613) (lf 125357748445284) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 136352327729216) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 134703462678598) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 909831584239665214) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 8486276976612030644248) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526455) (lf 1080989262411497548) (lf 12953526455) (lf 12953526455)) (node (lf 6510338129) (lf 765688905285763084) (lf 6510338129) (lf 6510338129)) (lf 3326241)) (node (node (lf 1351717) (lf 109962706534444) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 9150593986731289870426) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 7674701301061115166742) (lf 62129454243941) (lf 62129454243941)) (lf 3293521))) (node (node (node (lf 1122313) (lf 109962706608172) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 117659958689846) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 16442392608) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 909818391173873702) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 15034024032) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348761) (lf 630578716770140168) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 114356189331536) (lf 3260675) (lf 3260675))) (node (node (lf 101165338640532) (lf 10201169944) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819259563) (lf 125358956118106) (lf 12819259563) (lf 12819259563)) (node (lf 6913040483) (lf 936849886958714892) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 12148056197) (lf 8634058105779951190060) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1035953267077333092) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 891797394520850458) (lf 131407411765419) (lf 131407411765419)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 8412580087702768582708) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 134702523547656) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897071) (lf 130854232637472) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9887797105876965343236) (lf 1080962874132037643) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468967) (lf 8855464076158700388406) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353737) (lf 1103486373719425066) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147447) (lf 1071953475720118320) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 981902372551442443) (lf 10268876947) (lf 10268876947)) (node (lf 1098979476296319140) (lf 1080990367828803686) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 794715) (lf 828753600028393480) (lf 794715) (lf 794715)) (lf 3326221)) (node (node (lf 2080595991) (lf 8855464059666025971736) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 15436071014) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727093284) (lf 891794097059708948) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309887))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 101166882275464) (lf 125356405981236) (lf 101166882275464) (lf 101166882275464)) (node (lf 119860593516738) (lf 1103464382010146836) (lf 119860593516738) (lf 119860593516738)) (node (lf 1080995317913796814) (lf 7453250307880231714852) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647199) (lf 12885426183) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 109964048711744) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134467) (lf 134703731900490) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484952) (lf 111063023157322) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118207768879251) (lf 1080989262411497483) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 16643981388) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658228184424395685918) (lf 675616912067182604) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293463)) (node (node (lf 2617548835) (lf 9150404810258172526636) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8855464093750886432854) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 7305658333195195957270) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 10200743943) (lf 13221601413) (lf 13221601413)) (node (lf 15771984035) (lf 1035926878798266420) (lf 15771984035) (lf 15771984035)) (node (lf 1695823) (lf 134702523662358) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 891813892429758502) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435957257) (lf 136352864723064) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 8634058116775067467840) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 134703731114058) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884026638398) (lf 1071964470836396100) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 48930482233365) (lf 100065759117336) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622839) (lf 1117019159478976588) (lf 16711622839) (lf 16711622839)) (node (lf 53332689952801) (lf 936825693675978764) (lf 53332689952801) (lf 53332689952801)) (lf 3211559)) (node (node (lf 55528894275589) (lf 119858310889516) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505150531) (lf 1026940570264436826) (lf 55530505150531) (lf 55530505150531)) (node (lf 1621357445551800420) (lf 891795195497594902) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342675))) (node (node (node (lf 1188963496369373188) (lf 11543830572) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304007577741) (lf 126456051843126) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1103489671851704356) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 999890383721447462) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 16107765872) (lf 1482931) (lf 1482931)) (node (lf 1549304248486510616) (lf 5534689829625983565832) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3449251)) (node (node (lf 1270031589404983306) (lf 123155503644696) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12752142506) (lf 136354072559706) (lf 12752142506) (lf 12752142506)) (node (lf 7181459491) (lf 7453340366678639755276) (lf 7181459491) (lf 7181459491)) (lf 3244337)) (node (node (lf 125905692565637) (lf 8634103141776224976940) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511622) (lf 1080989263351119972) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1071986469458493610) (lf 765703198936973344) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 11208532105) (lf 981894682009878580) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 1103492968507588616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324303) (lf 104460584468512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11611021453) (lf 12214255627) (lf 11611021453) (lf 11611021453)) (node (lf 12819243183) (lf 1035927978309894198) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 1103512761998884906) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798679) (lf 104465953390654) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147957909) (lf 117656804900950) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 1117021363871088746) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 792708307113869320) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 6375596055) (lf 8855491081263790243864) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 136355548954736) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260004) (lf 7010456384819777716246) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 136351522422836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212802) (lf 1103475377126588436) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080995317645164718) (lf 891813892295540772) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695889) (lf 13422395399) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 105561572606016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981902380672499858) (lf 16443179112) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754200477940) (lf 1071971072872398928) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 963853893275631750) (lf 1080992560946429959) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925158) (lf 1035947767908483148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245099727) (lf 6493929530858903093260) (lf 122610245099727) (lf 122610245099727)) (lf 3195163)) (node (node (lf 6644097059) (lf 8412580083304722071596) (lf 6644097059) (lf 6644097059)) (node (lf 5570650179) (lf 8855491115348650704982) (lf 5570650179) (lf 5570650179)) (node (lf 135805726941351) (lf 8781442895090918227990) (lf 135805726941351) (lf 135805726941351)) (lf 3162443))) (node (node (node (lf 73735) (lf 1026904286984699928) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 109963377213494) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 134700510019610) (lf 7449747535) (lf 7449747535)) (node (lf 141303419117745) (lf 999900283486847014) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 82209907429036952849055752) (lf 117653516156939) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 132503030833297) (lf 8855464081656258527296) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 134704133767248) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248952545) (lf 999907975236354118) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573011789929414664) (lf 109961363947544) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416622745) (lf 123159664394326) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 828753600296828940) (lf 53332287299617) (lf 53332287299617)) (lf 3326247)) (node (node (lf 11611185315) (lf 128654404042796) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 1080983765792981082) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 1071939182068957206) (lf 61030076604459) (lf 61030076604459)) (lf 3227993))) (node (node (node (lf 13490004101) (lf 1026915279751708679) (lf 13490004101) (lf 13490004101)) (node (lf 1062946280693907596) (lf 12214845494) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 134701180977188) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 101166479114282) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1008923977697722454) (lf 12282388643) (lf 12282388643)) (node (lf 6376087635) (lf 675614713043927048) (lf 6376087635) (lf 6376087635)) (lf 3383707)) (node (node (lf 14698111123) (lf 131951596797976) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 128657893703776) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 909804097522712588) (lf 15369789635) (lf 15369789635)) (lf 3375413)) (node (node (lf 56628540137507) (lf 9150666019036560490540) (lf 56628540137507) (lf 56628540137507)) (node (lf 118211393167559) (lf 1080990362862747750) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726117) (lf 91266444738592) (lf 15906726117) (lf 15906726117)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 8412535051706494795828) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023109831) (lf 1103458883646619656) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080994218402152620) (lf 1071953475719790624) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379382255801213173892) (lf 94566456066059) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719399) (lf 8486484158687564480566) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1103478676869480486) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 855785096081817648) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161240211) (lf 16107044871) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 119860190232666) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909840411) (lf 675614716802023432) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 1261708) (lf 8855401009271242670104) (lf 1261708) (lf 1261708)) (node (lf 69823216672815) (lf 128658162139236) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772442819) (lf 81369766297620) (lf 15772442819) (lf 15772442819)) (lf 3359031))) (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 12080218164) (lf 11879620745) (lf 11879620745)) (node (lf 58829040083011) (lf 1103472078054785036) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192090855) (lf 1071971067906097184) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 253969) (lf 1080963975187660854) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 13423345728) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1103492971191943216) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 1071964475802632260) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238650343447) (lf 119855223881739) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 14362001484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701903) (lf 101164197281800) (lf 69825498701903) (lf 69825498701903)) (lf 3195157)) (node (node (lf 10625612834976808763408) (lf 8043591158634331406380) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197744817) (lf 8855419057754612645974) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 82469277925398) (lf 61029942616135) (lf 61029942616135)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 981883683269722164) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 134700107235348) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 90166933520420) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 119860189937675) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 126456722931776) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 134703328591940) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105581) (lf 882809986475393086) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768341) (lf 136348502573176) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 1117015860944044108) (lf 12416639157) (lf 12416639157)) (node (lf 122610177982670) (lf 693631310576697356) (lf 122610177982670) (lf 122610177982670)) (lf 3211553)) (node (node (lf 11476983971) (lf 1035937877001551916) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8486511200076538052698) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 101165136936982) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211601))) (node (node (node (lf 1237127) (lf 83571944439832) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 12214435894) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 16443179040) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731607728) (lf 8781505954281794551846) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14026940553) (lf 131948912148491) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 13422805068) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553853078) (lf 134706147213400) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3187075) (lf 111057654448202) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 1080973871933161496) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 136353804124246) (lf 136902151184537) (lf 136902151184537)) (node (lf 140752589668560) (lf 855785093665898508) (lf 140752589668560) (lf 140752589668560)) (lf 3309867)) (node (node (lf 12148121765) (lf 8855401020266358947884) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 1035951068054077536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407546245323) (lf 7453250302382673575962) (lf 131407546245323) (lf 131407546245323)) (lf 3244383)))) (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 900825490670485556) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093574) (lf 1103472077786349576) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856929871) (lf 114361557975072) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 614411) (lf 963869285364187188) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 8486511180285328752694) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 134701315194918) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 1071957878195994672) (lf 8523817079) (lf 8523817079))) (node (node (lf 29138736029701) (lf 16643981323) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347742228) (lf 1080989268317175908) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244826) (lf 6125057697579801018376) (lf 122060489244826) (lf 122060489244826)) (lf 3244301)) (node (node (lf 2214846487) (lf 8855446045267516456984) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 128658296356966) (lf 12953575607) (lf 12953575607)) (node (lf 1603338648727339076) (lf 7453250299084138692628) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522871))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 101166882275492) (lf 117659824472116) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291233317385788735498) (lf 1103492968776024076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 7231871364596804927524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647179) (lf 100064014286859) (lf 647179) (lf 647179)) (node (lf 35737416622125) (lf 1053952276853243968) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586579) (lf 1103512762401538096) (lf 6107586579) (lf 6107586579)) (node (lf 1117028512710705334) (lf 108864000032838) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517438318590189256710) (lf 1053967664244621323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 15435874380) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418591) (lf 74773770731528) (lf 69825364418591) (lf 69825364418591)) (lf 3211543)) (node (node (lf 87046201075363972919787536) (lf 8264961094718503436332) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140750441922736) (lf 8855446079352376918102) (lf 140750441922736) (lf 140750441922736)) (node (lf 61029808136231) (lf 6272640665065582018582) (lf 61029808136231) (lf 61029808136231)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 819738704125280280) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 1026919679543509044) (lf 15772000427) (lf 15772000427)) (node (lf 5436448781) (lf 1103473178237517846) (lf 5436448781) (lf 5436448781)) (node (lf 1657386792661942320) (lf 8781442903887011250214) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957261) (lf 126457260073062) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 12885934144) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 1103503967784779846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 1071961172301643838) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48930482233367) (lf 8855211858086892765208) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719513) (lf 1117018059967332428) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338081) (lf 855760899175350284) (lf 6510338081) (lf 6510338081)) (lf 3195173)) (node (node (lf 55528894275619) (lf 11543347244) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 8486529214475047567450) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 855766398478565398) (lf 66527500755045) (lf 66527500755045)) (lf 3342673))) (node (node (node (lf 9739988966106397196292) (lf 109962705862667) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 119858981978166) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 16442523680) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 8781559997477323096102) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 14362001419) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 15302459492) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882073) (lf 6493884492663606050824) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293443) (lf 122052770775128) (lf 3293443) (lf 3293443))) (node (node (lf 828746454143238280) (lf 83571340050456) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819259547) (lf 126458467762266) (lf 12819259547) (lf 12819259547)) (node (lf 7181475939) (lf 101164465717260) (lf 7181475939) (lf 7181475939)) (lf 3522861)) (node (node (lf 15369412773) (lf 8855419034664868462636) (lf 15369412773) (lf 15369412773)) (node (lf 12027664488512300269574) (lf 8855491123045232099428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 129207851638955) (lf 747687700647411744) (lf 129207851638955) (lf 129207851638955)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 8486367063997741006900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 1103486371437723656) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574767) (lf 891817184522125344) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000834017446539126980612) (lf 98964502642699) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 9150611981338590085174) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 134701583630378) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800679) (lf 1071953475720249392) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190675) (lf 1026938369496236043) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 1117019164847833190) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 745549) (lf 747672310840082440) (lf 745549) (lf 745549)) (lf 3162383)) (node (node (lf 4228112411) (lf 9150611964845915668504) (lf 4228112411) (lf 4228112411)) (node (lf 105565935550638) (lf 131957099724906) (lf 105565935550638) (lf 105565935550638)) (node (lf 125909316706469) (lf 1071938082557460500) (lf 125909316706469) (lf 125909316706469)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 101166882259080) (lf 126455917625396) (lf 101166882259080) (lf 101166882259080)) (node (lf 128656686538946) (lf 134700106776596) (lf 128656686538946) (lf 128656686538946)) (node (lf 1080995317913796782) (lf 765702102512386084) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81605370723245044590002182) (lf 12886007872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 12885524544) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 134704134553680) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 111063023288394) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118209782161559) (lf 125353386295396) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 1032268) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 6051207673089068548108) (lf 123710025195735) (lf 123710025195735)) (lf 3326231)) (node (node (lf 2885984291) (lf 900825490133614636) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1026938371241181270) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 747680007421476886) (lf 131407143526599) (lf 131407143526599)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438178) (lf 9150666023434607001652) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465227) (lf 1103489670912180246) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363505) (lf 909828290939273254) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 13422878846) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 8412724209487914467392) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 1103503968053215306) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018097) (lf 1071964470836527172) (lf 17249018097) (lf 17249018097))) (node (node (lf 48929945329673) (lf 105563317338136) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297241) (lf 1117024657037197388) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288977) (lf 76972793528332) (lf 6510288977) (lf 6510288977)) (lf 3227943)) (node (node (lf 10773132750418740527108) (lf 123156845821996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1459208065340948484) (lf 8855473103149164445786) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1621361843598311524) (lf 891795196571336726) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3359063))) (node (node (node (lf 1188963496839159814) (lf 11543085067) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 130303739076749) (lf 128655075131446) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1103490771363348516) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 8781650069469870669862) (lf 2007251) (lf 2007251))) (node (node (lf 5570224147) (lf 15033491552) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 16644636792) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987498008) (lf 666607513789169672) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3482023)) (node (node (lf 1270064574753816586) (lf 125354526933016) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12752142490) (lf 14630764634) (lf 12752142490) (lf 12752142490)) (node (lf 106993846205060452603936802) (lf 7453376395475658784780) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3260721)) (node (node (lf 125906229436549) (lf 9150611975841031946284) (lf 125906229436549) (lf 125906229436549)) (node (lf 113812943986883) (lf 1117018060370149476) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062978719843958954) (lf 101166210138144) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 1008916279774150708) (lf 12416589991) (lf 12416589991)) (node (lf 110514207752328) (lf 134699301928968) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438324271) (lf 108857557303328) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11610988677) (lf 963870384875814966) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 9150666024534118629430) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360086160) (lf 134702523875376) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986798647) (lf 1071961177267748926) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 1026940568519524363) (lf 12147925125) (lf 12147925125)) (node (lf 34638307581975) (lf 128656283254890) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 855785093397463048) (lf 53332690034775) (lf 53332690034775)) (lf 3293455)) (node (node (lf 6375858207) (lf 9150666008041444212760) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 16107159664) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099004218327990436) (lf 101165136347158) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783114616842) (lf 12080627764) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 44535388921925) (lf 1103478675661520916) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 936849888569327652) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433735) (lf 1638407) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678124) (lf 117660629778496) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 134706147819630) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 122058139484248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7896026202252887867526) (lf 1080992560946429963) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 1053962166686400588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708973774) (lf 7010438364923710062604) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244315)) (node (node (lf 11208532131) (lf 8855301941074556616748) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 9150639020528540401750) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 855785094336987158) (lf 131407143297191) (lf 131407143297191)) (lf 3195211))) (node (node (node (lf 188423) (lf 1026904284635267083) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 13423263798) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 134701180551200) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837136) (lf 101166210678822) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9731940489) (lf 119852807847943) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 8855491103254022799424) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553951430) (lf 1103503968455868496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248952513) (lf 108858631192646) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573015638421454856) (lf 13423018008) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711622837) (lf 125358687682646) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 7453232280287582666764) (lf 141302345490641) (lf 141302345490641)) (lf 3162411)) (node (node (lf 12148056227) (lf 131952938975276) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 1117012562812010586) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 1071939182069088278) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3277145))) (node (node (node (lf 10268844169) (lf 1026915279751708683) (lf 10268844169) (lf 10268844169)) (node (lf 1062944631225090188) (lf 8043744286519220420662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 1103503965503078436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 1071957877793341482) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 117661166977110) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 6124994647185017716744) (lf 6376087627) (lf 6376087627)) (lf 3178761)) (node (node (lf 1794203) (lf 136349643374616) (lf 1794203) (lf 1794203)) (node (lf 35738356211743) (lf 131956428636256) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 76972793987084) (lf 15369789603) (lf 15369789603)) (lf 3391797)) (node (node (lf 56628540203047) (lf 900819993112264756) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 1117019159881777254) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726061) (lf 792726996127137824) (lf 15906726061) (lf 15906726061)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p31408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbe377801a8ddb1bb400d46eb8dd6006a374c6e900351b96372801a80df034402e806e9eef01847bb4f9381ea017c7c946c38d121b0a792c6891e493c9e3448f268b3b1a2c2ce43198d1a0c6210bc069042d102e035840a8283019c0a0414380ce050a043c065010d04fe033813e827b019c09e459b8d16166a2d1c68b0b45167e345859e8b431a2c2d043178d1a0c5a18dc68d06350c5634683148d831a2436046bf8d121afa206c06b0819103e035840e881301ac2044fd982c63f6280fc6a31ec13cce3468f329e5f0f1c7974ef780d23bda7e9c2ab1f7d01be7e9806e80ef157403b501d8b0e00c280dc0f90277019c09d476d84ce1e0c40e876c8d7b1a9435e4f9d8512035c1cd82bc8ec33e743b0441180d6104280cc5430a8a405e25985128f2b1fac3ca47c18f2e1f0239dc8390e75405604480cd04c200fc0495013805e0fa2808c1330211403e20084e49e2f013c78b471d854a18fa101c061040502de38e80b6a01b012406f80a0a01703a423680c4a01303a4803c46f01891d4e3a98096a00b00b41f45003859a0312800c2cf01891cae407872a9fff191c2444ffd8736069a7fdc4950cd13fe6071818a9fef1ec437f4ff586a60cf23ffc5b110421ffa7bbc28d1eed3fce0ac81a89f6f1ecc3dfc83b0f7d3e3614c80c485bb0b74062472d9f1a1cb20d7c0690536031203bc0771f6e06ba7f8c47508713fbe2378546825b0c7c0964fed8e061d8a7f5c0e305011c8639080b6871b1b341c64f1f8aaa3c7a7f4c7030f911c5e38b80b69fcf0b841d74f799ef2080a410c83d104219c27efc05d1fbd3f9638187749fc703447f0c05d00ed3f7e01c806e9f0f0534068828702591d6e02e803b00e10b161cd82c48e6b1554245412d80ba04b43f5875b040200540038f86825b0174383873502591e4e40787929f1302dc7c481ae9fbb1cc439f4f8f803602dc7c786e88ecf1fac3b34fdb853e18fa3d5c8290f553f6607c8fb88f771e5c3dd47538ea602da38cc719016d3c7e05b848b1e3e1c5a7ebc29f0cbd3f567e383a09fa73edc0d34fd180ba032404980711f9f1c0c387423b811a08ea7e6c7310e913f2e3e787970e293f263b387eb0e253f1e417879c90931a3c35b482f906220ba38fc71f016d1f663ec87ef10913f160a3830a9ecf3d9c1844fc38d32148c3694fc18b9e3c4a41fc841107e3db2393c72710761c027dfc47101893ef615682349f7711f42a14fb980ce0cbc09d475f90721d7a3abc8290ead3ede3a4870390521c0a7dac14d034d3ece7b386b69ed33da435b470d90761c323b8c77105813ec678287f29f47023403081b91f4608f43aa8faf90761d827d6c0531f57038c0504f9980c23e8a3a9c71710721c2a378c46b08711b9e3a9875b0dce1bc437f87b91f311c6e38d80b69f333e640394fa9816e0fc438d87b590521ed27d3c75b0fd61ee27d2c4750a8d3e8e0dc8202825b01bc002812c9f43024c15e8f9f8e1a3e7641d87729f3711ac062473190521cc23bcc6f10ef13e6600483f09f2f20e43964f9580de206e05b881b0dfd1d06407874087cb104c1f24f839f061d4a7c9c19502593e4641c87528e7b20ec39e47b190721ec27c7c83b0e313e363738f8b8e8a06a27c4c81b0e891cce399880f0eb13e1e096806f1f0b1cb47c1c8390dfd3e063a38f7f90761c9a7bec6f10eb53dee4218807907a201a7bcc75b016e1bc438f4f77837208027bac2bd0ee302dc3b8881b90721c5a37bc6f710353dce34786d11ee33c1c35a4f0b83de2d3a3c7c68f1e151bee37d878e8dfb1bf441f4f6f826e0d027b6c68f0da53dae35c8f6986163d9e416877f907a1dfa7b1c68d1ec51bd641786f50f3a0e7237ec6fd10561ae27b2c2ad07393d8e179831686a31a9c34486db06a21afa7b0c6890dae1af27afc68f0d71070e0e180309ebb1a6c3694361823a0d827adc1a5073d3d663cc878790821e1a1b0c68905ea0d8418b47818f020e7c37a879c9eaf20fc420877c9eab0bac1854f53810a1082411c12906491ce641186708df31be439c4f51893615a27a7c6890d793d3637a878b06491f5e42087d69e970ddc1bc830104ad0b96418878085a30b9416880c49e93072415282569e8f04a42684f458576068c1d04f438542095a7a0c6cf0c9620fc42088149e7f1a6c1c083229e7b007c01683e29e770ddc1bd81c116a70a8c12b44e7878e139a5a7c68d06b20c525a4cb49169b2d342e685d316a92d365ab85cf16a52d265a78b4d0ba22d22361c6d90d853ce6160875310721dc23c8c8390f213cde035840b0d52102279ac80f0e653cce17a83149e63030401841c3838607143434f2f80d611cc2044f2d8cbe19a414f8f2b88fa0312794c67b0d02138a793c6db0d853c9635186c08fc720e43f14f238d121b0a790c4870f623c7e41c87c49e3b0a7c31e44e788e610d2270c4e70cfa13822afc55f0d953c6e34681ef0b453c561e08f149e3311b40358413077e102a78bc06501ce10640434f1588d610d20f2c1f703ca00c2789c6b70b223c4641687f5907a1fd2787c6850cfa0d4c1088340820f03fc08381849e1b123c24b80c49e171adc784c6d11e0f20ac782c841107d3c0e34984ef0d710d5e33e86770db20d5c35f4f0196fe13ac5b24eff8d2a1ae277ec6b91df719b41844ef9856e194277bc1c70542085a77ac2b704c5) (ReplayFast.packedGroup 6 0x164e2b78592a2df2dc48b6c517166145ae86885e0a2d319348b3c6f71065459686f8efe9bb310d42fc4db59bae37642d48db48653116485e83f486430c8433683289b5306dc6d45163806a45862218094a2bf141c2154175832a05d28aec70d0129456e0228112a2b30a8c06251578e52044a8aac0ef02251c9e01b872700e1454e14e83968e4f1c9c0895151860600c2842d08500e105de0788176a29f02ec1cb514d80b600c28a5c6a522931b647a751478b0645163558686a28702f405d863a8ec30a1415e87610475450614281b704b608f289fc4670b4e0fc27cfcf9f058144f60808142a27711e420751398d4e0d2c35f51378bc244d61be823906e944ce1b78f7684eb09d407080a0a2630e3c17d8374a25f14ac30e86cea25744ac1d8512d88fa3c72895d0770ad144a62b68590a0d341a4326512785a60ec2892c3651e4d448e08e8316a243079c18a511f8db61b2a88ec4b30a1d446e30686d0a2330a8c1cb51178bf61b2a88ac58f0fba2022889c6d70d950fae300866887c30f8401183eaa2230f041f1510f9e9e19ec2ce510d8f0a0c22885c089011a4372884c1f30631441e1ad831aa20b05fc0c451038dbe0b84330510183de0c6a87fc6e10ac143f636e86caa1f702140b950f98dba12542b450f785d60e0419250f58d0216742cd805b07860f8a879c24f06f5178e30685e2a1e315ec2f850ef86fa0dda876c17f0a1d43ae0428422a1d31b7c17083b0a1cf1ea43e350e5905a1ae2871c6df0d9543862bf857d00610b76047808d0bc50b2e16582dca1bf3f1c1cf50dd856e099286dc1ef0629436612785f2a1af093c1ba50d58382095a869c08f011a431a868c82f1011433e16983aaa19b20bc35c50cb88de432624d80c4a18f15bc2f250c5811e118c38b50c38e1a1eca860c3bb217f0fc485ecff700e542ee01d90b981a601ca85bc5810be142d606684470082025a812c0bd01764094859c5810c7542c632185a70c4942be0499065035142b60b1813aa1570e6c0c8806ea15312cc29b850ca14f05cc09d5057877e136c82b4841851a06e4420505d8bfa4172852c0550141428e83e8232a14300e4039501d8b12407284fc02d01fa03fc20885bb8b6e16ec343509d853a0b9a84dc3cb07921a1a84cc055212f0f141f1509588da102a849c27501413e9e7d38204a12311e4208508f88b61c5a846c0510141422e01a844d211301c4843cfcf0129421638487cf0915420e33886fb064942067ac839ca0f315ec2cd4f77a0f20e5a32ecf7d1eed196e32e865b0d9541fe148871a82eb03d40ba507b851e1cec3af907b002a090a83ec0e100a609cc050507b832e05d283cc2fb06f541de14e9008a0eb18f431d85810bed41ce2ae8486a0e30ed41f7506f8c520312836c7f10eb941ae07c8142a0d31bdc3e94fd380ce3f4a833c5a5081541963868746a0c711f48125061850e16a432286249e570aac795505f88f2136c207505d8af617da7d3cfa707e9416e394870ea0b316042e3505788f2102282ac5190351414e22680949aef35dc2d58d7ca0a311b4204504f86121dfc3cd839ca09b15740d4504b825e3cd4376504984ee1b2a823c3bf07c541167f090438e0a41063a581a89f9b154c26381a91f9a04ba81fc55d1f171c5c7c5503d8b1a076281dc02b03f140e608c81df00613f760978fdd02f140de08990358e561bb2819c3bf082140c61da8f8e903b034c12e881ca05f13ec0bc502d9f063dda815c70300e540a6346868906d5409e3e8877ca04b0aac31e5023876a0fc2810c46d0821402e2ff827a9fdb11ec0624fd1807a024a7d1c7c5090d0f9e1df83e69f43038c24f4f878bfe09f27bccfed00e5210611e87670e26024a41ec7a3073d0f161e283c30d0d20ee0cc871690730aac1cb48318f0e1df2409c0cd007e09844094343868604f2414c313104f015c09043438d5a0cf219dc33b0cfe0d0a412c207103f3e9c1f8481d806a024a03bc05d00ed204e0448fa08ea702243a9481180c23de2407c04b02411b9e03186e690170354243473588b61cd2162c289058920160448fd0900701ac80547f7831e3e1a3f7c28d1f4501ce02e807280eb017403a407180ba01c20bac08b02e908060308200812f022404b409b8112026a120c08d048108f6046823c82f3022c0bc43f380c60fca1f8c06307e1024e0448092885b023c21643ef80c60fba1fac06307e908160308204840f0184103412f80be04ba098c05f026110ae047842a812b022404a409981120262121c08d048510be047842e847f023411f4177811605da35ec6890d791ce641887388f1720c43c547dd90621fda3e1c83d0f851da641e8768896320a425846eb90521baa3dec8290fb91d4641487508e5320a4394471790721c5a372c8390dc91e9641c87bc8f471e943d147858f4a1e123b7c7a50edd03763f780dc9003207440547fd903a20023fcc81d0ff11f4642087d08f2f21043fe45778f2e15da391c7970e451fc63cb88128fdb1e5c40247eb8f2e1fb23e7c7970f9d1ebe3cb87ae8fd31fac40847e18fd6200a379c80f0de51f7e40787e88fab203c3ef474b901e1d2a374c83b0dd11ea641d87a88e9f20ec3a74671904e19c23e9c8250ce11f4640f86708aef1fc42bb451b8fc2146a258c7d109611c8e3ea84b08de71f4c25840dd8e46037200dc6f30035)) (q (ReplayFast.packedGroup 6 0x1aea95ac5d30c994ace40388170c954ac634b86130d9d4abe5cb8613171d4ab6172830ea557283c1c089fea553183430c8b14a54f183430c8b90a54b13ac57445c98b9220b2951c03106064a8625b8686975b14a45d651138d12444a92ad25502e14a7e2e98f12a53b0b64140511f8d12447a94dc60b17294a6641f86b89ee318342e98f70a52f07042d0524fa49e2c6a94ac60d1ee5487e90f8efea527200442386d0a5233c1c77f528f905e2122946c61322f94a2e1568280a51307ac2d0528783d6168a868d0d10bc54a161528660a50702140b5528189d625c293fc2a50c7528368e28eff141934c62e68d30a057035481550df89e2437a857c0cb215d40e60f690389f9b064c7e6407781aa01da8e9c5cf23a548b634b922ca3e703548f9518380c2460a7f9c0d11fe50ca606a8328a163119c858509f88f6427a922c5ff248948ce01f9232a47b018491e51798b9e45e2829c0cf20a53fee36e8ffaa117033c845473581b21cd2162c0d7058910ae22b842aa47700f491d527d8b9a44a293dc3811eb944061ac9100a127038c849519385ea0dd2878c5fd21e1463e36c9192869304741a44f4986ce463a2f5c5eb1e9149d69359275014149e602981f8a4ef08ac33152758042008c12b80c3086d001e2d78006a4e705fc288527182fe49be287926d8d0a0dea935c0bb017a095c0178436a4d311f4933c2a5018949960e98266a4c7498c43f85fd1101498e30285ff125d49862e886b6a4bf0bec19e525d86d23c8a92dc57b0bfa167292cc0d3000d495e17a8376a4ab050483581728dcf11dc15285ed0c71001e00386e6a4a71a74349869917fd49469278b190c162c7a927c6130c1a2c4a587c5cd0ba62c5a586cb11161e2c32402c0351009493603280df1e55492e2ae848aa4931ccc09852478b0a00c27b8c68f1ee21b3a7a1c3bf20a110ae1db843f0855071e0e38f428a8711d428585429f7304047dc52238dba488a856c0f9065642b231bc1bf042d18d631a80c30c6d4916127827aa1cf0f5c873848689db13b42778b80a3a71a442b691d30d6d486e90d86b6a3d316bc8f446fd8dfa1b3a921c7550405490631385c4a31308ec3b39188a30302fc05c836305cd204e13081b5050e204c92083990e1e1d443ab918104020c1418e836aa4830984049523f856e0e82096c19b025948f604681b90dd148ee0658094a473044c39fc7290e7d48de01e80cb20b548d603580690d52171a919c261012d48c641986baa45f06d4100522d8c2616c2915c613070245f2914c6930d71410e068814d031e410c038519f83a60c3c8cf85949f330a347cc5227916e0adc4845225907e2122911c6030d9534667d98f549a2709741308d1099df33bc689825f1a3147b60bf91eca443410c7ef521f905a1dfc7aa521d8a16477a0dec1bd03761f4290dc7d1105548662bc859ca42f1a0433d84e4825b0a4c09645c98efe0c3a2e2c5c90cf617127cac0351f2936160a68d84a42b1a3c3675213836a47c2908c3bb0855483e3bf8308a41b15b42c7505b812a416c08952038bf610da85fc3552405001e00c8007217d482e300859aa4130f643d48700a40f1bfc3d883eea187430c04a52058c0a1b2a859c06b00ca1082827c2eb209d34c688691289a5b01ac0328d310b5e34b27f2cfe5058139de060806b00ce151473b85429de70df41a24dfb80d2019c0328d171b6e05346fd4ee38b8e42cc2e44ee18d2e184c7a04e778966139273acd27029e340a735cee11cea39ac2d38e769dc33bcc77085a91dc53bce2d585af1de5480e03480670d4e0bec1a0520187023d748ffc39d23fb1e8c42548cb82fe0612459c8cb10a6069445951fb80d2019c1798340a3f318142d151f780d601a48fac5790b8d47ce38287b707de002403851f1850e2042373c6e7040547be3408685039547b617d8376a3d706d48f4c295040540ae243902b0f91479e02480df010d479623d840aa3c718c42c085c0a3c302f405d863ea3bf0f0421a51dd8a0e05e21c6c19f052e0e328edc05f033a1c7a8ecc3cf0d0d199e28584e68cc7198c3638666a1bf069486f86baa3af2dcc28b8b32a3ab0d341d651d3905a1fd42c751d18d5a1a1a8e7c6e10d95408620f90210845473635383550d7d0c36337830ca39715bc2c751c98d5a138a1a4c3491ec5471e2ef8f7b0d9d471634786b4a11b061c8468184a38715e42cd51c18b3a166c02d9110a37f1ab426f51158ade44542ef51bd8c1615c42ef51bb87ba0f7c01851b986ba02140b75005803e40128dbc381073d46d67248e570bba39823eec7dd103146ce351918ca21b44343fd51b19cfa35c412e8e8ca35f19f435f51ad810a05c28d5cf050da146a630086caa34f182436851a58802107a8d1c5fb0be946862c8919f8ff21e0a807c6a9201d46762b78590a33710a42ef48238d42208a8ccc1230649430622f90c0a32f1a548cb4f4d9e9a21128cbc3250d721bec41b51958d1a1b2a8c9c6a50d7d464639c8844a31f1a948c6c6db0d7d462e34381c906f5462604682850e3d461e07484a0a30b023c2308716a3070a4c0cf871aa30306d40eb517f80a209ae070826b014145f634b86d09dfb1e6c3ce877f105e3bf28bdc04d010d45e62e98b14961f17442e78b0e907f20fc41551779de239cc2d78edea2eb3c4435b517381860e5a8b8c4b321d9) (ReplayFast.packedGroup 6 0xadc3265409804200ac9e3540787be167aa02c2b5055e02da89bc29906e91b5640b8815100e3c1436786d50cd644da9c7c817102a201c78285e3226a4e3a7a5c187211a02ec05e8f4b1eee49d480c54038a32289a12bc25728034f245c053278c1a1a6c3674257a68e4c9c982851d04ae50040bf92ff26cb14645988b371666299c9d382eb26c950069a3817f264e4bfc12b8b7d16fe29c4175930517061474306921526cb210c3bf938d06154c9e99393c926c94ffe1cb8f4aa793146459a5365a64e2e0212bc17f0c024f2498282570d0a4d929fec475086d095e1bd83770546095a9ecc519164d4c9e9a3817f260a14749eb93c9264e146459889cf166e2adc599868f0c1a0adc90a8845108e20bc37b86b90aae193a993c17f264d4f269e4860124164f641ef83dd0d0a0c041818f31086e144a993cb8311ee275c5be8ac3264e2dfc30682b7242a48044258a710f460bec877839ca60b05fc9828510a7f7146459853f98c1a0adc9cb53f78af24faa993c60127b24c9c180830323754f8635493e0a7eb100421053f38416171a9f8c5c7043a107a9f7c6c70b454eb60e093aca7db15e42cf53eb88024b9a9f4c2eb06494f9e35593e0a7cb180490c53e38c02168a9f0c4010b8d4f7e1b18172a52f18343254257a52e095c9eec021005e0f8a9edc04f04614f669e48f3b0b394516345857922894f5e570851915d94f560f885a2a7a7236428c88f6a7a30adc9ad516ba2d61ada9e7c76d06114f365c184f113014f2e175869506454f26341857f16a54f1e0908184a78b11d42a252a595da4a9457b53c3a2a20dd29e0c4090b894efe34786950d222a729dec13d06754eee23a93a8a77315c430585e0a76f171c2e0820f0c754ed6050818aa767146428a8a28a76345441bb496189e213ac4b0496592ca13bc57e453f817a14fa8a8c30122a14ebe15b839ca75b0a6412b53ab83e2167a7c0c1131f0206a29d4c3c1086d4e9e3069214a6cb144c23a9365086d4e9634583010afe1a1a9d1c5710c3244dc8be53a18d5608442bc85c2a73f180488953158d564c529ced1ff0da14c9e2cd93270b454e6e306882d1056201c78285e309fe48529ccc52924294e5e8b48848a72b184c2e8864aa727171c2e1847b081115d6962838123fd0e26306869b10921e3c416883310560e1c1c488070dee3c142f185df0c9a192c897857501b646229c8c5290d9d09963b5879d073a0df41ba818b0472024413252ada55a1daa9c7c60d0bbe19ac368538d8216061298dc481083544c6898838f26354e2e0e985d3270b1a3c9c25389878210ea9c3c2b703a6413a9c2c849241f3c4c416866f241d4436336910ca70704ec2744b45968a2f2628c8515167d2d165e4851716894e063048660a5a714645714b478a424b4a5a0cb410a2e14545a34b41979a14645a0537f844217129bec5290a422ec29bdc1c706e94cf699e8b5386f62d4c1bb4b438a2a14645a1537985d63daa5d5c52917554dde3418374a6eb3c4435a53738afe07842ce53718c02470a9b7c6a90d0d4db68d0830ea6d70bec1ca8374a6d30e049b385590a960e7c8fe8f5ca6cf0e0477f91651056153c7828f5ca6cb180495f53638c324c247bd917ca6c31a2417d86a70d0d4a5e94b8256a6bf29bc28a8a70a6bb299c28b8a6ea6b71bd435b535995824d3e28b8ab6a5c30e5c1ba52c9a5c24b249a7535796de145c597535596ee145c59b535396da4d4628b8b2ca69f4b849a3534d8702413a8bad17523954d2e28b8b34a68f4d1c28b851516554d26597851916f54d1e594851916d54d1651893438a2e289a9a0d3091ef64cea97bd2f708714cfe3f487b8a67b19fc2e052978afe4a5a964c6f125914cee30c86970d9d4396175882121c94bf610892fca67319cc33a85c0a66f088c2e25335892a198a999c5230d9d4c169829270a5f71b1c97d47978f2e20aa998c7fd0b614cbe0e98fc18ada1a447e0532d85d61a7c3e8532b85c619a27b2c37d1ec93f5e7eb8668a65347fc9624fdb9fb619a2993c6831e754c963528f60a37f12cc8df53238af24bd635592f4a643074c98fd2db1dfd3d9e1758f670d714c7636b91cca637071c92f5319854a0dd2800c2e320014c5e354840109bd4c561088ff4a5d71a4497552e1a5c249c2989c2ad0cc54c4630492c4a61f074c986c2eb061147661e691d8a61748642e282190cc54c262b886190bbd4c1e24a865e83af1d440eb52e1a5c24c1693a817f030d4c0e0bf86cb0cee143a980c47701894bfe17d838f06ed4bf6355925ea5f712542b052f985ae09ea97bc46b0ac14bd610885c6a5bf0b5c96f4ad18d262b42979c78706454bc623584770cc94bbe25d81810a1d4bb62358436a5d7173c35b52e985ae19a2973c6a90b814b961e38473086d4b8e20d804f08414b860bf850f24de12ec1e6824b086e3cc404f8186907b20f442552df83d609ea944c3c125114b76537838116ed4b6e1758f66a5b31a8c2e545c98b921ae296bc17b03114b5616b8662a5a7148c5d150cd8d1e43328b2c38122c94b46016802302414b3e34492cd8db21b2a965c4b500613f567ea86b8a5931b742b052c785ae0a02962c69b07021b42961c2110b894b0635484dea43715c4348921aa57f0f3c1e0859aa57b174495dd2b1251f4a3c42252b98d0219ec26f4f738c2617447b952b79ece))) (q (q (ReplayFast.packedGroup 6 0x1dbc8eb876f03924e347b886d4a70b44d4a1b4f718ba63dc451c89dd17364d9e0e993849ee34d9c7b889e2a6cf15bc2e98f7126ce28fa36acac90daa26e29cdc9d5271f145c4e7536783a648c23b7d38d039205fc1bb837b030e0df411c8091271e1dbc5cf89df26ce28ea9c7ca3913ba2e6c9b3c1d30d1e4d9a3b7c5d3252a28fc3b789e2a71b0724a2a938ca38f183415b91c6a71b4d549ac916f23ae3dc62e991c510661bdc41688070ade3dc4306864d0bbe13fca0d53658a2e2b029b0d45906294cf61c0839c8deb0e0437a52fb8c1a471e8b491c48dab2b045658acf0daa174c347860d238a3c44326912f84b64e6a7a3c4a71e8d1bd637a8efe8393095c0e4912f238e27c4935c6dd02fe3d4484651c7839244bc33c86070d9627c412b86e105f61a140bf90ed0a2614e4a1f513981760282897c67f2292095a864c2fb02fe4ffc05d908c83930724864825713e2443629b9170a193452c12b4b758d3619c61c08b7486c3074c34d930f28720bac3c284fd0ce107260e48360a04f095c37087d89ecf095c0bf87d996a600841a5436193e22e645d08b670d32095c0bf837716a60dec1be802104724a4c3068b9d0dba0d2ea1385688393095c9678607283a0d2c0e4835782fe45ba1a5c1c902fe095c967860706ae0d2c856931d094e15bc28b8a67139e409c513434b84ae4b3c3038b7704ae1b649678ac1146247344ea81d314de2bac1a5943886af07240bf8257259e181c1b083571ece40c43ec90ad8a2e2c9a3ecc4a70a52145c533896d0fb22ada818d0f915d53d9e0e48f4982fe4d521abc2570db244e21a5c51d25f5072612b8f3b16a60dec88c81c926c20d5ca04834b06292dd630682b727391b5630686d509fe4e3a53fc6a3229127ce05e854693e34d2c5ba49af89264322168d0cb0ad1095e168825716f20b44a19454b89e225da29ec4eb16bd0b46168853d16f90e262b790e50ba63dc428283888a7b4d1c29e8f4905a249ac17d83010d061a140bf90ed0ff6144c28e84250a96074c538856f0d2a3c4c2e78b8316f62bb48e384012679152e935868502fe144c212867f21da14747a4856f05a20bec34189af13e61a548e393410c1227c497285c08a7b0b4493582f514650b469a3817f24d61a142898a7f22e214f428e854b1e920bec33f94251cee061497284e5215a4d9436f82d107613d2e28c8a6694ff3d2c93586850ff63d2417d8a7f0a2a275253fc51514fe4e347b34f4ba4d60bd434287fb2765152e7a58f4924d60bec8188b430a2a152a818cf4b24d60bd49d94f6da21a1642177c529094e074c347856f0d721724416882b105e042c3fa88211e0a1f5c132859305da0bbc8978f6d099e0abc15a8045070a018c81854658d521a1c923c583248d4fce2c293f2a8c7021411944d18fae3c14253852909a21b4c0918ef2a8c305fc1bb545d8d1e05fc1bb837b06fa08e4a2e47d98d3204a493d87d909a1517ea2589de8ec715bc2ef90c704720a441ba837d279606e411d87630eae1bac7cc81d50b9e44a294cc68f253148c69188590a6bf0a2406d8f749ecf074c7b3935ea4d749ac9a350cd9f864334422545d8d7220b441588071e0a431c7b684250a3a14429c6c4eb16b54d9e9c685c88a9727540e9936726be2b042a59438a8b705fc88c502783a60bac81353cf85d64f3a53fc6930d2a29faa2cc1df03da00c2a2bc6ab0422160c1fd85c6a52326e44d5929124f54d9e28a935f26ce2b02a2ac17f1e763ccc1a39118a8a70ffc2e35451872e513e15582a70b89513628c8b36a67b182499e544b86c643a2a24c401083550fe9ff80bb287d511e25a9146a88b0d1c79953278c1a4c9c7bd85e09e933d24a0054439e760c629e8c5d327a15106042841ea4631fe49185189850a4622872c69521c950ee17184990cc53c4635a8f11233946ae28c896c902b46ac40a53298702183499453c5816e1f7c298537b85f64dec92f4f499e924d1a813c6a1204e4c327a4c68902fe4f1435291710966462c29e901905f60c0ca208f49287551068b88689096605fc352918b05f614f480c93ff017645c429e817f287f10dc0119420a87b0bac3508738a87704ec35292e509c940ee02b903aa3670d948d94ba78a42148c5d35439a4f63d5c9864a038d321a6c50153cf83a64f3a4c1c5210a46260a949d293286f15bc2f052ad83a64ab4133476f83a6099c3b7919ca78b05fc3fd868516a60dec01093c50a8a02f4a10c0a1030d462e8c58b52a78b05fca1047fb82fe43b49e285128edf1dbc3fd543582c606127f6c06b1fd950ce12b94318a322cb2a17ca7312ee04a45af542da1361042a15c6070d9550a60c2818728470144090425784ae4d1ca149423146550a612b9425a84a500aa13cfab030d50969a3942385ea49ae0bf926b06f550862889275030d3c2678486b8a4d705fc84680bd24d64064939541f86fa08e48c9541785ea4f1e1ae9122a60b07bc2cf518d896a1a1a793c60d272d0d9e7bf87b283ef047c0fb831884af0c1412b9417268e05fc982836716a60614010802b1e4e04821b3c17f0d0a19fc1818513231a11d41b3843700464f1aa0ec36521d13c9e1b38f26a8372dcc15b89d4a83301540c45417a68e3d2e0bf8f4b260950568dd859aa8271834962541186aa1b02a07c21b0b8d503684d85c6a2330dec88c8376a817) (ReplayFast.packedGroup 6 0x3f460658fd0a8cf1814a3348138192204a910c0d12441207e2d7881f23d1530e0c7948ea983189c21b41c3809a070a16cd0fd04ad0b2616c82c9018952fe0258086a97b41dc33054bb8b364dcc8dd54b981ce021424f54b780b20f8a9d5c24706f13f6e7ed865ea3ef04dc0b751c585fe0bf435591f70af2515c8dd93ab28d536466c88d270292371241fc83f238952d62908f5ca53b027494e54b38272485aa58c13909ca479427154af82720d02a3bd46b28ed52b61988686a95704cc1a054a9880e18b497350f5859e18bc33150998c021a2c87a81eb05ae168c2ce82810d0619ec84c54a78af2529635582112725528e2d1859d0afa0f8a2dec5bd0d0d528628e8564a93f04dc272549d8d56171a87ac68b0c0243f412b857b238243d45169346a8cf15fc0f1859c904f062c0c380fb104d4df602c8120979b4df4a338bcca937520401854998afe3b42a4bc03102f64ec2944c2fb1d394636356918ca02304548085253a4a64a22a26c2f3228d4a862788b2aa23b14dc88e4ee98c4e17ca71dc6a92541356e6ad8e3b04ba38d2768c6010b393b1e7688ec69d9b51345c146cd9dca3ba43668ecc9dab146455b4ed19da21b3476a51d1896647429e0d1952781525614c829f0be5524e1be878ea923016c2cd50538082414a5dfc2f5062d2ea6080813a84cb2ea41328bbe9b0f0f040184d858a3a489267dcd071b0e361467d548f81de04ba683d48d1a0e054c6d3548d828e0524686548b8bba08f2a44c3cd0869521e09e83408f031e041845485830605caa41c2ab0c7d479623c840aa1ef1a6c87b434386860cea84ad09523ca198aa40c4bb02fa52049fe8512a9031434287843702fa3cc2418d30d106243daa36c66928da1982a3fc6ab28d61a1aa3ec29b0b852596853816892c325844b2547b868251e60828686a8ef1ab495054758b3a1a0c2be857f063251ce08c8030a8e30bdc17c8030a8d70bf4a35546f826605aaa36c471093951ae17f8030a8d3257c2788aec9e131a3c78446fd8d1e1bf2a33c52317512b6655e851915b139c62d58e70a6874d0c5664f6f8d5a12dc17f86869d3b1ab47b7498d826e0cea4c5c11d0635261674e8e8b073638424c1c983131614a44c24989931a147c4c4545f8d5e1a1aa2ec05907c6048417983c4a8ab1e2c422543f81fa03fc343543385fe0cf2a15c10309c9509e04e8186a5131a445dd4e778af617fc12785f31cee4a240bf837905563dda947d28f242950763af87449cef15ec2ff824f0be617dc23b868b2836507433f94251cee4a26127857b0bfe17dc2f98477251210d2937c391018939dea0d817f24de0de473b8f2aa84b17fc8e7541d86f60dd40bf8391018a00a421a541b813a0b6413e540d8a2e25b2a04d0ed24e612e421b53ff803a00a4032806b27670fa420f5385a70a446a8d6c13706a646b29b6c1d326d94e3623c8420a6cb13bc4be5343957e13bc4ab52e392e613bc5ad52918ba60e043c7526b8fea472a918c9d309de25228eacb6309de25ea8cac6a90b8544be86a9192a19304ec2725027943a3f9e28b8a189ee31a3c3498bc095431a3c34a8aa09ecf44f40c24f478b9e174c5284b3b8c263b12516c17f0a25236628b8a2c8edf038c85247638c0e4b3a36ac6d9239913462b785de871308d48bd822e85df1a64268426588522cea0e4c2650daa0e243b782ef1ee2072236ac26521920bbc0e486d51ee114162948f46895f4efc35a42ef84ae09940e482ef095e0c0c17a86e124d6190417d8f6728be0b84a14836f075d12be12b82650dc20bbc33c942a85df095c13286e103921dbc46c82ef07123f9c4f1868f0ade27544398877134a26ac87284ad095e1ae4170882d10560ebc3fa88071e0a1e1c1be87630a0a1b4a7f3c8d904ae3d9e3708fe71ecd0e2612b86e107113f9e7f393b30d1e1b84990888b05c20ebc35c837d072220ac78286d30a3a26bc2b34fe7947e4c8453e4f679ece0e261c78fe685df09943b788d90392432417789d513be21cc4d289ab0712278a177c2ef204d432612b8a0d8dc223c61c791d485df0bbc53c8a0111e229f2177c695264228ec51f85d305de2832813ca3116e62ddc478c1d30ba61a3c78848d982fe409a3b7c2650daa1bd61ac90e88dab09942c9c25706c31b84303919485df4bec8978f1084cb099417d82f503920bbc8648f6713a90bbe3b7938e84cb1b5413288d922dd099636a81c90dea23641b088f1273615bc0e4825704ca4d0c0e992310a2e4d542e788db05de4d5c5708b27092a515c20092e307d2106a132c56f14622ddc0e9868f0d721724416882f02161fd4403826515d6164c15684950cc62ca430484450bbd23c646c935886c31bd446c856f11e20d844ea89e3134a26ac94884fd21c90d867b393b30ade145c9aa8361144d3d9e518932114dd23c650889b92642296246cc2570dba3d9a37ac25726ca515437a88f10d1a145c9aa88d90d1e1ae4416882b068e201c7828315062e4e8c81c93570b061aac108940c91e32ddc478868f0d7220b44158347100e3c1418a8317274640e4575945716dd1bd69c686f52767145c53346f59dfe145c9aa882b0dea3c1415692c50c12198c24a8ae0a71b2ddc5378eff0dea20ac1568f05258a2bac3049334a6cb2b3c55b945d26c93dc651c89dd264229da3b7c517144e074c98f8a668dab)) (q (ReplayFast.packedGroup 6 0x19e41bb86c502fe15942b484930a8d4f6627a8cbca6574cacab888c4a65713d47a886c50d924cac795865f0d8a1b24a5e532b858a47de36285649e5b1a2c1f042c589ea0b1434492a51ea2512c6378aa723ee55c479694f7018947de36286c9059e32b4330839b23ed0b160a284f5010a308c01b80750e0e1de4ab78f510c82042c36286c902d631bc03380c5059e32b433082c523ef0aac6604f519ea24cac8fb4f518d8a3d428fbc689021601fc95291f714be512c5538af9229e0e0466051f786a647da27ac4f527b24f5aacacaef2b23173c57854f7aae219cc33b959529ed3cb636286c90cbe3f5cab886730cee3cb4062847b09bd4f669ec84f52b265644ab8868b0d8a1b2457785cf2b362bc42b295992195566e3628568ab3318bc1678660ab2f0f8460c55958d8a1b242378f2cab235644ac9c68915ed5646345958f95de562e2e98af489eb4f6427a89912b0a562cac6c68b0d1255faac5c9912b0a1a2487c9400ab1355c43628f0d0ad1561e2e88994ab0b1a2cabb90f92b0756042e7854b8a962de2ac0cb7b09e225e2abfcb8b2af72e749d9c5cd17252646ab8868b0cea19cc33b84010b82171c27284df04220aa423e813b003e00b40628083276513d69ec86750ce6264427a8401041e171a27ac68909ea2e4cabb90f92691304628c8b2e89eb55fc04289912b02173433c958309ea30442d4957b184913d60a2803700ea1c143ea84f4ab071b1434486c905520a6c3308b9cab031a2c3448b8aaaff173c345957721f255f6a188b78aaf70a941558374aaef1a2cabb95798ba2174c5c255778d1655d65c495738b9e2e42995c6c50d9212649954ff98ce619dc1fe84df08de10824c8d3d913220ff41fc95711ff126460429571021619cc33b84df084211bc4c855718ce619dc033806b09c93fe608580c51ff20214211818b0d1601541f449918316264406253d98d124f645b3556f8d8a1b24248865f08f61082ab6c2cf041a08d2ab5c18502e605ac1a9913ca7b31a2c5af85d316ca2ba487c93d916b9264607180df0841262636284970ad1260e4c18989132155a63558344aacf17fc2c085f2a2d715c430585d122d5433e1b290ce887b0f34284843caacb20cc35b556383a63db2ab0c24b06f5557e30281f3243155760f5955b8c0a1672a3bd477006155661178231010a0daaaabc47d08ea42da146c291051a0a1472755558aaa06b2aa9c05d01a60a1405b52098a4248527c0c0ef031e3e028b3c60d0bc1419623e8dba9dd316047744ee18b9a3b824d0cfb1134120962d582931049416635493f32a4200c2775c03b076e111c9048edb819201ca76cc19101b21c82737c46d081d39b68fe91b69cd339a47368ed90b5e3baa734cedb1cd2169c7374edb8b5616a476d4e758c76416431e4651a2ce19426e2c0cb247641940d84dbb855618ea3bbc1ad0e961dda68ece7502b205346e24d019a0205640a68dba9a0334040a78d1caaa303d4097554f81ea05e290ec4752439553623a91deaa9700d48214d9d832236727a1c4131e8555261dd845f07e1551e01a8070a75311ac9d45545884a14326a4c08d01163522aa1c5972a5555060db825b0ec148f6146923caa7f3c5c2b447af8f5e1c52a9ec6050b3550463539410aa7717fc96755398db215a2826c0d9209954de080813caa6b11cc1e38410a67f4cfc31254e18c02440aa47c5fd29c1490e02f8061064d10ae325842b09a148f691e92428dd71cc437584a9291d54ce0b1813f81f204fa9d8c50f0a2611d41e0926f2761483e09b81709edb483c3358f6ca41f483c35b4fe581a63f940394637855218daa15c05b202607e274ed52128d63a7225bc4b728561a1aa98c457091154be24c8083084154b690a9455064d54ae02d81f88d831a9436055298d8e1672866c4eb2199549e1df83e8aa4b0bd45a75523810a4fd2a90c583080a171aa8fc49508451b3e34886190d9d5476340850f0a260f3c9fe5191a3221b4aa8dc475086954664a484f113ad545e91889e0a89b1a34a2647e58a6205e439e87e48fbb192c3ee858eaa2b110432755138c1a45d4268843f0c955446309927d0fba4ad2a87c2112a1b1aaca85c5810b854bc697886290be14d7e22d819f26bd211e3fe8846aa1310cc2865501833e0e1ca805507896e13927d8d28d1f6249f2a82c5bf083d540e1a783a8aa03036c22d8f74a99f15bc3fc8801299e1642a7fc60d29260ebc1569396a9fb0b6c36f83aea5674acc2ef54fb80b6361aa7cc0672762040401848318d3620c292cc28724b13d3634d8f4d1eb953de23684dea9eb094c12382569fff036c7ff54f3833a131ca4754f188ca41c2a77c459099241c2803c0e700ca401aa76c45f07760fbaa75c41320ad53a6078818d02f142262239088a9cf154c0c98ff2a9cb0ed41eb54e38bda49faa70c57b0be5532e1be94caa9bf01ac03485c4a9bb160486c54db82fe1a141bb54d5a9aa0d12a6cc1ff0b65207e23381b5103d535e2f68436a9ab0df494c4dd380d601a40338dd31b6616bc6e454d386c605c28fdc6ad23f5459e8b386b6a3f70d1c8fd54d1828e0e7aa67d437039a08e413d54cd8c061b7c16d8660a99701ac03480670d5652743418344a99343641279376a1b317fc86c51f388b247caa61c14729853ba62fd8ee8a98f18149435233819a48caa62c6d90ac9) (q (ReplayFast.packedGroup 6 0x432cacd55fd8cae195436555fb82aa456a905c68305fe0bf48dd920a9b731b5cacc4d13812234dc6d582611b7133be0488d1319dd57e684d8408a86f047c08c92468fb71834a1b40a989e61f6c3de87b10e920fbc05a80a903511b962328553098a0fbc37284f2ab97572ca73515f88c2457a903d5b708b2481a965c18700a206120c4c05700a6062285ed0bd29d903fe07f92caabef14ec2b1846d09c157be1a995eeabeb1c74a418374abe717fc88f41f3a1c207ccaf0440da13610320f2c4bb09720792af8c6dd222d57be108928897d72f345f555ed810a08daaf5c5d30f1d262e1ae898aabd343842cf55e78bfe093c13f55e5890a192a186c7f50efe0c342c852c78c0607a496354bb823e574a9ead4bb26e643848dd93d49eaf4c347ab92c4aadf189ca6e54078dbe180c16d8668a0df18ac8375301aade3c2a940c579280d364620092c296ef1a3c5bb4d83880247d25b3c1e7288913b62768b6709e22d725eec06905524c025e3c47501890eae36383aa96cf13b45b34bc18a3e2f025d2cba50a462f1a5e5cbcb174e2f72681d28112fd33e66c88cf91b06055c6814cf982a2052c67c5281a50225d21d6c6e10759578e2c3918c9b3f180c24f47dd8b9a15b43ee4d1d9a3a367a884c2f902324422af0c6050b41577e304948eabbb035c3b855db864a131c7ae4fdd81ea3f72989cf5f070220dc78487a30c124c4c1ce4f679ece05a2aecc5ff049e17da1d2c331074a0e5aaebc60503d64862ae6c0d72b9945e61df94b6a11f0a7c32c82e6961f03648474b0d961a45e45878b20abab18d431e84770bed574e17a83189a7b063c69e55d19f22080229ac5550a69573e12c82c0ab670a14ad94fed853e3fb2ae6c28b0e35571e23b95c6a04711648115185832646127dfc0e91f7d572e3a487032b89572623a850b08693e167c2812e8b7b0c7c10045b98b7216f278fc1931e3d571e14f95ba9f7f0a7c7df55c581a2522e0ac80709f4f0a44a4544a38cb2128a412c31f0b56133441280191f4d3e167c28fe0ab8713341fa4ff78b4e3fdc1fa55c1876e10b2adfc2a908f618e2a3cc10328f13e761428f9c9e3f116c78f4733802e00640978733040556f60978015040556ee03280e501893e0e7c18206a29b0f148a655b9807256de06a8072ab6b036c324848a8c7f0a9423b85ed0c7d56ce12d82c0887b093c9648475087941b6312906d04053e7612d823a8eef3e741cd81910eed56c6139876eab5f02740c555ada8d22bda7dac4f116f136b630182d723a5367e7088d0b02a2367a6c0c15102ae05646c04d3d81a23ed269bcd3704be096c69e4d379a6e09746d655ab98260e6c60b55a9876a44fa925c4592495569e6758cd10b5e3242a98c05b07d1421602a85578d16155a809c43f202617743e387bf0859404e21f953099a71a2c0109012992703548424c8d991a16a42d58cd2991b324c2d38c8cab4b3f2c244550b8c4e542aad1cfc5073d4b662c092d8a97f039ca5f55a18b1a2bba92ec6d724b947068e083e0ab3f084411a559d8d0a144aaa0c0db2a8139b6736927aab330b5c330532d894e4cb2acbc6010d160b62ab7c6830b3d55ae11185c69c9f393c2d58e90a4db49b42894ed98f763b62a1ec2110b8e1a0c19e53d9836a0a4c40853c983ce262a9bac60322254bfe2538429287a20242ef5285a6ea472a8fbc57b005a093c18190d920ba0dec23b81810869474e0f3827a9fd70aac2f94fb38d122e727a3c5370ac1338636286c90cd1292e2e7899894933d1c52485d114952e060d785c2837706d40dd8308840b06d410249918d2a3ecc98647238cde0c22372c7b10fb513d60bf92fe87ab038c183c46b093d0b1616284f50d161a24346830712a628bc51e8a3509e228cc50d90f9132228fc51d8723146d0c1e18382c523560c1c278868927920c1e37282c516ba1a245c0897528d226445bd810f021a1a2c5bc84f525d620b43458b79165615b43448b810d2223d447c91d31e260f5418381cf0dda208428b86f28dcb0b14372895f058a042c0aa81570316479c60646e5858a13d4345868921f21b944b8897712fe25f44c8897913021c8e2b68ce110911b9627a815518dd006e1dc86e500361e9c391851707ad33864158f0510661ff43398677245a4ac41f6851d09bd331e1dc87230035155e1e083e8858b0b141b193d8858b0b1494284f50d161a243468ae915ee286c5538aef1eda558c0e689c3197a01fc03286730d9219dc1158165195a09ec63784e509c60e6c23c915919810b16942814509ea55ac8fb82c500ea1c143ea8ce10aae13ca162ccc708da4a148fb82c52ad6051427a868b0d121b2434680750e0a1f5457b8a1b15de13cc2a48f6d2ac6128c0e689c301d23faa796c295050e32ba663d28523ee3cb4ab5814500ea1c0438287a90faa331aa7bc1b529cb0a1c1014cc789ea331c66894f729c955ae3458037008a565a7fbcff700e953de28c84f2a97b1524250502b88ae40aa942c14509ea0214611803700ea1c143a586ff0f62042c0b594bd29ee3fe426d8cd1083e53b49428cd8a9ef042cab554bd99d2539c637532b8826331a861c0cf29da110c86152858d160f048ef83e90a1650628fbc4f518453d4606a875a858b0b1487c94bd2ae24cac16284f51ea219e436286c906ea47dc29d80c51f1a4a12a5ed32b058a) (ReplayFast.packedGroup 6 0x11148de516b8d2245aa7c2d5d908ee4362332c49b0cc937867808b9c9b3b17fc2c4824d0be536660a88f84832f065c0ca818f033637820cbcd99031a065c6d04d999b3a36627c3c24f1f0d52b634092b925ca1432924c47729ad06060c084bb021116f60cd831f249216f28c2cf29232920ee045883a9f47115c06c91851f452eae5d58be295ff148428f8afe9e0f10fc2ef4ec39dfe3c1c9624eb9809e0fa25ffc95514da13bc53d4bf797fe30142e68bf693fb454488c49fba8d652b24fbc9fb13fa17344fb4ead886214442898f2b0d0217e2720c03701a2054c03840b39d86390475c8ead0166396aa78c6c70ad1300e5fc8c029f6f48447db94eca9031814a4094672375538e127948e9ec70d1c7b1483d907a4a32a60c67f0d06170aa46c24d03951c8e391839ea90711dc21a4cf5829e33d27e3c39f1f8e2122a40c59b21c207d42d1517d961a3b0274fc1dd03d200c274dc4b309c5381e782917c9c07381c70186451c4d381e32486431c0d3a1e74d8e870c8e3a7aa0ac68305fe5052a3dc609055a1982a2ec22306890a3e149828f1c9151360f593e2a793040c0a144cf894e14a42674a838d2a1a3c5414bdf979a2f7a292c18d0a4934de34b8d36908f1734423530183de4c02999c03b2b9516f614985bca6171194ae1524b81b2492a978c69926654b7e0469552a4cf034c7f04fff88ba3ffa929c5fb25e141d601590748393162c0e4521188be48427cac6751f29128e07484a2a47b1b842b2523588b241c2902c5bf2b7d423e074908ea3f70d749e441c5838a550a8f4d5772b1946a606495469db700d476d51a78d5254828b4c47729c544ae0a594f2a1f71314a784e7b8d6239ea83cc5fd20f135260448d48838701940e150b185fe51ea844c62d298141d600f94808a0b1a64282506381a6430203bc15900ed3a960a5948c9cf71a3c9294d0f9a1e2bda583c60525bd2c062ed92c895f72bec5838523160135be2f885f708f6499a292c0cb035112260ca955086db019c0e080f900ae00c415190d506da406caf1813c816706d48f48f910dfe1d5c3ba875d0f761d547d785af052a119c0e681fb20463a940598d6f00aa0fc400495b71a4e1494806826b04b208ec73d40b3891206d48f4875d0f761d5c2d7829508ce033c40880b31d811496745822d01b6191cae7900c891316bc30481fb07da171448140b3814e02cc40687c90c8642c4244848b07e20fd42ed84430a4a0ecc75a93fd1d7d409620c876f03d60f82803c2a50bda43527e6c14f1f993e7e2f692ec819b03347cf80929f931244300862d07fe4c2a7cac67b0d0610321f2c3bf07c93d6630493a09c731e2c1914e378d1646a271ac42320661082719c57923ea17041548df29c63084c0e54e2f8db21afa6ffc6e122560eb26fad1690d6d37ce23e863a9be3184c3c74def9f5a209a6d7c3690d8536ae3d1933c9b531a2c9024d5b8c06473a6a6d3b708e24b9a69dc7af1dee0dd2698c1d31a612fee73f8d7304ba3a3a5fccbf917f618646004bf98c1a184c5fc4c0397fe30143058c029a73022402e80c91f29128e23884a29a6f15c430c85b2907f064c0c8883e9a27180c0f593e524b61c7496f48478ada4ac4423922c9a2317dc2f882a50c791f7630987dc9a1f257c2778ae899e7139407c90c899df184c94688470b6533b60948326938307ec79f496384aa072a4aec519138121060bf8b52902737dc6d8814d1a291ebe1538216837306e491e47239eb20c8a32ac11d21f5194e02083d70f5e025226bc1d30fea1dfc391859085a315ac33591a70be50816275922882630aac10286530d8a04c416884d7030d04c632986c9040a3cac098818b0556061c23e872d0caa150c1b890748e5b05fc4f946558ce61b14364868d0cee0aac23e853706e241d4333843525a2566c27280e902c60ec2329c2051e56061c098837d08fa18240bf85471f761b848e78569092e126c83285fd15ea2bbc37093552bd61af44f84205830e081426bc17f1f750816035806708fa05fc2a39571242e48d4102424182fe151a098c18708fa20e40bf817b0316151c098801d048247ec0904241830e05fc23e8547026220e4356806705f601a41a98340840b11f483195f1290504c6155818702fe3eec23e813120c6520c36e90cb2b36445a098cf2b107211f40c3817f0a8e1ab40c5817b05f6513436482050d0e13540984205a48e409402586530caa03aa098c2ab030e20e40bf817b06e2062c23e85471f763caca2682fb0d92511caf7951b0d8e031c2a486ad097e135c2b4900701d2125c24d945d20ca176c2ff95ff006200cc02b8131065a34744ae41318b4a0c741a091cd0e5a081412081311a7234dc3f7424199da354c85e8d50840b0904102472d9082204c39648419a9a04c469d4813840a21048218df5102637fa420ccef13851cb671a8d111c6e37c4719815921110906120872d108233bc12e8d5b1be634048448e388e5b343c7178e311bde0534844424184be06dc0498fc90481081668980930e1e1c2c3ab875f040a21046d48240840b36ac1028dae8263063c4b1872d0261258e0a6814f19e525764b1851712b957fe10991ef10520d02a26c18702fe20e423e854703160dc4aff8581289a17daa4fc18f0351513635694890cce10d4a26949f25a157fe155818702fe3eec23e8dbb21fa))))) (q (q (q (ReplayFast.packedGroup 6 0x7401848b7a44657c40e448b390ca4362456c4d7102d22ae1978140914f1a3417995f89147180c6dc48a18a3a43fa44fcae11137145c5754899849e4ddcaec48938bde0dea445d4db1459222600e8e2b2a1200c243ad273260617a493848678d0e219600e901c90c700749b04861813a3e1a427c2392bbd21361b183a8817317fc3654069803a49c4876824b1c55019600e811f28e500a636e9306804f03e409e4025a8f204f200ec029003a345c1f48027003a213c01280b902420d64034806503de08ca05cc027109a0b4c05c801d27692176370856890b7174cab14857876a207a427c02706c6572a426c84d004e01a4032836304692136460884d0172009400e812127fe4ed21f5c6df07d52136013806900ca0d6411a41b18dc20ec20d5c51d2479029e0d880a70355209636e8e368183182ca0540bf88b20fba035c5d11135019e39d902f0869009e412884d00d201ac2e28027116e030405f806700ca39d477186ab0d520e5c4278865128e22ac48d83810252373c68281591b41213e01395c31dc602fc03580690b8a030473a86ab06d61aa433e863b10ae250c431891909de213a42bc6a9004e217442b88ed10b5215e01384ef10ad217635486ab0cfa009c033884f10ce22b448e81291bb6174c49b885383de496a427c0bf072e01a403585c50c1222dc03280290dfa3b0c429851d113e108429488a123263e7c286484d909a2402412c84d004e01ac032884f104a235c49d8867083e108485994df111619649d4885c904b209485988c090a701a403585c50c1222dc7618f0929962262412c84d004e01ac034806711ee218446a88531166233c27885c51bf638a46d38e1f0c121bf47848465104921864268027018201ac034806500521084480888b0b8a10dc32c885710bb23dc42688b7034a2174278890c90bb01ac0328dfb1a1a387c7118e0508be4962427d01f2bc6233a426c84f109a578c46b484d817e213442786d71e9e1a9c1cb86a5004e22dc035806900ce4f4c8598853113223141c081291b6637242d58dd0909f213443a85a5004e22dc06080bf0c7a213c42e8937126642fc4518397070220f44668dd2909f213485f884f109a02fc2d280c10c7a570c444835f10c1222603580691bf9218605f83970b4a030431e88b700d617344a18893114e1a5c17583810e4616a4430484f909a02fc2d280c10c7a01ac034806700ca42fc42788cd111236d40ac8d090b5633fa427c0bf072e1694060863d004e22dc4318867109e173430983811d9d23360a7814d11f92136426890c911f110488a4875909a21d4486488980d601a40338db71baa16ac6ed487590ea2224484806500d6108405c80c109424524353867b229622dcae180bf00d20d7caae82e70462073444780b9017e0b9c2d28911244e36f2447c88f123a57ac44f4889abc621d642680272b8622dc05f88d510a60d7c85f88d7111222641cb838110ea234c36b93250c02443c46281cd2aa121d646b85a5018202fc03580690c823a5431e886d9d9e399c430c5ab1d95213601395c30d2234b48c089090ba21adc41b87a3109a214c4668875044a07ac430886c90eb1744034806524b608c492088d090c322dc0338065056e340491f484d8d2234b48c089090ba21adc41986f700d601942108481109a4e5449b484d9a5a1a448c08909116e174435b88330dee0194035842109023be4426806b00ca22dc34885d10d6e20cc37b842109023be443a806b0b4a030405f80671cee557431c921711da45da426c5d1004e01a4032885d109a39dc0f5886104624906156889aa303009c42b88b700d6230485988f709e206946fd8e1f0b5638a2696d2eb105a1fd42b685cf0b1e0f4c68bc8c100d6019420f48fd80d201946968d16804f570c1a9802691371a4444d4027804e230244dc60b1be9222e03580692481009e8c081cd1136570c1ae83692c02009c47e890d111624242e98990804f0074ae1835d2302009c44d960103f20894a3b93d2ac03570c1ae81cd03d6578c45b888b244e4d344885181a302578e87c93d2a303570c1b4890d11364604af1869511162424b0086b70ba6174447e95d7120158060338065105a1dfc7aa810b02d54606ae191812c01489e9138874ac0301a40328230abff181496755eb8c263d5a9ffc06900ca08c40f593feabc70d74ae150b3892a42ca6dec0c1017e01ac03386130c7a36f2ae1d5c32b96215aae7c1930351572e033806502e1570e03380651a394b6617a946091db13bc4764e9580d601a430486130c1a233c96c88d09d2307347994dbd9b7a3a442648e949dc7030405f806b00d21a8c771517780d601a48bb55bf8c16192aadbc56d0b9a163aac6c4ef1ebd55de3428e2b2ae309541bd541980b25062aa9c24f21e60de434182fb107243621b9c3730d0d55460948830a7df4fbc7a7867b0b3d551e3058f079e0e192a9d2c68b274a4a8aaa1c6010dae443aa90c02d004a3d8c81c9444a9e71b142b04d4b8112023c6a554898a1211d4a444fa38aaa3e8a7e5c46707e92a0e3498a82812f115c22184871f96025a6b0c08d0112023c6b054778c063fea681d18d28ed13b62768d029f53018c2338fa89d1301141ed4e878d0e38ae25d84b90061380e7018e8707363a243218e8e9c431174323848a9bfb38ac71085af1bf9535e3fa88072396) (ReplayFast.packedGroup 6 0x341c4b7d1ab12e9134e30492c329820fb4ab4812309a5057e4c2815f06fa2e0c5b49229106e1e8c7ad851912dd057e4c28b6917062604349815f039a17245a189878216232a103c9850d6213b4a2b8985060a081c1024985930a2ce450f4985840a1ac44c392a5130e2612745c2110d564382708c35304221aac7fa943d298211ec31780c51b7a01fcacf4985930a0d4c65c82110d5645441be8efd00f636d4a52949d05f6426a4c2c35304221aac7fa943d298211ec6de89849673261c102420784221aac2d28641063a396c65c8b3906fa3bf403e8901068200942c085851c224244745822f01ae0a1c0fc820704b23ce285bc7750581424616b82569dfb0844acf8233055a073477e4b3984221aaca1993bc930f0d4c042956d2b3e0b5c17186ab04ae03142fd8e9e840b2ce44c382051672174c8488af497cb2dfc28c8b32840b081459c89878ba655ca396c8c108450816396834d1b920812396cb390e5a174c5b2472d8e5a2ce42e993651ec608442e986ab245220ac5cf82fb21c20bbc1be8b73253205fc887472d840a1cb4ac742059672173c2e98987040a2f924c7c29f0189261e59c958b229a42dc1088b390ba61aac4c786090b861a045bf898721c21fec1be8ba72531263e4c38f0906fa43824c3c987175e13bc4c7498789e213ac4c350b79672174c8a686b106a6021410882330d564544a2b8dfb1bc20844355825725fa16041be90b70b85453659c85d3173d3bce09c8ef296732e248dd85d12afa2ce4358910d229a2f3a8ddd58f1672424620086ad0422515c82c8d9127e61604a5992b9006237cc03e829f083e016c11850338a6e46fa267c5290d263c143eb92150b4e133a426c08506a645441198d170062426c20f4393872623048758f530ac642441fb903287270e4c166884ca30323042b4517789de25da8acc6810b85454617f94aaa29b145c5a44b3996722e242e88b8496732e24abe8a0d158a55f48a889771ec608443558b8d229a43841be90cb09de2e8c28b8b38a29b2d7c277914c96a3145c5a8515186a62bbc6e4872ca1c30bec8708376a29b47b40bf837d2532443e28e8f77a5de50a2396c35304221aaca2b808502e6567c119811b022a24046da80311fea52742e181c105560ffc4018f77018a1cb42b150e1aa6e0d127b1c6ab06920bcc468cf632a420d1ca22821111a20d048d3813c9fab0df48f642058d6214645a4415f840a20d437c869328ae08440d28fd5055a08c4036807d02be240409195689dfb3bf41ce50cb9ebe20dc3d18f09217f19141ce50b78c123c22859c38f069a4bf283bd0b1290d416610893e6a073148c27586fc92bb563c4ae501d86b22efc17a8b4f03be07b43468da7144703fc9b749c98472459a4e2c4b51b65257680e8aef15f241644ae89c926ce288a4aed05915f2407457788c712ba4d9c81c8e7492bb40e44ae89c4a0df20ac782882d100e1f6ca0f911aa0b34f5c80e88c706b206c416f889f02fe423281cc6e10d1e06ac2b4837d09023ab4156865096134b4c584501d918e2be480e93d6a05f5504325501d85a64026756837d0355400e30695e4a0030d8c6e44fe786c606c27dfc2f506b24482557c37d25b126de3049492918f3efc5778af914be231cac7817f0d2a212441688071fce2ac4507938b136e40041be888b06f2109411c824f218e2aba800c84910563c143c7928d2236182455694dd155d3f9e4158f0502fe49ec28e8f81a1da1a1488c4b039eaa28e2463d58f1d0e212441587871e0a1a541c092c524f611a47c08b03143a231c915899126b643dc9e58fc70576063c9094f8195ea3f9c424882b1e0a0e04a5a8787105a1dfc34a8f6d26b63d5487b8fc703aa0aec0a38f809f7f0bd47cfd45b113d3a1e7438aa89f3705fc17a911892cb0be44b24f8d8c4e440a74dc5371d353cae9658faa9e1b10cc2f849658316488c806896495fb2bec290852915f93b8e11c860325f13b3e2b2853726b13b2e09485291e993ab637083ae9b93372491e41ab83564892751caf915ea2a9c4e182b726793a86318863301893a7e31891e308e642da74ec30321913a5616382d5018935b605d82a9010e08c26b5c0d5218135a66b68d6b088610fc6b44d6b9d4211346b54d6d9ada3acc2238ea29d0f145c5524a1f954a146455549c5943e558c4e24e75943e146450c4e67841647ba715c14302dd26be16f89ae803b0074abb4e23803a49a270fc01d1d0d381600e8e2a9a0700746814dff803a4e926fdc01d1d3d375600e94809ba7007475649fb803a27ea4fec01d13f935be00e8d6e9ba30074a0a4dc9803a37fa6dec01d200136e600e95e89b6f007490541e5803a07920f9c01d03e52f1e00e8bc681ff007407f4db5803a491a6d9c01d28c9369e00e94369b43007474e4d87803a41ba696c01d1f35345e00e914c9a1b0074a7d4d09803a3efa682c01d28fd340600e90e099ff007495149af803a400a4a3c01d20b1250e00e93c285930074164493b803a4ec249bc01d27a924ce00e949a923b0074a4b491b803a51d248cc01d1b0d244600e926e921b0074a384909803a26ba480c01d28d523f600e945891ef00748a848ed803a46ea46bc01d1f19235600e91588597007416548d3803a432a468c01d2071233e00e8f2a919b007483b48c5803a4022062c01d0189230600e8f0c8063)) (q (ReplayFast.packedGroup 6 0x21c67d407585de174468b807900ea17f419f897902e22bc219fd25b03e217f49b9857b20f21a2c355821123ea0efc48094a5109a387c201407585de174468b80790b9239ec5c78979172a2bc41a980750c0a519c0f5955d126e37446db867b02660ab4169833f158e0df48ff911a80eb0bbc2e885c912f22bc40428353172a2e3c3068d170dfa18d403c89db00ea0f7c597851916f60e4c56382b71d1e05c42cc8275046639146b981c704be39fa0b8c08506a605c449b40758ba225e4578808506a601e42c58ea71a5600ec03a870120421ea41d983da8b93345c37e80790d5608449d084cf23ea450c4af847b018a36ec14f915127ad133e9d086ab042247d423d8dbb238a3fd47ad42ef9a2e1bf403c868b1ee236442bd85fd24b64dcc0e681f120b22e7c5b284ef2b1a1724415810b05f60bbc5c884cf23df232c5b942ef8d56084470f82ef16e5416603c8d910bfa1bf44be835315ea24dc0428171826605c26c8c6fd1b22416468b8b91173e2e5c9538b651e0613bc4158f09099e0df48f68b72a0b31bf46c8863500f241645c88b9f172e25f4953835315ea02145998e8b02e624dc08d86c70c0a53c42b28fab0a3a35cc2249340a07338142864d919a2e1bf403c868b0d5615e410893a123ea450c23d80c51b760a7c81c915105f636428a8d3a10d5608448fa847b0af20d4c7fa9151045e471484883bf0b36127ca78503980f24e843048d170dfa2dfc5cf903916c9478e17990daa35728ec8a6c34703de3cca6b6c2d30361345e8d585d1229a01e468b86fd1ada40cc9ab51bf8c0a473a8ddc2fb274546ae8a680791a2e1bf4599851716e640ce85492e5206545de8548b72a29b1bf403c8d6d20b2443e2e89348a0b31bf45f24da196fe13c44be4d178d5a1a2c2fe925b20f23b1c9b982fb1a2d35b6356868b0af208449d0905923ea469c2038f6f1b42422484885fd1ada18ea848c1f103c200c26b6c29f27da134c6b65089a4324dcc0f880309b431ab410891f5080e4e841a9898d1b4236ec0f8925a9fb74c247ebc51d2a893d6e2bc86ab0d1647d42e183ff1b210cd619a80249b231aac6dd80252ad11bf603c86010dfa36447fd82e3092a00a436e8fd71eb6361c7e4c6dd1e723f6a7adc2e31f92031279cc47d0ac136de0428353046d1bf679c8db700f218049b98d91126e00b400f8f5b0af6496c48e83950a7a1bf404182271b0e198a7adc0791b22180477ec937005a3bf279cc0791b22180449b802d1d8e3bf683a93469d8f1a2c2bd8f6e9b6f364403c8601126e007c9b98db70d161aac2bc8e1f268d1bf671a8421017a1bf2745c11528dd0856355862f042a170a743c415043a47d26dec6ad2961364684c807898234ff49644bc58dbe0df41d193811e110fae17083ea9757020c71a4b398a2e2db2554c37d111521d628e8874840b45dc5af407980f2081487c8aa8956b2d8427789789557261c187407995de01e4ac84aa995522de455480790b9e2dea554d43100f2173c60846fdaa6a35ba366c05907d11ace5d58bc480ff01fc1a0453d8922126406245238a7a2de224dc24b04f50caea9b925680ff0bcc197813d01f20c5a03cc205040e081403f849b00f21aac108950b234e0cac2e28407086e42a444f4403a81a25ca195c20500f21b74317832b11a615a2195c20500f21b742b2407980f2126c03f95ef28d101e6102807f093608448d386ab2a16100c03c832b0b8a101c21b90a91d0d0cae2018079040a01fc24d8211234e1aaca858e870c5a10dc854407989362ad4355821100fe081424d80792982171435991951556542c28a94ad155101e624d8aab040a01fc7af882b1e0a182437e92090a3a2aa4259862d0422469c355950b09c636f42918901065601e2201cb3908063644102807f09363d7c41b87a30d9a0df41ce82ad0cc60e5448446cd8d560844a6085c50d66101c8ca86750d02469ca859569027236cc6de84d3086e3b1c366844515c138461ca80c49b23081403f82110b8a101c8d386ab2a1610dc6c84403840a2ce403f8211234e1824316862f1c221bf428e86dd080538468448d91a1524d5259cc49b27ad1ace28e84db29a9148e25991bf0b761b24362866925da1432269c05b27b501e6317862d018a36f403c959e8937081403f821108023644269862f040a54bc062407f8a460814103807f154d100e2b3815f8936031203fc5230d622ce46878205040e057c29186b304221aac1a991511c220df457c8e8b10961e8c1ce82ad2b3e01ec03f8db5294a52742e184030c5e0312745c6dd0da21b4c304851d0b8617142b0858320a12ce6102820702be1b741088b390c5a124c2e284790acd2d0e3498b6896730814103815f0a461b7459c86091686148c57c4d078a8e159a5a1d4a10df92ce610886ab2982170c2e286752bf12b664a984ef145d287e0e48b8c930b0b5ca3b496196d213bc4c04523840a081c87c815e89a718b41ff85c4840f0d34874415f82be081c7b18a32840f057c1038f63145d081e269815f1ec628fa0afc15f157e081c0af8ac309a7084427584d2840f2b640afc98502be081c574896104222bb4269cf5f10561f5c782868f219a4bc4291837d09a5081e57c815f930a1ac42768207130a0814108815f0d1e3d7c41b87a31d160df41978f09073a182415692c30cc6105c11881cd0b92) (ReplayFast.packedGroup 6 0x92c7334a8780ea29e42e98a728c7711c431d462d951a3d6ca0386030c5a1a3487e8a86951f2d1c3594a8d8c5a3d6c7df8117092a18b4543c0750c5f3e6c9a3462d9eb6045c03a86b1219a18bc3168499010650ec84f91e08c5f0b5c30195d703d64a1c5838d831dee501c20c82308c5b3d6c8668117130a0b5c30180750d6218bca0386630c1218b46c181cd151e2a345434a8fab063d4ca9390ea950f01d49df8a870d712a36034817f08fa20e438e8378950f20ac7828a87151a28fc7618a150b9e285a546c82b1e0a4b6c543c075151e2a349048a870b9e2a12316cf5b05ae18bc33190f50c5924ce1e190c88c5f3d6c08b84910c5e2444a7e462f9b223d6c3588075022e180c16b862f1b06077424890cd130a0314123934724e2516c499817f20320c0c1fc93a9288250a26c8cf5b022e124487490cd130a15140344d83aab23bdc13d462f822e12447ad82d71b061004062862f1b21360e08b8f5b130a124406285450c5e083c6c19346a1d3045c7ad8985268d433604f92c6a13f108421183fb07d115d634885749f9312547e48028975b07bc48d4ba5974a14845d64a8d80ea2a3254ed2e52752107a547c0751532173c54e4a8d951e173c5464b53860607bc5a980fb2ba506061818180a0b30bd49d1501da5ca13827f7c6010d16438a7b8d40314653d6e08b90f904ad3d2e539931315893c267a58a709bdf3c240f681df1bdd3cf625992ef2705360e2e292e51b0519561ae86549317262c7948319023e3cae07f8cf29e531a1417c90c89e130c5418d811f1219391603283189bdf019448683169b231714331820f0a79360e286867d22b12c6e1cb8b1585ea3ccc86a837495630a7489b4aad86c657b2540c53d0cc5298e3548d828aeb1a4c34a8a80822f045c03a8d911e12257453181eb1c8a0ab41698aad0ba22c6c5588b23255215d2556c11714c61a5458a8b131bde2ab2722c6051c893c2608b8af10b9e42645774e458502374604f94a29b23045c6e88d909bdf2f1458c4dd184ae045c36e8e372b29298e03a8a610ba2298a6c8caf10ba22bd2316c62d018935ce4f98566976f07bc4c54b6f97aa147c5db4a6994d2145c54248d38d2a1ae441587871d5a0df49e581fb263e4de40e6810b046240340c541a58d1e1b4208bc1172bae045c2bc868b034a4c140f78d72834b069403a8a5f1436234c0e6930d0efe1e6c75188d304ae1b846e4856906c637ba469c07514be069457a869515e6045c9f692190d8e234c5538af91d460e045b748d39e7a4f5c6e488d306c64df26b9d2190d8e345e9eb93dd2ba60bd4a5d8b5302fe288c2b48fef0ac92f161c0933d16df47f488d4b6d8702446a4b2c4810ac5234e2b4876f031517263be87871e7d133ea289192834b426408bc075022e25720d0c3811d86133c94c4117822e1ac40d092a50dba172430181a48b931ac495286dd15c2145c575817f0ad23cac0c341a191a6180c08b80750342297c57c8ae9154e0b5c1c08ec3219a18242e48aec8343234c30182db21d21b7c0d08af891a7072457746fd86ba1a349e3811d12c9133e30f84ce8b931b7433044cf9dfe20dc3d18ec308d2459499e81932bb9069616b81a4822f045c03a895d05ae01d44ae860327ae1b740d2c6610cd218b4317815e83432f141d7411795f2045c0d086b12b5a2b84886889a8343045c26781c9203a06841be807514e612fc47f88fb12ee2e1c5538ec322ca4a6430f861d0326068c0d293512789068603a81c9203a29cc8c981c7234e08e492b86a9097e172447f88fb12ee2a9c77f83811d86459441692990c12187c30e81a10346069440385c3278a15ac27f85e48b932b6c76186090b8605ec6d388fd2ba50e2605d820f0711045e267835d0d1a0bd47998bbf03be07b408b8db51445133e57c85c90dfa2db457786b12b5a01d4267895d0dc20e442b488d324792db62e48a1b00ea07247af882b0f0e0df494c851d1e1218243548a7327960bac0fd91970b86048c79446fd8dfa2bba453cb79109b2cb428b910d16d91bf603a84cf289625722e4caef00ea257426782e11d5a095a267c07514be286c55389c305d6074c9878f57287220c43be86090a3a048c3c389c123090f6e1d682568727443412b433f8a2e275219ac05300ae062a177c57923ea0efc9c94171a21e2f9203cc237065a08c203ac6fd00f2345c03a8171028a0cfc92d81ef147628fc51785d109de28dc03c925b03e241e42bd868b0d5608449d082ef23ea18241df8f0912020df419a9568867f01d468b86fd00f20cfc2e8914d146e133c50d433f80ea1bf48d5807882e301d403c817124b607bc82c85d1146e254c1a982efa0f217f42bd868b0d5608448fa90b1077e42220b8c0750dfa01e40b8833f0ba228dc1778978867f28ec4be82ef86a6478a0b8c0751a2e1bf403c86ab04224e8426791f508f6229c50d40759a2e01e417785d100ea05140b8925b039a0cfc73d8ab50d7220b43bf830f0216232c9ab433f80f205c492d81f10bfa4dcc2bd907900ea345c34586ab04224e848fa83bf21122404a528d05213e387c743810519f6051427790ad25c505c603a814505de174468b81711cf62ad435c882b1e0a2e3c5ca8b610c1a446c9cc837d23da2dba0b8c075028a0c1468b86fd00f21a2c35886ab0af24e842679143294a343c012802325a2))) (q (q (ReplayFast.packedGroup 6 0xadc6d544cf8ce2072446941f385ea10040f981ed1e76133c0bd81c7128d19c635893430ce2258237cca5927f229f232ac6a91a9a548a316c6950d6a20cc37b882d100e3c442b7860d25f640bc8b3431989da100435493f3062d0a4e17a8ec11bb654cc89e944284eb2d8c094897a84830a7411a41f388021aa49f9898a822f082c875410fa8aa446a02cc07500b217440878a75022e18b432a827503e61f5c03a95d7048109d602c85d1021e01d453a8059021e07cc08b862d00ea09d418c86f921d229b453b8a672452145c4158a6f1e0a0a4c53e4319822e043c0f9862d00ea1ac437c8bfe84eb01d408780590ba229d403a811700b2043c0f989c12abe15e40f782f704ea4c1478583dd0632019410581cb150629f411c86b9105a20cc40386f714ee299c4d58a590c1a178c15b951493831ac413a8bfe8cab01d40878f0883e7043c3168a86821f043c02c85d32afa07cc087869500b2174c08b8a35170e195404290011381195608780590ba617445c28655022e01d410284010d5224349a94655821e01642e986552af92aa61b18f6694c7096412b49c1958a27045c64655821e01642e98117170e3cf446941f383e6043c02c85d32af907ce0f9811714c61954087869500b2174c316811700ea081420086a9170e2e349f9836113162b140f38bc5056e276218bcf2906b22d3c18b81ed1e55298e02c810f0ba62e1c2e9862d06c2234e56287ed971a15ce3068ec283e7043cabc8058821f07cc08795d704ad14169fd8b7c84eb0bdc0f7831921d215e43458a630416288a0f9c62d02e2043e08b862d03e61be4aeb8075021e09067b58115126e1b1ca788565092e123c120908c821f045c316810f03e61be487495d70d2a016435882752462130c28b92e312c214149a182b7178a4752282c6e10ad2460424b8fab059a083c846818b104e08c40be880e898725b42778b2684eb045c02c81f3098643a4aeb931f243e0734085921904ea232c9ac8aa926a909d690f810b031609d446944c3822e043c0f9862d0df243a434a805914722b6435c882b1e0a289c28b8a31147e0a4e9d3851d25de048446541f3822e01642e881f3010a0a4c5fe9356852701642e8810f022e28dc17580751ed6042c08a830b126e1df43638f050aca14745c793a7172907ce08780590ba201d451b8b8f26ae07cc88e90a90a6e2ea480e41f392f20bac4818695156a4c7c90f86b9008620b4415878724862d84086812910460c9c0da829304061d54374857309522082087c11703de0bdc18c811903ee36e44768bad0d8e043c785850500b21ac4261820b14c607cc9a19231056e2584a50920083e71a5402c86b9105620dc78287a30fda07cc554c381219507ce9aa81f313c51fb69ac8ac9159e2abc88d44c38d2a01642e88ac7172a2e3c33889da83e70adc557839c821f519c88488ed03e501663f6862d00ea29e40878117010a2aa4261862d00ea38cc35484012a4601648d2848f200a360c9db900f1b6a058c02a818a9c6718b4aba4bfda15214dc54e85629553043c26181170c5a02145548a9d2152475a554cf530ac653c426d8937022a4a0a3ebcfe70d521004719856285e30bc48f844c380ea18b43eb8aa917fa2a8408b810f14760bac5cb8acb16ca2e242b790f509862e7a87acaa126f2042c7b54aa9821e045c04280750c5a1f5c5508a3b05d63dac0858115243e0c2c49b877d29e23c143c38a9d15513dae042928302e63d6e89e943497fb40040874aa996ca2ccc5cf85172bb62aa45b947d7822e043c03a811d030a44f48dc450583de0bdc1ae831482b72fd42e78bfc821f1fb40ad862d022e01d45c485cf1722043c3548401121a475a087c62d02b62e242e78b970ade25f45438907121601d45508eb916ca04a42828a3b05d63c0c90f90e5263e465c415810f021a12a40e787870dd20c9c3aa8293040514163168b651d72056c5c4897d150e01d4781882b0fae2e7c2828b7303923efc7cd4f3d8dc2399e2b48e67059a23024efc6191d85243629b8f3c906b24fc869893486c30d640d882d306c1056e316815b17c91fb63168be48df3298c9fb8f5b21e9056e0ad862d1666145c8868b7282bb1b8491e85690a76125c46082cd12223ab20adc62d1d72056c03a8aa114f228ec59982eb1ed6145c08591ee82b701d43168aa10b16045c0f782f703ee0c6408581191b723404476955d121a169410585d514c6072c3f68eb904721c2435c882d106a1da437c8a7912fa2d944ef812902ba056c0688edb00e600e4133490d822e0bdc486862d00ea440453c8b9716662b2c5c88b9f07024d8c28b842522ed440603a862d15423ae435c882d1056201c7828b9717224e8c5cf42f78d060bdc17c88ed260924368808f0b2602047c4864bb9976a173c5dc4a4b949626520d0c90703422e7a887c3fb083d016604291a50d521004a919005091e4edc6da921700b2429a486c3dd121943d62bc868b0d521004a2493f3096e23b2875c24b039543a60f8928093830bac3068bc5258a3d5c1568845039a08c43c589c0a10712cc29b931689870e0426184c70982420a261d19109863d3275cd36516c924ce80293f50d5210044998eb8a03329c42788954953701d454a85cf15353f9e9fb8a631eb70aa431d4e67891e1b8424b8911075d36461698fe69b0719f434093b6951b) (ReplayFast.packedGroup 6 0x2e5c17b8b8e8de7016434a801b0d6a20b43bf8a391eaa042c13a86f30ecf44348b746f391962d1217cc3b5240d075e0f78ed10afa18049b98f1b130652dcae941a18de6075c30081a083af0be437981c903ad1bce17c80590d2a006c35a882d0efe28e44ee930f2b2e2e1a17cc01b022e1a349118b7d1f362f2215fcac90037006c34a80590d6a20cc37b82f9022e01fc25382bf0ae6030215fc2bf05f2045c03f86ec8ddf3f1487b40c193c603045ca46ed973e277c5c842f980b21a5435a882b1e0a20b4403811700fe2b3c82c8ac6857f006c3008117034307bc4d88ed08037006c0d081d785ea0be20d0c1c9003601fc02c81d703422bc44ef8af88343016400d807f03ae06844bb82bf16f226143f68b88857f437c1c08b8c83433bfc41986f7105a201c12c807f0d2a01642b790d31e224a1415f81a10ae62cdcaa38b948a034e8c59b9547173d0afe41688071066079c16b8dad0c0608e477b94cf218e08bc1188609076e49dc20b8e73103e3b7a0ebc695158a2b1c2b786b5105a20cc3fa88070ffa1bdc8e588d1156e075caa38aca80371a5402c86b5105a20ac41b877f0f0e1e8c00d82bf039228d44bb8f55171a43dc0a391b684774c3c11d42bf958a26e49878a108037016413a801b114e12fc34a86b5105a1fd48ce91cb04b220ac3c388070efe286c11dc04721a615bc34a82eb1eaa073c8729243077203cc37786ed0ece1bcc28084d1218e0a4411d401b857e006c453d431114d006e34a86b510561e1c41688070efe1fd425f856f21a6472c8ce801b1ee22614316ca3b0ae628fa00dc0470d2a0bac7aa81cf21ca490c079801a857f2b1455b8aa7057e2614565862d159d0afe28c8ac284eb09d415f8a7685ef48ac5cd4275857e016413a8932857f0bdc15f8a5e8aeb280453995631355129e0f786051362167215fc2bf1dfe20cc37b882d100e1fd402c811700fe15d40358947094d15d617b9099022e1a3417b8aef116e4f5a17bc2bf022e01fc17b8a750ae201642ba86b510661bdc4168807131629e406089ab11a629cc53395472509262e533898b1e121b7471b81c914e5262e4c2851914e10a6e14d82169237183453e42f780b20afc77f882d0fea201c41986f705ee045c03f891b00d72d945b08571018245ac03589d304720ab48e98b270c0a551c8e58b5e93072d4c49b491b822e0bdc48d497385020274062491b85ea246c4c18b5e92372c9c34688b70a322d72486ca2f13a6558c4868b5e85ef0afc77f88330dee20b440387f500b2045c03f898b05ee129e4bc897d0ae203048b5806b129208e415691d312da1814aa391cb12ed0bde4bc84a70c0207bc17b891a894f016477f882b1e0a20b44038977094e486c17493a31301129e25284a712e61a3445b87fa93631a0c48d498b80b2251a15fc2bf14b1260e0f78601123707dc48d4947825224ce0a08dda921b180487e48d3a212375215fcabf00b205046ed812912ad075e182864104b2079c16b8dad1c8e3a4c77b8047057e39cc3ba81fd03ad182e30591bd0882192a468c5710c36536237ec3490df9199636e866490c7036c710453588b614d22c9c0d90b25163e06c858e907f1b6c8674835805a41d23f2c08b1a951f5e19b93c88dd71a64aed40f781ee1baa3bbc45720251c9e2338ff68df306643f246f583262c3a29ac1930a6919c606b87768cab2ad45c9459388b241ca2c7c1932aa90cf60ab8726822f1ac41b580591d8101fe03f91fb00fe575c0f395d305ea369c08b80650caa1a34a5d81190b263ccc7df8b6700b23e6c54186b7105a4d549ac87f5067a0f4c9a9858f22ea19bc53b8b6312f60e047658b70867b0fec6d38671067a0f4433e85c68ce310e43788477266e107232ac07f16ce079cae9868d05ea52ec08c8da70b2604fc7df95d700b21ac46878ddb12ba180c16b922305023e6c2a091e71dde34bc714814d1305164e5118a8d1b65158685492e51219133e2768ec0896b038c062440595061ac475c896117fe47545b69342867b082c111910f00c90a4e23880c483e718ec210407f80fe07bc90c86c70af24c143468d1700fe07bc9f282f52ba648643638579260a0f7412b80650416072c12881f30b8a104c2b441f38c7637cc2b341a39a1e3b0203fcf63282e01fc37a807f0d1a01643588257034607cc24a8d0f052622dca1741f38dba01640f98a1f116e3d2a0d1c25700fe0bd40d18f9e85f32cb4a2d8b3885e3516c9aa41f38d624d0c4b08bff0ac20e046c241a388021254499841a80ff505c19e807f0b4a07cc2c9805915423ae435a882d100e20d441b87a310561e1c0e48bf517de2a5456e8995176a3b0c8b28381267a04a430e883f0346208c178832083e707cc1ac86a905f107ce0f9895c80ff01fc1a4833d00fd0d86a238862867b0bcc35588d080ff01fc4ae43178df226aa17ccdef005e101418b407f85f20d841a482f30d560d1c108807f06790d8617986ab068e08441a094570272218a18cc56909d90be617c835906c237bc25a8319010a0474554431986b2016435883191d8112d61fd8583005a1aa432a92e7096a4edc23e938285f3133c042811d06ba4f1c34182f91c56100432a44cf80b21ac40f98a83099e2ffc0e48a9914b626c48e38a92899f133c91881c913f227d42b989bc899f016426791d503921ad45f88adb106e)) (q (ReplayFast.packedGroup 6 0x16452f810d14f90c9e784804380862cc434a80590d6e20b400d80430efe0c9c0c280430a2e05fc5b843278216047458141a1823a062cae98053014202ec8a7912e80870e8402181a100360514193804304ea06821d0c0430dba068434a80590aca147429b83a10d6e20ac782927b26a90c9e34a80590d6e20dc3d1882b1e0a1524886935507024b1493d9413267a3f1c30f861d0326242c483832687431b74767437fa5ca4b0211dc51d12ca192a021c257003647ec00d814500b2010c1bf86b11656145c11d8b6a86ff016400d8145008614645708317862e4d1a021c37f1ee2010c5bc437f9ee2010ca184317906a375217bc2cb12e508ee41a86050d161b2c37181d79baa42620d0c1a1003604740c2913d0316075c806835d02d1075e00d91fb0343075c17b81a10d2a016418b41d786fe1a540d080590d6e20b43bf8f55021626440e682f70476006c0a283a10a923dac1dc8af503ae270a1dccf6b0c0a37440c543a184ae1ac43028efd25490dfe34a80590d6e20b43bf8f550476006c0858f6b21310c9e06b8f8a85ef068411d82f7064e2094316432785ee006c2a4823b0d2a068402c86b7105a1dfc0a28f5502163dac84c832706fe0e840ebc6950d6e20ac3c382eb248620dc3d188330dee20b43b4910b247e502c15b8ef901b2184430781d726b50e8634a86b7105a1dfc7aa810b139e232c19f437f9666145c8f743278d2a1adc416877f1eaa042c0c295d70dda15cc7a442f785ee06845f285731d990bde7b8823b00b226440e6949921324d1c41a88ed27c508ee0d0801b00b208ec17b8695062f1adc4158f0514360c5c87c8a3b282628fa18bca2f09d628ca17bc6950d6e20b43bf814500863d540858f6b15dd08ee11d82f70342286c87c862c8477006c34a80590d6e20b43bf8f550216051411d88cb26a50bdeabe8059003605147b8823b8d2a3c4494280470d6e20b440390d30ade20ac3c3877f05d63d540e790e5248608ec25484ab206d04ae1bf812b06490bc601782d71bf6180c24d41f78a163e920d0c059003606847b58aa683431a54085811d1a322842035ced51585006e035897b0342006c278806b0ece2df20d0c01b09de2d8c035c01b00d61ac452c8bff2032016453e81a114ea1aa42b0935c834321244158f05105a201c30c930926761e3c21284ff21524b72086c84914e61a3c8ba88330dee15d4533898508964a5c53c406b80d6043434a805903421adc4158f0504ae07dc41283a083ef043403581a10d2a016435b88370f4620b440387f5129225dc0219175233a254c201896c8343255c035c10d0d2a016435b88370f4601ac0d090991d45068602c8317021a1a5435b882b1e0a095c03581a103ee443417a82f1258a186430493f726ad07de34a80590d6e20ac3c3882d0efe006c88682f707710686035868b021a006c02c831704ae1a5435b88370f4613bc0d082f503ee274c593851725c620d496c817f1a020df479d8ed1073a0adc75c41a189de274c34a86b7106e1e8c416877f15b224347aa81a11d7101ae00d8695021a13bc278831700d6095c193869500b21adc41b87a310563c1441688070fea2134ab19175233a0ee42018b37258a1864886807f26ad100e28b8445218e096c1ce837d25b24b721dcca270a2e44345184327aa3244349cd406b80b21adc41986f7105a201c3fa86b11a1e274c5ae82052ac628bc03f90f900d50c5e00d84f10d624d0c5618275a21a4d620d0c155247d010e34a86b7105a1dfc7aa899110561e1c17592430085043634a8059021a068435b882b1e0a09d4193831711a6259c5b6896a864f0c9c08683b90fda25721dcc32704ea068434a80590d6e20ac7828985074326045b6897c864f25bc13ac1a10d2a016435b882b1e0a043413a831711a62bd45b68af8862f234c84c42758d2a04340d0805904ea1adc4158f050d1a488c18b8b8916da2e3218bc05903421a548ba86b7105a201c2b7810d04ea20ac78288330dee1a3417a922300fe14045ca92a7258909d617a801b09e2016435b882b1e0a20b4403807f16f64e8c5c1410d821a254c02c801b021a1a5435b882d0efe3d54175930d10561e1c921804312ee1a2c4b78f052446101488684028087010c35b882d100e15bc8699175039e208407983b9206a456a086c10d0d16006c0d0869500b21adc416877f10561e1c13a8f05244610148868317147e2db451d43178d2a016435b882b0f0e20b43bf82f79eaa052c87b935484eb13c45198f55029643dc5c1410d80b2006c0d086b106d6043434a86b710563c1413a8ad9221a28c451f838124f6446c28e8a3b144e2c049118429196909d634a86b7106e1e8c4158787105a1dfc175930d1eaa07340a58155064e0e840fd82ad045d043627884ef0d2a016435b882d0efe152c51988f911ea15bc8ba8f1305d63d5402381cf104204349508517198d06864ab801b09e2096434a8059154e22e445a8ac3130a2b2c56786b70c1a20cc9cb928f0f1e1bdc0d041d786fe3e2a08bc83502fe50a200dc01b14ee006c02c81d7022e0c5c53c411783ae045c03f801b094e016425793bf14f229cc8378a7c83af09d408b82f70fda006c0eb86f28fdb1a3491146f38392443453442f780363c2215fc60d25f64a549d381a1a6be192a00dc6f300fe0afc00d81a100b21a5435a882b1e0a) (q (ReplayFast.packedGroup 6 0xd640f3c1e7049e491416392e0823f0d6408f821d8036082e08c835f1f3627c20c0c56f264d047e08f95d303da046410e88cb0452427c0c0863309dd060634683590232087408f95d303be07b4114909f06ba0bd4379832b043617140c083fb07fe1acc8a7891c8303123cae985810b8a0fec47e81811bb2094c460411f843a047c08c83110626082c03283fb0482020c11187fa8483087408f811906220c4c105806507f61a342ff8581083e0f0c1e085f10c6216e41c4411f823e04641888313043a0c6c0328a650482088c107909f09df23049a34241843a04641898311063601941fd811f0d1a1604511835906be171c33e856709de09022b3c3fb0b02171c33e831b1446427c277c08312d10c6e2c0831a89c3083c460441b9d722e72202c47d0a8d082e2c0820b29190f46074909d226e0b9a1c4ce9504610c6e1058962848308c484785c4843b04641af84ee82330d643468a69023257c49118b1b21f20bd479982cf0176077c37e831b0711046617a91211e6604641ac8a690d86006c0ef813f908227c208cc2f50d1a37bc53481190d8604fc10e86af078a476484d83591e6607b4890824106ea094c460841a8483453c41c80a10bf1087679981ef14d204643618359027e0bd40ef8d3b177e448c80d91211bde516c1fc84e12bee44640c18a870d8607342ed821d0106089c4b380c504a60dd41be824112a225344a391b08483090430e8a331cc239fc5fd87ee84833b04709814f1b8d0876536825304820dd208cc13f05ea3ccc5df912320360d6453481ef2242046458d80bb06361d8c58688d30c3d046617a8bbf2246406c1ac8a691bde15245328119080a165436c83d112b2453c8b9849f1a0d04665df81191e6607b44328def027e0bd453481ef06fa0dd420285950db24b3c2f4821d227639bc2b3421d87c21b6410e459585ea448c79981ef027e1842202cf33027e0d6453481ef039a463c45343d1863652fc6b9421da35e0f4209fca6906b2271420282f51e662efc6f791212246436c09f821d00362c6c05d820f0b2a17141fd8d0f22f6072468e89968b2b030c6dd9318843b29a42028def043a29944f8421d9bde0d6453482f5177e3ccc86d9123138a16544b9821d07f6231a10ec5c5043a04fc2a4945112b125ce2ca82f521b6448c6f78bbf14d227141ac868d12e60f242dd4973827e231ca28897301063a824b9c54912b30ddc0c18a8c8b2b0bd486d8359118e0bd41be837504a62efc1ac912314d210144e28973150637bc532813f1e66073486d83fb11822a4c2e2821d043210741e98a8f0b2a25f42e98e0312b1165635a882d0fea16549a94a9385ea0df41bb837504a629a44608def177e060c1ac9123080a27144b98a8314ca436c3048ea1010603ac1568a930d7220cc37b897d256a4d4a549cbbf027e2a3e46991d70ba64d4a546cd1f1c1236fcaa58d66950f006c4f84a6f8ba6475a536c8c10841101636c8404938b1a3417a8f33177e37bc0f68119138929a617a8def2242095c9a38a6582fe12e421985128bf317e452dc371030d28ce51989831497174c9d949a193424a9c9574a33970a2e343098b88945b16a42d38e62943f19f433d83d093f311f42a249f5807235aa4efc0bb017a18f24e0c29f05cd26c634d86d11c7221124d0cb9f25362e6a4b3c8391c460dd2453c967114d266e15b951087ef0f1c1fb8d109317189c0144983aaea2e7214dc237053608ca4a8c99f133626844cb494d929a253c4a58fb112a125ce9a18bff070225820adc15b17ed25be2e6899e92d72a3c5ea851517c525a62c387fb28bd0e2611a83891a75259e4638ab314ca0e04592451f8a8e15920adc15b0ba2174c5f644ab8a3e12aa3fdcea10b890d661ac8dc90ff5251eabc8a4a9237031446083ff08411fee1ac87fb177d243603a94008ff754940f681df121a4d1c70287fa8bf3161c2fc490daa4a079c0ef806503da03fc12b9347086628b2483c083046923d61fd83c527e1152e2a58fc12b01234e6948e13029a371a359c4a1213d147e359851f0b9a2d1c5b7451f974a2f6428f8bba8d67234c2e686b291a72e945f348b7979a2fac5ef851f17850c6e8bd808700960c6a453c95d16422c5c5928fb1162121362c386811b7a21923f6c46f093d1e5e2bd85fd1add1bce2c086f28ecf17ec33446f39c76271401846ed82da479a277c95d15ed0ceea9b833a893713bc24d462d9cb605446d8461f92ba25a230ec61d0b5216ac758461d9caa169c73046119a1e45f2307d5d50be50cae455832a8b6315d478e95d50b0e3cc22bac8650be515ce0658f8884bf38b46ae825f1c91158613493ac8a032bf457d8aff161513be92884ee895f11bc2b244ab895612ba277d2a9164513ae4018566895f2ebc5f48529179512ae5d38bc11795129e7588e610b563b1224dd24f163d1016351835f0d7d100e35681371d350ee63cb86b6874315c430c933b098a16c2193c17f145a4b2c70241a1a28e36d46824043a6123f5c99d401b8036010c53b401b80860c9c0d0801b26ba14dc85494ad0ac615949d486c70b350dfe29b90a909660dfa11dc1cd04cd068600d8327104a01640218327003629640d08a6d14f226ac34982b7123637d20d0c68b24462a0c53e86b7106620ac37b8f0514f20436306823b274d006e00d810d23f60682086c3270086) (ReplayFast.packedGroup 6 0x134a104c91920710306060820924b60c5c060835684130d3c35880c121321b8c92d8da904ad04ce1998236818304cc10480c1095e496c19582fb0bea0c6ca63868b1baa00ac0bd8f6f29660e241fe94271c21082609994c707b6496c19584af062a0f7c1288d01106a3a2c20c85630a3a0822128d55b026508269aa93572576475a099c3db24b60304257834f06560c5435882090266094417d868b0d5a167c340918b02f6340403e84230e5a0f441068230826746b40998e7b0a3a1adc2b188330902123c37b940926aa4d5c8eb86130c9508261ed925b01820d3c18a86b109de0824128d1d51d724d0ca8b93f912c1082625783df06560bec92d868b0d5a08243408d0102f6462a104c32b0d5a12bc1ef83dd05f61a2c67f8f6f126e082436381cb04a24602277c4af07be0d3c1ed832b062a041c68091ad02661474a948564826739ec35b882d10563c14099935526ae4ac48eb41338ed20bec8f6817f06fa0dec0c392250472024456789e321ba2e7a084cd010b39030625783db24b60d3c19583150182531c1ed925b06560bec1a78315095e03042fa8dd500560e241be84ee820f0bec0bd81150266041c08440c185f61aec41986f70b7247b41be83951182158c28e92990181025e0678096895f496c257832b05f617d418a85eb1cf61adc4158f05105a201c9ab935511364e8c57145f582fe54741bd95e10496159ca0c8e048bd70cac35683db24b60c5417d84af0c0a126c2f595e10d0215f46de8af515f2340404f928b272d17ae30283db24b60c543459097013e0a041568af315ea3c9c57c45b9a6aa1aec4158f05105a201c9ab93a322dd12be1ed925b069e0c545798aa715ea2be49fc89c287b7496c3008fc921310f0e2578568869f0d3c19583c3298e519c1c7838887870cac1c7925b06560d341ed43ab9182217219dc6ad06750d3e1d585b92132165492d832b062a1ac457a8af32b5a4a9457c83c3069e08844c683a729fd165642e8595247916e61d5832b062a1ac42dc95ad071e540a2dccead247a0df428e922515f10eae84c925b07560ab41958315141a2f9428292fb1d99165607487ec8acf144c9dd850e85fb0bf471843aba4b616e484c8567062a16541d5837d17ca141494a8ecc8b2b16542dcc34d0655165611b94a3009e168a2b3c32b069a06c2277d1d726aa3dcc9ab43c3ab5a4a941a7920e86570cac1e18f08899f08e48b543c38656496c00d86e1104a0c5453c8a7d29fe29da1c4c3df07ba2472195c32b268e0e2492d801b0c0a4a740bf84cf2a3a5784a0c83e3078624ea1c4c32b06af496c12b432ba4b620941958695062a006c42e848123ae19441568ead06fa06ac9aa432b86ae209418a925b00361b8491e8537200247541958eb886af0d5c302868b239e39dc00d4357a4b6006c3708825062a1a5435a804309de475c1c4882d0efe3d540859355030a53fc1ab438994720e24a7f88d889df496c277801a8a97473c0bf8a65283227f2277c25702fe061c9658fab10b9133e41a817f2a3a57841ef83dd11da0f2e47b956087132914a7f8a4686bf53fc512435b88e21c721acc37d23310d06afa82cb0cc503065cd8acf01822e7a195d4ff12c10c5692d805885ef17ec4c542f39a02387a0f7c519139d047608e835b220e0ec483e818a83bf180c17b413f8d0217c208cd07900b1010e195811900860cac17a91211e66077c09f832b008613bc4f841eda71a38d208fc6a71c5d0466a08811881ff17cc2fa85870869010e0218b67023d01fe01880ff01f2138a021c04303de511402181ef06b2496c00d404386560c54021807f0232068e35582112a15010e021811f0656068c18a86ad26f60e5412b86dd121215a2021c1a3023e0bcc1958f3303be2efc79d80fb03da073418a80750d620d2412b835f0dba0e5448483191cf60d049a98e7b0d6a20b441588071e0a0d045c28b8d00862e1a1a0c6b5105a1fd47889129171d0cee19d837683470cac08f83890a960d04a0b80750d62068c195811f0712152c1a08bbf282e0c542fd80750d62133c0ef85fb044e0f2c36690051a1a161c2f886290cb238d21e5c2270bf60d6420f8423204254d41e5908f0be10d060f681df05e61a343568d030682161c09c88fc8a970e2410c811f041a505c0f681df062a17ec03a82f306561ac43468bbf0a96340c43280fb06f617ac331853d1099152e0d184cf9ff6133a1b0cd870be50d764328f0d00610c5608f82f306561a3418a86ab042201fc2c090b106920d8483b4315823e0d64195835d282e159c2ca82f3062a07342a5903326a63f049ab45679d22159a2cac35d023e0bcc19583590d1a3ccc0e681df03da505c2b38d030b0e37ba2b3c6b112c208149a195171d72266c32a44ef94ca37ba1c4d445023d0d7e1798b15041a0d0a021ce0500850d7608f832b00ea3b021a3c61328150cfe54a85d115210cae1a3811e86374b8c28b84c28623053c1cf42418c4e08762c093ea823f0d6417a945b06b2047c00d8240823f0d64346811f0bf643f4317411f823e0d6410e420b963a2b942148b04823f214c1ac811906be047c17a801b28b627c208fc3591f36047c1ac820a848304641af89f0823f047c120835902320d7c18d831126a90c6eabc898286234efc35b88370f4620ac78291d726ba4d6499e922b056e0cfc4e8424185ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec19d83f6928f01643c749438c121d82486c12929423d32484c37906ee17a4ace46bf8d461afa191c69b064651547ae462f8c3218ba483c1cd132123f6470899091f307ac06048e380ea4d9a327c64f0882177a470c1cd0181043e34d810f0645236602c8f26899b13142668dda91a71adc4248691163123460fa81e30061231e143922e914f062c0c380fb101d228674391c2854703ac00d4053916e03ac4b5404d8546222c026805b1132547c151805287b712441ed449980863dc2151c68b0c0243f444c81c104ae41e41518499092223541c442a39132095c83c81c10712095c44c81c105460dc4450907911da15ec300868b222e438c0c295fd287e20e46c383a50672241a450c66320fa061a44cc8a10dba38dc44c48a1a132014a44dc1891115226619a888a80a7222c0298057220a4d1a445c1c1008607e2430c1d30086282a429c4010d5233ca426c0590d6d09de7d682770abd20562268f212045202e22b843f10151fee01b90c08fdf00ec0388f5101a237e23f6ccfb1b021fb4752815519f91fb66c08cf519ed1ddea2d8546845b1644116463d88e218f21a8c34d1b920d341a884ed121a3b023b3c8030b951d8e72a84651cb91d8603a878e8dbf14747a046ad8d5a1b7a396c69719dd1c762388d108dfb17f48e746f38a7a0f6a32fc6a70d7e1b1c8e192190af21a2410891f521620efc848459b8b36167402d8d028b6352542d843db8bf6361c32f436185f60b5c3018f8721e6093c04e86f306c10b5617d90d721e60e5437983db05aa2182379c58702f621946fd809f2bcd1b7e17f94ae8877476421d46af94ae17345294665902a502a328c2fb21ad18aea0894008bf33dc40e981ee8b2b277c4e042f185e200c22c8c05703f115ae3478ad08a4311f433144f1849a057a1fbc38f24bd0cce0be8332876305ec1bd40eb808603aa0afd2ef111103ae1d880eb02be162c1d886e11cce25721d8c0eb00b20ec41fb94cd0cca361a1d8c0eb00b2173c1fb86df289617ec17091030bea1d9c31595810a7a0ec21fbc0eb0ba62f921d8c9c714c24c84510435982f60cce08a8184861b0fec1fb42c981f250a215fc363076106ae22290c681d706ac766884910561e1c41986f7105a1a3c2ca82d30d6203ac0d5858b0bf20afc16484f112ba0ccc186896d090a400caf293950c120d62186c08527be042c32881cd06190d662768979043a25ea199cda114f20d8c04282eb07520d64a6942c996fe2cac424882d0fea0ccc5be85ff0592093c0e6941b24fa2dec1e8cea129b90cce42488330dee20b4403868f2a250afe2fc884910563c1441687f50b2a0b4c12c80eb03560e64199836307520df4912878f0a3a18243578fc30a421bcc15f851907a2491428243d1839a07a42c880690ad6436459f4333909220ac782825901d60e6435786fd0a320afc1e8837d244a1e3c946851d0a42182459894dd06662cf21e8c84910563c1438e8b2916620f4490442bf909220ac78288330dee20b4403868f1e4e3c4486987db039e0afc05287608e3b05fc445946106f2509c34294f5178e43b237ec0eb17c91bce5b2917116e51abe424882b0f0e3c1441687f50d1e09641cc8a7105d6490c5bf86f30bfe0b2412786af05a307341be82d10b211bce424882b1e0a20cc37b88f9057e2df2357c849105a1fd42ff82c9049e53240e6941b24fa3a845bd45f983563dc22cac1ab0de500760bf90ed25960072199c17f1eed0cae357891c835703ac0d582d31d5a0df46c88391247a1474912832b022e4d52195c5ff284a093c33a941b07b50bbe7ec8fb903090b6e24f885c835706ac0ae849306660b6c1d68ead04560b7c166908d02fe05ec46089af21fe11e420e937d05dd0b6e1be8391065648920d5c0eb0b2a3ab41be81ab066503ae2fc80eb0c060b6ca6686090dfa1e3c1be94fc8dfb29f434a8b9b299e5592332c603049e506a2fcc0eb05b61b7c2fc86fd0ece1994a6646fd8c060b6c36f824f283651b22fcd44b0c060b6c36f8ead244619d492985f9253a027441345f98bf20312075c0eb21f21bce7b8956303df07bc4eb40eb81d6095c57c82e1201103ae2fd86df05c203ac88186690ccb18ac29e4333866628fa075c2e115f219942fd86df01d64d1a332cead136e17ec87e86751d5a17cc332837121191ace76485af1cc9187e0e6861e8d5f09544a1465185a62ab2319c8e311c21c82318c24f29ba18cc970462fa252381c3f946299e0a1e1c375461fa1ae3d94922461186fa0ab49ad460f9422558c4dc45f98bf60a8c1b0433f80ea0cfa2fac5fb1f1917ae108946289270d8c042925482bf1b8417080590ece124c2fd91030c56057a2c2c69f11a1094636e825085fb161417e45b98086556207bc05f01ed13be06c8f1e89a70edc3bb44af817a374a23bc0ed1f990b262ff92452bce4a7404f82c912223e14341886502f643ca1efc69514f90b2644c94c908ee0b221edc5ff049e4364750860e87a31824a64434f8c1a3c1a199d56313c50cae46088a086373b641f740eb82fe4c0c365851d0cf243bc9124081892e02040754317a59623da177d23d031627cc8524251892a3d1a060c0c12bae08de19580c10d564f942bc834f24b608dc9f682112742171c8a18415138208c211bd25b0656030435593e5069e08449f693a105de469c8a183e31382) (ReplayFast.packedGroup 6 0x11dc3c043578302057c035818906660adc5f295430302057c03581711e12062419982b717ca180415686d70cc218240218f71039a3d5c7664189a68e060412c837d04ae05fc532925b03120caa199c0431ee2057c03581711e12060412c904f039a0d5a0fac69f0702184c9ce417182e201d4315417180863dc40af806b268e06040b89401263a2f9415b81f52afa135c3cd8fd5073907d60c0815f00d6010c7b8817128024c745f282b706aa09647468ecd0cbe4d242ca8b3a82e34d1c0c082590d62558c297957d105a08dc3bf81cd1555057e1c780431ee210ac9a3818104b207d40758f092afa08dc0f081f1039a264402c81711c0a17f40af93d72aae24dc199817d0a8a214c0c2442b83ea06047f7957d01d601d4ab1849883eb12640c0825903ea500488f85fd04ad07d6abe81f5223e50020fad4010302074c9a381ef0bf62f940bf890906fa3b347d891b3269107be5318181830207bc76681f526ea2f94af985050db636a4abe856f236620fc1b282d326920df42e6862f0e5a07340fd822e83eb50049a384f501d63c24abe80c1008639dc0e68f7100b226420c0c18103de07d4a009347085614bc4158f0523da0bcc766837d0a0a1a3c912911b0a3a2f94876843d24e514bea0088491d9910ae9a38181280207bc00d82f382fe554a125c043146907d6a0081f511f255f20fac0590b9e174c9a48be527ae189c77482d704922a020f4c075244906060f7934712ce06020f1c1e303ea0bca0eec17f05f639dc1bd88352a3a092c17981f5283257820c0cbe503ba14140c093490ae2504478480431ee20bac7668835134213ec9eb8dd52afa156c2e6851d03d21fe43fe88010dee56dc91685850bbe10acadf864d0c1611647db87c10a9a036c297863283d31a6c3e984a521d90606aeb81dd282206040f444f18b86171c23d927e830305fc7c082390a3a1414abe8be51e12060476641e98d460774a08817f24e20de4a8e91730a8a4edc972901683bb50442ff8e7703d21a8c2c08e9f03ba093c2f985f71072150c1bc41dd83ba3a5427841e992d225ac27881dd83d207740af44f18bfe0a04805809f09e125ae02182ad12d61294abe8be51e123dc476693490d360bac309856d0b9a41a24b5c50d08623a524b4c51d0ab755f45f28f091d9a4d242e68ee12562210c42587f50f4648342258b2b156e156c8db4967a6ea07ba4b1c1cd06291b3e7ed86ce887b10f493846fd8d161bf24acc34d224d1a6634c860d2721254634f86971545207e9558a248f73010c51c46af80aa3c5c20c876f022a0f84680955c87e30124849855e832f11bc06241758d5e29320b4c6b100ea03ac1b540a7811a41fa03dc36305be0b8403d846f119a0eb4250407b80f605a41b182df059a0b846858e0f010a2bd4709864302ea385203dc16906c6029c03d89631a4101ee053807b011e0d8c16f82cd05c20214110822715ea065c89685a502620fc474c8eab1caa38f40c8845701b24f62098d24d0261065e1b18963032d0fc623c80c4832f3aac75786431d61029e03d816906c60b7c16682e1077605d405380b387da02cc11082270c3a390c72f881f1d8902ce69585a71a51029e17082cd05be0d8c03d817507da05a40a283992a921edc3dc874b1efa029c0cb855d1a4e157411082270165065e6928ebd0442089c72c91eb1c7d05d68968ea11be501ee03d895106c6258c754407b82d225440ba8399028a029c3a687cf0e921ed41b182d31a463acc042807b0442036422c84871d6e395c2d5900d07e235a41d983e282eb25441b1817482d325441b18145073225647f087050e96065c053816902eb3acc2ae8eb482d305141b189591fc21c143a58399032e029c2a481a7031a1c0438686ff0f4a1ec40b4817529da12fc2a084fb0a3248420bac06d06c6259c1c7817492cf136c755806d22c615746bc94851bd9065e1b189511c1a065c4b3847d135d259e1b18e14832f0d8c4ac81971c16258e23c89ae832f05147f086ff0f620d8c1dd913f1c2505d68358aa882d301b41b182d305be05a408d817501a2032406a80a11aa905d61b1806d02d225440a282df1fc21bfc38087b10e1a065c4b18175030626bc467896908f238344b391631c1d259e6a883bb227e355a0bac963028a3f84380870d0dfe25444b3897312f205d44b549799bc6458c6a341758e7605d24b9c3631c19259e1b1806d02d2046c16982df0141258e0a28fe10e0a1d2c1b18399034e34f40c68d9b028a3f84382874b073234f40cb87010e1a1bfc3d8836300da05a44a882df030626bc46784791b82258c6a28d41077644fc6a14963806a02542218dc2832f05147f087050e961c0438686ff0f620d8c036816912a20b7c1668399018a11e423e8963032e060c4b38d3d032234fc6e591631b99259e4b489670336368c4b5cda522c634d24b3ce191c2e0eec89f8e1c92c70d8c16682df018a11f423c8455028a3f84382874b0e021c3437f87a50f6201b40b4805d12a20e640d38963030625a44b38e191c2e386c6a790c507765524221861b8c3610b24b4ce251ab200d48b08e2692cf017414b8d39218a354a4b1c36305be01b40b4811b05a650824acc0d101aa383a4a8c475135d0fd683883f51d4e16bc729494d9a123ce21fbcb5516ae4ac45ac438f89ea23c43709346809b0134768433b871e)) (q (ReplayFast.packedGroup 6 0xc6c728819b1bee15747f942f9830201dc72983571cb2031c06f82f91aba37dc72a84db1cb636c42ae84090e221d2ca4f4181830237dc17c8e5509b60dbe72d814f1b610be603b8e5301be357402083571cb2113425f92350f661c3424c4181897e01dc72983571cb234540c08e5500760be20c0c4db0c5901de1ab8e5900ee02d422c8e5509b6396c1b78d150c5a06021b7c3bf012e013c47b4181830237da19bc3731c91060668a83571cb2040e2ae818101033f8c68a40779cb601dc0818d15010205646fb4103812e19fc342804f020613941df88f68207037c6ae804f097e025c33f868506ae396419b810309b6432472a81611b1600f48618e57078223da040c077097e025c1ab8e591a2a37dc1b78db109b639548f9874b209a0634040436f9bee0c6c79a87051fc50c6e25f8097091202061b78de480ef37dc728842d1a2a039402783a91cb610b468a80e51c9a0e6c144819100ee357404484bf012e0d5c72c855d010205140aa814f1b1636c426d901b1caa240403183b3063502060448573117622c40408850885b064403b8d5d06ae396401a8e5b0aba10aeae281818e0a1d2c7f9407786ae396406f80e11a2a39346fb839b032201dc72d4097812e05c60b88d5c812f025c6fb413d86ae113c72c4097827a345401a8e5b012e0d5c72c855d2b8a056438087050e1a1d2c2928de50856394c21e8443030110ae09e8d151cb600d4ae287010e1a10261ab90531cb104f606f8d5d06ae396409e8e53089a396c6fb855d01ca393406390530e2a1f3c215848c827b04f472a80e51c9a025c1ab8e59017a32241df841523ca102426a8e5f0b7619243318af4827b037c6ae80891bee03947268e5b012e0d5c72c80c7191210b4729804f09ea110c72b83c129124eecaa695c909f637940c6850529d205e46c580ed01ea219c6d884dd02c204f2282c45900c615743a187410e761f3c05b874524960acc0d644f586ae396422c8df701be357472d85930f921f1c3da870d2476362c24c800907de13be25f84c91b620584013449981be357421ec0c7012910b66fb80df1aba0d5c72c80c7089a01042c9915d0f8d0db66f28181a43a395a04bc3571cb2397404b85511cb5025e72e80971caa05c46ae8df70112018c1ab8e5908b6031c0c9818109de1c6c1b68d1501ca3934215c6491cbd06060c083571cb2116c2158d1501ca393414482851ca2392421e87c70f7e1c342168e570776110c8af83711bc910b61ab8e59018e02ec2f6842d246638b486a8259013110b622692490782394a215c3571cb2116c063836d0f92113c243436d806a1c0c1b6418180c60d5c72c845b018e39842158e4d01ca37dc68a81811cae0eec22184871f461f243e384990f7e186a0c0ce61085639340728d151bee018c1ab8e59085a13d439a87c90f8a1c0c24c87e32352188c29a81451026054c25f818089eb10ac7268df70326039468a83571cb2116c06380bd0c2a185c40a8e5309321f9c29984fb23bd12663da87031f964c2c8d484bf1b6205140a98180885b345401a8df701120d5c72c86f50dfe0db2215c08900c60d5c72c828b0c8e13bc6fb440b898a396a0b8c0e101be08d204bce5d012e05c472b83c708163574070842a8817397404b81711cae0f1c2058d1501ca10ae726828b050a10ac730440b9bee102c382874b29ce396a205c40b1bed05c61ab8e5908b610b43e487c70e061c340b88e4d01c203946ae8df71a2a102e01a836dab8a396a0b8c3571cb23224144828b050a39447308e4906da357422192331c5a07048298e5300b63b6c68a840b02e237da205c0bd077e1054018840b1e6e16dca1f436d9c920d5c72c8c8901be34546fb92672b7239040a288131c5a362c137836c885b0d5c72c80c7090e110c6ae80e1085a393204bc3571cb2397422d80971aba037c0708e4d085a34546fb83571cb2031c11b805d0f921f1438186f5000601c221ec357085a396204bc0971bed10b6ada8e5e812f02241ab8e591cba116c05d843d097e12643d286f500ba00040078d1501ca393427a8e570886025c216825904c209742ed8e2d21aa392227ac05d1a2a020c797449986ae396406386ff0f8a121c22684431ca6395c7978e5b082a345401a948a887b39740c9808906ae396422d80c709321c5c9e287c509f6121c221843c89330d5c02e8d150106158c464447780be36c221ec4e71cad10ae9248e4886af039c07482348667415491d423782b2396a0f7c3711c9106263338e568303009c6c54171a476362a0afcc490d9501ae0af806b0302010c7b881711e1206245f282b7046e07bc02183328313060412c825702e23c240218f7102be01ac2fd818928021b5c7668333269a51ec7ab4333830209640e685f924b655f20c4c18900863dc40b88f090302558c4c8957d0483073492d418980863dc40af806b02e23c24175934709f6060412c81892afa4c3c2fc877d0efe3c143c3879b03de0ccc5f2835728021a547e0932124864d249eb8ecd04824cf41c08f5d1eae4da48db8629055e0ad40c9846911de4f121abc1ef06662f942fd9112866705c478480431ee206040af806b031255f412c85f9056e08de9a68ecc8313010c7b8815f00d605c478482eb030209640c48333056e0ad45f2860126e60d5ca008059046e41e40e68ecd213223b498f88312872) (ReplayFast.packedGroup 6 0x39440cac0d71ff906260028d8b01e2119403784c50df213ec78a8e5302f343ec1b3915a827b447428784110cfa170a081c02508e2235207ecde501e2477207ac04f082a0f8a040c025091656d43218e4d1fda3982028cf511fd2202a020c03b2b89001672d8c8900d600146ae802500a20284911806f0082394c0408e591bee060c6f2818d0a9203640d487490e063d4468a874d0f9e1ed43a2856301fa03d472a84ef246903d607a84e7090e10fc72b40fd80de010472980811cb200146ae8df7030637940c6806b0a9203640d487490e063d4468a87470e7a13ecaa7817881eb117422b8e611cae49348b492e51ca239242ed907a8103010472980051aba37dc0c18de5031a01ac2a4806f0102345406881a90e921c0c3ad4081800a3574028806b004a3224040846d082e0284911849e810339540208e53076a396c03180051aba37dc0c18de5031a022c028806b004a32240508081212609cc135855f1c5a392472e8047036e43ec3d986e9007e040a040c2590a9201bc6448e4d01ae06a43a487b50ea243ec72e82770abe38b413880471c92397c0db903c808300146ae8df7030637940c6805100d6009402080f501021abc68a40818a9201bc06881a90e921d2c38180811fbe38b2040c76f191256c413782771c9a39243b192de808300146ae8df7030637940c6806b0a9201bc72c80d903521d2438180811cb2010472a84591bee01ac2a4806f01b204f472d4041800a3574028806b004a0efc0208d15082a15a42b180870d8e479408a908907cd01060028d5d1bee060c6f2818d00d615240378e5901b24112002c06b0a92010472980051a2a37dc07e8e5902c3032403791a902c21c1472e874b2b9d03f66fb80051a2a01ac72d80c90a9201bc01291a90e021c14386874b0352539c0c88e5d1ca211bc46a88cd1c92207472640f5882611b41f29099093d00166fb80051cb201ac0208e5301ea396c2a4806f01fa395422c813d827a05e601f8db0827b063ca4f84c903861d1207ec41522f100160208e53083200148bc8e54800b010472980fd1b6201bc035854901ea10646fb949f0e921cc43a2818f00be00946e48e5b011213240978005215e0964a5b83e10782209472b849f08be030c238871705ce39841458e4c8083010407ac0cb1bed010672d80f51b6201040bc8de500d6152403791a90e0a1d2c2928df6808303d46d883d300d615240378025191237dc09e8e55008211342238e591cae34b401f8d15266646a472e86ff0e0a157c28587b10e961bc40d482530bce02d49b583f5097e41aa020c04100de0b0c0bcc03f1a2904f66fb804100d615240378025027a025438587110f4a1d2c0d480b50326064472e8e5108f2199c46a88cf1cae46d4ae0413d889a111c72c813d1cad03d6020806b0a9201bc17c84c9098e395472e80f51bee527c3a3870d012a111c0c440f59bca03d40ca804108a20254385873b02f213ec27385031cad0be60358dc9008201bc18d87b70e220be482980951caa39642238e5709ce13ec09e8de5032a3f7209ed2e508da01ac0128c890cce39746fb95f1266604f424f431b80d61524037874b293e37da17cc3b50082152403794ef07e60fbca768e590b4a02d42338e571cc237dc8578259211e393412e863f1c910b0e8d480c9210d08de04284ec83871ec47cb83ef002e04ba0b0c0d900de46a438087050e1a1d2c8b1852506d900fe07c804b02c200fa0d6c2eb0b923d520b8c06f1ea21c243e787050faa13cc40584bf02e1066e2ae8df683030604ac389968303173c4b741719e5e395a09ec4171a2903f60b08f1680df01bc6fb40e184b209741308e49113238b2063cda11739026606795a5012901be037836e812f113432940779cc2571c72b406f80de362c0aa8e5a80df08dc68a814501f2010c407403f80860482012c171004a39746fb83571cb2155422d80c7011204f424387c70f8a1f2c386874b0b1e0254000803f006a1bd47168d15044e39341578098804b03f4729809700ee37dc0e183571cb2031c01280e501be39346ae844d20a61c4438a874b0f9e3ffc73081311ca20e6c0d6855d1cb500960128de501fa394c04b80771bee070c1ab8e59018e34540cd87ef0076422c37f870500de357439d874b01c206a47268549073614fc72884fb0fae05e4081c0f51b61009607e8e5306ae39640128d150336422c0b8402581fa394c04b80771bee070c341867f06ae39640638c8901ca037c7268d5d0082113482981810e221c4c38a874b0ef21f3c7ff8e61026239441cd8289035a069c16181450906009423b875281fb396c18d81031a2a037c6ae809700ee37dc0e183571cb241343a687cf05f203f41df83c11caa395c221859285f30d5c72c831b1bee025c03b81c3209a1d1c386855d0206345406f8d5d01ca393406390af012a0be422183c11cad070e0c8818f1ca21f5c6d840fd81be357404b867f0d0a322401f803d1c5a362c07e81c2863737dc03b80970d0619fc6448145029e00946d841039bee0d5c72c806d03360c6c6d8818f0206396a18dc09700ee1f5c728842d1bed0be604b82611c5a016c47b419b9a2a01dc04b86830cfe32240a280250c59060604b86830cfe1a14644825d066d01de1ab8e59097e01dc729818105f234547a886ff0e0a1ec47cb874b246a395426d8e5b1b62))) (q (q (ReplayFast.packedGroup 6 0x1dbc467819704b246d4141823e80a3396c72e80331cae00146c5806f004a396400b855d1aba233c73080811a2a00dc02895c51926394c37f864700aa1d7c72680a104d641f412c8e491c5a06dc7d340819cb639640128e5d002e35744678e6101b215740408e550066395c1dd8e5f0c8644fc3da87c92495020601288cf1cc200cc72b84790102031446a8283053a392472688630c8e1f3426987e91ca618941df841520cd021e82b816c810300cc012924d11aa46d2033c26b1c9100ce0438d5d0102012404b803301ea394a019c097078e11cc04c8de5006639740cc80051b1603c4037915b00ce1c9204bc0331cba396c72a80051b1602646f280f1010e357403781790212394a040c0331cba02646f280871aba396c21280251912345404080d501a63964726846b012e39540c4865b297900ce06780a90a1202640438d5d000a362c0128033008a394c85293bb1276554a067c0051b1602646f280f100de48e405484fb000a362c04c81771bc902a623a8025178e10e42ed80051b16021c6ae847523be394c0228bbf01323794078806f004a0a0c1298e4902261c943af907b01c208fc72881b3036e09644678e2d291e49e204cc0cf1cb2396c04c8e5d08ea142c8ef8e53000a362c03780a91b6203bc8ad87250f6253bc13940e18bb60a0c12982431c9102a604c8e5d08ea021c6ae8005004a040405490a7290a0bec70883428153021c6ae80491cb6033c72c80991cba37dc2ae850b020211d4037900d2a36199c21c83b31caa22cc05484bf080902660678e59010e357472d8425000a362c037855101aa37dc0c9811101b206a43a487310f7a44ac6d8810101320094062813d086d035668a80d50101033e0128d2d01c2322401280871aba033c72e846b1cb610949778df70326044421b813d1a2a0344040413d8bb60a0c024900d0062096412481b31b3a392411e941d038504462a9806f07660f1c72a84c5015103866448025010e35740678e5d08d6396c03784e7086a39541d986e51bed033e28595c90de2008c2c380a10bfe43642af8fba812f00946448097082e345406990a31c99025e1e3847307aa127436e92030d95020672d8e57000a362c68a803700de025c72c855100e21bfc38287b10faa02640408e5321f6395421181708133154472b806f08e6395426284f28103396c04b8e590aa2345422d806f000a362c01b80710e121f3c24386ff1f2e44ac6d887050faa324c320805d004a0314141883b1bca040404083e127ba05846868e550182131427b40819a2a396c72c80051b1601bc01b80710e121f3c2a8845b0842020472f4097812e396c002806f1bee05cc2a98974812f1524235851d1cb600146c58d15006e01bc01280710dfe1c143d88f970fc61f548958db1012e394c87d84f309f2395425f92e509ce0f1ca9a8e5f0b0201d489e8ea10279025e2a4846b1cb634541e093a9012e125490191c10af60f8204bcf1509f614740028d8b006e01bc01283071cbe104c72a8763098a1c9c2988e61033e3f4c7284087812201de002818a80db005c0028d8b007a01b468a8419044e393403b8e610516191406680e115e901de00b847100da34541138419004a127400b84711c9a00940628549054a0aac7248e5104ba19c46fb406d802e00146c5803d00de01b48d488050dfe1c0412c87910f623dfc7de8e4d00ee37940788111060a0714a158d090b32009404b8561053234b42f840779c9a016c03b80871cc2025c1f28e55227e0ecca9840979cc2165ca4793a91cae025c72a8413077e11b49e08f18812f0eec89f4087804a11c44c740779c9a096402d81cd000a362c0378239111615840e08371053216642cb8e51118a397403b811104c61dac172930d071a3424730407781da246468485f0802f005c68a8097000a362c04c80f11bca396401e806f0586110c72b83c12b9239741ab8df6802f005c0028d8b013203bc6d880f11bca03b40438e591cbe01bc1138e4d0c922bd4042953702761b0403a899e802f00146c5809901de36c407680871cb202440128e2d0466005c12c825f04c2393414c82e7073201dc042833b027501de72f80051b1601bc72d8df70aba2bd46e28643088601da00bce5f046638b40028d8b013203c46f280ef1b62005400b8097010e3964067803d00de024c38787b50ea21ef40ec831b1cb62bd42e9819b09f10c6e20a80851caa54dc25f80be82c32bd488883e11e5e121402d84bf018213da07ac4152221026672c844f1cb2033c0028d8b007a01bc82d40979cb2394c03780051b16414c3878729019e456c00b8096810f396406780051b1600f403780871ca6414c04b870f002e455a043c6411cb200146c5803d010e395c22184570131021e19b83bf1cb6190472c80051b1600f403780871cba154422d8c9301ea3452043c3371cb6396400280251bee15740b08d15009e1054043831b02d90cde72d86411cb200146c5803d1caa116404c84431cae0f046fb8459000a362c01e80990886395c067806f0aba492c3e5874b035214940c983368213009402a83c107d242941b683670c0a4bbc468810886db0094852805507820fa473b93fc86cf39dc9c443578aaa058219bcde52b92397218dc4db1e5d0be60028d8b29861cbc3868449247509de0028e411b1509ce2738e54838701bc14f82ab1c9a) (ReplayFast.packedGroup 6 0x5d655982b7139505cea08806b15ee03040f581f103c203040e6857b0d160bec681882515ea01d45748693071e270c0808aa682e30c549ad413ba8ce04ea0b6c075109105860f59542827b09a4330835b0cd104ee2bd95d923ee3432089d407299a11c468941118ae2466a084c69124c1040e34f861307021992080c6b7105a20cc3b486f701fb3bd4427940a81eb56dc3fa88170fe63c14309928d0fba4ac491595010c9903c630985d1272d038684880c0815302a44da40d99322254a06ad14b00d5033e42e923d09021b7a05fc82500d502ee1c780ea816b52442ce4025863a34a46b88e7d004a0012059c6970d3a2f0a058c6cb0cf20dd2054c861152d029e0bf860d0fb6134411c842524d902660cf838a8083061c96580e30081025e34591be8127091c1c88378810f01648ba407794fe01aa037c691077216ca036c02f004607e2033ca4902e9013e069914100723de2022c381273900ce2768ce4804b40b476d40178d222542005c0bb053e2e02002cdf7004a005c6ae80451ca60154002800b208e39540198e5707761ed40128e5900ee02fa005c025001639642aa80d9032601bc3a481a8808b00940058e590aaa00cc72b8461032601bc21f80d9090e41043e540058016009472c855501b200cc72b8461000a362c0278e53008a0edc21f90e6809f013c72a8025001639642aa8193000a362c20a8e5b00a23452027c025001639640c980331cae01bc1dd8e5b098a02fc3db874b209901066cf8faa804b396c0278e530066395c1db80051b16002c0438de5012e023c230819300ce010468a806d0126002c72d85530a3a00cc037802515d2257c3728aed251239548c78dc90aca2bdc00d86dd0f2e257204bc0331cae023c0278e53001611840c98067008234541db806f082e1b9472a4093991212fc262913d1caa11b4828840f07920bec8a3408781e2141cafd873f29d101de205800a80cf019c141800b00ee102c72a4077804a11b40624067800a362c03380f100ee3792040c5490351019e0338db101023934141804f1ca6002c0028d8b00de200c72a81791cb502060128289051639447e98e6080cf02c40198e57009e394c1db80051b1601140058193011e01bc07794c32096020468a82f91aba019c0438e4c80cf01241138e2d036e019a043c289050a0a2c7288e4902063982040cf350e0a09da03bc025050603142388e61052e0a440f78e50809f396c0058193000a362c037855300a2345402784191e2e05b403b81a901963574812876f010204040c240778016064c0198e57000a362c3a3873d01fa01dc0028d8b0016064c2a980511a2a10643b7804f204a3c5c0b68101010300cc72f822f1a123a54849826b08da15d48da937f0c3a2c4a028c0370855002e0198e570016118c7308e5b000a362c0288d15006e5714382874b016a115401281c30189014672e80331cae002c22f8e5508ae3964002841700a2394c03684db20be4144792802d1cbe2bdc03a814280db00146c580331cae01bc6d8816d01de479c0498d5c80a3021c78b400b80da39840288e510322396c72e80331cae023c0028d8b004a002c68a803701a2025c067400b80da39840288e511cba0094054800b0102025e711828e801739740198e57000a002c0318e550132396400b8d5d014e394c21f80968133018c04c8e548153397423e8c8901b2032c06b8e591aba393432c83f1230d02060368e6100a2394472d81910066395c04787190e1a1c5c3a280a91aba1c6c3d5806f1f16065482685491c9a396425184191cbe020472940a9832200146c5806f002e3f440ca81a704b239341cc908e80db014472881911cb639740198e57011e00146c5806f0c120a5c0368e530152357401e80cb002e033c68a8f1702da53ac72a806307763ea486280b30e8a065472640cf80ba033a054c0511ca20a5c0c88e5b0066395c04780051b1602a468a805d006e0344067c81b2b8902a60368e5300a2394414b8e5b1cba00140128c89014e395403180a91cb211bc3b784191b3e157c24e40a9832200cc72b808f00de036481f40a7882a415c376406d80a2394414b81911cb600cc72b808f00823454036800b00c6395404b843f1cb2026620b88be812f00cc72b83b7000a362c022806f07ae1eb439581128127111c91b406d8066395c0478e5b00a239440c88297008234541e9806d01b2032c06b8e591aba393402490931cbe02043d387b12b52395420b82271c5a168cad040818066395c1db80051b163a242c6907d1c5901b60198e57011e064414b80411a2a0edc0028d8b008a01bc38d8719218a1ca43d58faf0e8a0f5c2238d5d0092403412c819522b6393400a826b1f4e3922020c05d01a2206c02040519cb63974002802500a211bc46a8e4900da394c0408d1502e6017406880410e06233c73080a7031a063c6f28db10202384409d40819cba009404088cf1cc102060368e5d004a014423788d5119a393472482910066395c2ee86091ca6397c32280811caa105c57a91a315e50206ad485a7267d01b672e802500a211bc46a8e490066395c002806d1a2a3c5c0b694eb1caa0eec72f88cf119a39848da828d0c3a393489f8645267d01b606880051b1600dc72e802500a211bc46a8e5b2b8a1c0438680811aba024c12f806d1cbd020637f875f004a11bc46a8e490066)) (q (ReplayFast.packedGroup 6 0x22e414680eb040e012c14e84b30d520874aeb80c10af207c46ff8a650725087600188a512721a54175884900b216044ae900f262e08749f081230a3a18240fd952c853b000c45c828d01d6081c025829d122e3c0c42f849312b90a7645c828d0096000c345806b239e2a0c2fe8059010e1ad2139c1ef0ed6099a103c273040e22e2139c8b91fde000c45c80eb15de08ee87c806a809722e4025823b04e60a5e00188ff040e03aa139c003017624d211dc043105a1dfc1c78fef0006225414e88a8809722e4146882d0476012c00180eb10563c1414b88a5125e24e434a824f053e0df413989290a32239214fc6d1251a1824ab38902853b23849864297800623e411d404b800603ac403808f011a178c49c8da90dc2012a11dc00301d620b4403808f011a08ec2f18939000603040e68807011a023c2f188870ed20a46044808d04cd08ee00180eb047621fc931868b10e214648e7887a84770a44021823a8523000c075882d0ed202240468267039a0a4414b8769011a022413381cd000603ac3bf80c1114a261c7aa42978006030448f42918006145c06088e48477000c075882d0ed20224046889104760a3e0608002851b0e3c45c42838006023c04690d102d909e6021886884e3022404693ce84db1db49864121a2e603fa051c0431119014602188968007243c001806a809724b428c88e8805f027404f82f302f6093c92283d1005e21942d8400381460044055808b011e02342a486d900064dd4967826d04e204846f381831b1e38040258e830ad2055402881a91a361d2420c87292bf63a02090d53b0db20484a9d92cf04e24dd4a62850b011a022c53f8635134237a2136d53b04da35240bf8d610db20482136c089011e09e43f292cf04da359412c854906e235d43388d5284f3061ca9d86d902fe04867f892f68007010c001404b8db254e41e18fa0800754e496788c3092e1b642a48565211a09e407d81830006012c79181670241000e0018667243a107a001c0030156023c0448d7b1aa610ac67842798db2159424b908d118212540518011011e02340c5900d0ede3eb47d593ef0046181cae482531b1e346c19e8e8284ef145c4794273a84a19e486b424d811e02246bb8d5e83cf010c50841a185ea079a017c02f0bfe1624126819483370f2c01841958be6520c2fb4191882a541a08ec6851d39043662086ca820f296c13c40cf808628ea043c06b00b20684424882b1e0a20cc37b8087039a06445b1810d16ca43e4574408780d601640d0884910563c1441986f7105a1dfc3fa80cf010e041c08e8349032a46740868aef21f22e2208ec05900360a8c53986e1023a264451a4191810e01ac0c89001003506460358059034221244158f0510661ff4043819b04ee0644141827315e90a0e0d0806b020e016436e85650a3a3f54912427795e643e45cb419b80d601640d0884910563c1441986f7019e021c320810d170e2bcc0cd89a1171e15b413b41a1819e021c0358059171a2be45b482a321f21a4c5cf8b9b166e1adc2b7882d253e06240e6819b1729033e043810700b22edc06081cd019e28fc4c88a7d02fe0bec0c3837b04de3cea067c0c1039a01ac0438bb7104a041c02c8849105a1dfc0ca80cf155628ea0cacaab1471033e0358059109220ac78288330dee0432043c06b020e01648ea84c312c21a3c424882b1e0a021c10288251d72183488d80cf06fa47b400d408780d601644b0884910661bdc41688070d1e1ac468791d50ade021c1e9844508960d3c268841b0c12125499a842304563aea083c06b00b20a0c1468b7725c640c45b886b7105a20cc3bf88070dee0a3c971834915d64d4c06091d7268a1a2c0e6830905d22ca4305810726ae0cd40d086ab032a12f2147c05900361b8408e935301824d744839344851b0a0c8b6851700d601649a9828d104a1a4c59986b710563c1434c9354850745bc2b7806b00b20a3434986b7010e20b4419882b100e1bdc782828326a90a368568b5a85070a0c8eb90310a2e43e457042838d320d3c59442778d2605b49478833098a4cc2139c19b172109ae54d85d3067d09a613585d304d22a6a135c26b067e04a45d9426b8b9e174419f826982522ee212fc9832af255fa0c0c1811332264c2e98b9284bb05fc9364249808628da11fc04306d508f6336822f80ea1ada113c69503df0b94417930d12c61ada0eec54900d50716306941305d61a6c421877f100e20847aa85df077a03cc81b41c38d2a4fa20ddc5db11b106de4509218834f174c325419b86a617aa0ccc2ff202102ce34880b2832b160c47a41918d2e0e820c4c5cd29ad05e67da8b8a82ef161c186412b8d4204aa0bac769291e08e477a41718d2a4d341c081cd02e105ce52f8aef282205cc0ba868b02f22b940bb8517160a05fc2b3867d03b905de57282fb27ba05da0bcc2fb018223e40bc417595de297c0b982fb02ea167caae817983c2210444f417582e6504417d857f213205d406091f915ca05de28b8841160905d62bc81730c6a126c2be867b28220bec34581eb03e205d40bb8ec51d1e01d410c803117261ab47ca84a682ef0d34112821b1d2e01d40188b2515662e4c34b8e4f273a3bcc20641758c6a126c57a8177069a08a410d817500ea234c76b8d331cf220b401d90b9050e1dfc37f81bb2ba105de762913100ea) (q (ReplayFast.packedGroup 6 0x1ac1bf9354812301ac03a8849012209449aa4091845e1a4403a8849163100f603a81cd038a1dac40c80fd0af61a2c0f081f1071e00f411c826304ce0244323844f012a424417d8abd231a4a3c55c851d0a52222455d4095871e073403a8ec70ad61adc416877f061e042c04a4091871e07c40f085fd039a071440c80750c961824048835d26b1024604880751d8e15ac35b882d0efe0c3c08592d6812b05ec0c2403d80ea07340e2876b103203f41c7831d291e4174304864d0c960ac415c826d21223b1c2b586b7105a1dfc184830f05da0264133844f007a02543878757040239f410d8e4a8133073403a81c50ed6206407e905d291e1824136864d05620262136c5fd257d02661c785db039a07144228075063a4244763856b0d6e20b43bf8309061e0bb408582430eca1e4c11e81a501324a3a11ec8cb26a90716172882f047a0c22001c003038909360018f8a8467000cae6421d80064f1207bc00301ed08560018f8e8427000ca02420b8006484a103c00323b50796001918283c7000c39040b7800602da0bcc0030e3505be001871e82db000c408413b80061dc2097c0031ee9023e0478cb8820b15e497292f4804b15e434586ab004a084485891f507f64242012c02500ea15e434586ab1da204bc9f6928124b60f746829323082a0414476821309e20bf2012c57925ea4e842bc868b0d560fec2df90b1004a17f484440258d5615e434593a10b7e42c41fd813b082a08ccacf907d0ac2009209dd09127d90416082943f19f205bc4bf412f8d7e1b1c90c412183a646849864109948a27bcab18bd281eb477c83c40cba1024f2a063c2b716ee37d2057c5d31ed902b606089f08157010c9a240a39b5e01aa047c2c51881023636283af2051022e7d68c30811320a4189903a8103054c06581931c821c04382870d0e960cca028c181018e560c9d98178809b0204035404b800603d2009c8b71cd62e4a008c5010a823bbc77280590415000e00180a3105a023c008804d0026022c73b88868023000c025889d014620b434a86b7009a0c540e680130022210c0458381258a182432294e3209e09e2026c0130022000c025889d014620b434a86b70ba2240c2e98843011621fca6e93111271004e008800300962274051882d0d2a1adc2e9879b056e4cf449c80030096028c3cd889d00220adc99e8089011a43743b5822700a1004644e80a3108620b43cd87890116000c02583990d62004405780ab0d2a3bfc35b804d07024b1493d86090a3a004c2d285a902120c8408c90f1291e131c77b8005047e051409787370fd646dc2a9853100d613ec78a85628027028c416804b00063bfc3cd87890116176c0098011015e02ac0568625101a1cc43ab82030642131c188812e8213000c051882d0d2a1adc3c492eb0b524f2c10e404d8006028c416804d12064bac49c8003014620b434a86b701160c5408c813b00a2221c00180a3105a1a5435b8315039a09b2026c94501161604ab78ee9110e0144138804d1271028e02180a30006023c045816d039a042492281e300960ab40908609113a0114489416d8efe05b4446930d1139078e0018695113905b6051877f000605b41178efb112d04263b480430212010c04581cd10ee22340e9925b11fd042614880a30efe000c434930d061208f443540a391b6028c3b4808b000623fc06081cd052239dc43b40a390563c143b4804b01120234084889d12264b14304812110ee499405141218116012c1cc85ff049e532417981208213022c02583990112023417d827705e629940bf88cb10ee0dec08592ad04aa0194446408b920a000c04590d31012012c1cc801b105e023e0b689128117000c02583990036023c04582fb125e1a2c02c80c1021224fc300882512561454490817f23da20d416c8deb0662078a084c003011e24bc060804b0732006c4a0816d105a1da4044808d21ba07ac440408f8006012c1cc801b00b2023c404882f02da08bc35d8691010e240c4748517124e14641bf892c811f000c025839900360424481808f05060b747ac8938811f042448181e511fe000c025839900361aac02c808f01120234345857927ca085417d820708763a146be826f21a9081e3008579016a4dc49f2868b0006012c1cc801b0d560164047808d05f60f1470f8c1103823a120f2c00300960e6400d810912060164047808d126a239c3458579018207342f2866f0a2e249417d91d1228a021c0f292b711290426047808d0ae21792025c8b90096042414b404b840e000c02588b9021224d4075816d1289042610381090006012c1268849128909360218895000601d418a88a9039a07ac13688848213042445c800307d6538447c828f04e6016403a81190bea3c5478c876f120618dc126427391720fac00188f9051e53840478089011a3eb46b190071af908760218890840f000c45c804b040e08bc075821d11fd09b6044808d04d9087645c80030096081c11780eb0d6e17444818043111a0164044808d24b60734aeb821d02e609cc437421d8096000c10386b70ba2240c10e80590d16160449b828d0d52100425b428d82120a3448a851711b90a36103804b000608bc45c8f0309262162103c0030d1e1a5445780030d22240c85988b88213081c084890a843b000c2fe884c8213000c025821d0212240a10ec0030146) (ReplayFast.packedGroup 6 0x504c1c08f570402210c42581d5039e1dfc3d195a300050806a09945521ed010609b851715d653c4a62846f02fe01020f8c381121907ae892813683cf027404f865105f638448798f8502f6219209bc043026e286a0efc087039104de57b813703be2bbc57c80591eda558c4e1868f039a2bbc151809510661bdc41688070fea016457991cb15c2544c2228af51dc6431a0efcaf7026e01ac0ef858b00b223f40b941df808628e44128af500b2077c370835e83bf010c47c89a31472209457a8a0f056e06ec51241d78c1a06da09bc06b15ee04dc0eb895d141a04dc0eb8af515ee257417d8095106e1e8c03a804315de01dc50d885b1eda187c4e141d7826e2bbc57b85fb03ae068c33c80eb1f3d075e57b813703ae0d844e141d7812a20b403a804315de135c50d413795ee010c0eb81e7026e426457a4137812a20cc37b882d0ed201d409b80c1039a03f40ef41e783ae0c742c5817315ee010c47c89a283bf0e3c50741d7a132075c57a81df056e2bdc0218a5f03ce0c540e681eb209e286a0f5c38115f1079e15b86950d6e20dc3d1933d15f10796915812e83bf2bdc02181d714be2bd406081cd03d6268c4e689911eae19149a641d780d61bf402541b7901221149c241a3a1fa01aa0ccc1f1018105be180957082c303d44f5413da68a4d4c26b939a827349e4089c591031502465c48b8527722e1a03dc07b057d007e048886c8023007c00895d7160e0b5c0f58247022614841a0411388de077a00fc6832ab90046008801f0d16519c30282fb0b3615f4340944d05ae07ac140805505e204e48e4401f8022519c08986052bae0584a268b0705ae55740f58ef70d0219ec2be85b904f60a0484a824700aa13a41cb94f880230044aae4013a5de0822008c0110afa519c866891c8023004400f81d680230044009857901861a0c3028d0102f60dec09e94a30a7a4ba2009c01125921b5c0098657213211ec340850d022645cc2bc88250c0a375447c8b93116e07ac13d8371033213b475f8edd1dde0cb47384013a5920044009846d25a9004e23f84912131004634185790cf61a0496494670226209434595f5285a05bc36b850d0596198c00983950a7a4a940084013803634ec009416f8af21a0cafa86052b3104be962927b08d20e0417587a30f0a1bec1ce839f261a3cfc06b81930415024651686b280ef01dc56381052bae01ac5628ab700960264566809510661bdc416880700ea02445658275157e1a4c0978ac92a262b3a097c105269e0bcc5604105809650440828ac501222b2c4dc8acd10b6079a082c077158e012c345857901322b3401282fb01ab3dbc8c680e080ef024456580770c262b3a04cd411009501de025809900ed028e06d845b02dd0266567804b063a024456588b5012a1d84419837d0dee0bec04c89b921ae0dd42678ac881334af40cf80f1272a0a2415c845b01320e2a03bd411159901be30985cd0ada0c7404a806f257a03c47e087611066231c3fe86f70eae48b49ca845901b60792025caa7159e29640488acb00ee2b340258ac90c1a028c1be806b0086284453f914922962b1c33f8abf0ae22adc97f94611581028e0488acb00962b24306804314b21a6c50882eb00ee2b34368884500d61e2c6d7914b12ae208c55f404b809601dc566868b0bfa4b34035407780961a2c00d85fd20f22adc28b8ac10a9601aa025c043158a012c56682a3159e01dc56380911596174c508885b1372028c06a928e81472b140258acd05460244565885b13722b3c03b8ac70ba6296434a86b710661bdc051864b01ab1824a6e40a38a3a2594035407781222b2c2e98a590d2a1adc4158f0510661bdc45a939525624a34078845b01b6067c1c38043025e4cbc508404b809601dc563404b959e012c06a8abe809729640218a1105d602445658613158a17342b6869f097e028c4ab81290096211c3ff84c11265012e45a8091159629645628043142212fc17585cd07da34c40a0804b099a0f4c98d8ee0812301ac0488985154d02464128ac51372010c5088105159a0244563856d263a29648a5930f157e1df49968ac11ec219fca2d410580862b140488ac70b9e183a048c043203e2b340358825158a284455382f700360164048882d09ae26144dc40f584224c54a9b9568804b009417d868b0d560844a53909b23e90096aeb8579020a17f405a86ab036e0254416877f018207340d1830905d23a7c83c830f004a1a2c03a806b0a92080428b81e104220d4c70f91f525c603d2100c10500d615242bc85fd016a1aac0db8e9f20f20254416877f018207340d1830905d20c3c012868b00ea078410883531c3e47d426180f581ea0802082c1a3012a20b43bf80c1039a0c3c012858b0d5601d40438105042243a4114806b23ea15241008ee71a5e3b4c2118eeb1f5635fa100cf431dce34bc7768037088240aa0e2c68f056e04047938a388347010c50d81a300860df42bc86ab00ea009419685c30c121e3c51f41a3808647b49a2409580ea212404a8b43045d04de01e80c0812b08bc348807510922e5403a8849026e01d435d884915f202549e64137a6aa01d4424908315f102663ca816e812b04dc787900e812301d435d822f0d221a4c4248091010e068c5dd4091845e01d44248091012a1a445ca409580d601d442482f715f1024603a88490122))))) (q (q (q (ReplayFast.packedGroup 6 0x25fa02ec3631f2e01c40058cad02c6316c10d8c9118de1fdc18e80d3028a04b4660818f050e0174074848918ba060c1b88c33103a326a074c4bf2a6a336441c90c519d501c60058cad02c6316c10d8c9118de1fdc18e80d3028a04b466086750ce6170c1b1883880db000c0818c23001632b4069932b00763394029868b0d1a055c1628071097e1bfc7c880e900da086c8108c910b4a0a1c1018015067903a6001810318464cac01d800b195a034c672815700e21c143ea87010e1a0b1425f846d0cea1b2412c80ed2a6a336485a8c3301c609bc25085f70a9203a427c40ed801633946118cad01a60fec19e80ed1bf5040e20f8002818719d4339940e80a7014c60a8cbd018603962d291e8818732c402d80b11966002c64f80d30d161b14364868d2a620f0465a87fb2a9204343dd92d10e12051493340b18d160f92054c2871f0642e2047c6750d121b2477b85f31805014e029800b0d161a3464f8c15197e0a2c01d8235197a06fc3228fe504b204e2029c00b046a014c238868b0cea1b2434681bf0552023c93c826f016217dc054863881630f4c20f83d4811f0aa40df80530d161a34047811300161b248b4827c811f023c10b80a98b4a002c64f8c15196632d401d9062811f1a2c3448211197a30ac65a84471691014e0058235055216fc31e400b8016000a019c03b007231d2013c5231715002e029800b0456009c04780a9181a00cca9b80b08067002c11580a9181a014c013808f030a00cc058cc0b029e307a054c0530016009c04780a9016200cc626815118d902c661b8185029254dc62640a980a6002c013808f029a054c05481852a6e30d2054c0530016009c0ac814d011e3164019c68d2a6e0b22013c22b011e009c08f8c6f184600cc2a480392086488462d818d2a6e3172013c68912fe087c34586750ce601d402c902905c20b7c0c08ea10b85002e3448053197a023c00580b1004e0394110800501862e4c08180a88187023c0298cbd001602c4013868b0cea1b14364807500b20504a4a8c552b76030c13440b180a61a2c362868912fe060402c82cf05c61bca005c68900a6319c65e808f0016305401380d112fe3f8403a870502821d2c62a81dd293d002e00586750ce60884a2995ba804f319c36286c9182a02c40a980270219040e2d585a9196611ec65f40a981520312019c6890065030e05e83da80a7023c0428053018601aa074c08700b23392061c0bd0186123c48d81ed29e5014e03590f91312014c74a8679213a07aa029c9af059a0eac1b18085071e32f416f82d3059a0b84047868b0cee014c09b80e91a5a231408141378d1619dca9a8479020714342558cba81d31074669868b0d1a54ac14d4053811e19d433986770b4a0ffc2e393390432342423e8bdd0a1a014c6108ccf18fe337c4fa8cd680a71a2c34480528163056c62a408f8162023c07482cd05be040c09b8219043e31cc60a8039035e169425f86750ce61b242038e9f19664b9c194863b196d04de04786750ce604dc4d780b0820702c404786750ce608842e38407135d03a617080b1811e19d405882cf05c652a406240b18162023c074812a801719d4339800a81d319d433980e91a1251f417340b18162040c16383968163023c08182c70cea19e436286c9036a18c4058820b2b264fac20081f2841719d4339822109e108263448acd07022e820dac67921ae006a081c08f0cea19cc081800b8186002a09bc4070b8d040e0478211020604aeacd806a820719d43398d090ecd02a633c8ab0811f040c054808f059a04da054c08f02561a2c36286890d921a3465e83a3198231bc169834d023e087c115836301523244611897f063e054c62d815f01f22ea4a14415b982a0534633408f80d6040c3458689036a2c340ad8209011e1a2c3448b0d04160a649b5420b8d8a4602047c12b020612fc33a86730d121b2433b823f011e33cc1fe95891e3a52545fc8cbe84131a24081868b036a2c3433c8085235a26247fc915303d7235c1ba41b5897e1b143648cbd023e087c64881b503d605141a98ce522a60b14660815f0b7a058c62d41eb997a08ac611812b0d1225fc672815918dd05ce1628ce4826f1a2c3448173161904ae33a81370d9252540954173ab1201aa09bc10300b218d44d08cea825701acac48002823f32041128cbc820708ec00140a7a1f2000a04cc79b073e0e043c4879b10863cfc411812b073a49ec962829501ae14b41264003800604dc967806a8083173408140038086026409b804115ea02fc57785fb000607ac5128a191472288430c86970a2e287498e881f26c64a4c212823904b9026609b8041203e2bd2020c0430006010409b8355023e39d2020c1eb0006283c36389ff008228e42ff89a3144a0adc9008875204d010600189ff03d6283c363804115de36a44d182b72652000c5124041800627fc0f58003141e2894a098843100e029c813400380062bbc0f580410d8e36a4082404180062bbc3638da913862be40018aef026e4e7c57a85fd056e05cc0fa9329161229fc589400395f2000c0f5813700822bd498e925d12be04dc4e1806b0132297c0e9914b106204a4574404180821b1c09b91cd0006270c15b81d3269a297a020c1eb154d000e03580030daa04da001c13726ea2bd42ff81eb008229745738ae3117a2a94175860d0ade) (ReplayFast.packedGroup 6 0xd4003800b005a32a46388ca30b1a08c48f4841f0d161a24200820f1182009a016c007001608c401b8003000e00d401680d3006601cc38387e1083e1a2c33a86c50d121b2401c85a52a0a10040238645190633242c685d7004e01642f982a12301011e20085a50bb213847804039a3d200ca01bc003000e00d401680d3006601cc38387e10ef2107c63e8cc50b1a00dc66a80470072014c3228ce7240a1b9c2ed804f192d014e345868917e656cc03a8ef7192d00e62d295050baa19146734037800e31f40198035198a163401680d300e61c043d483b7088a0f6201ac035007200dc66a4039a10a01c201bc003006a307c0058ca9000e31f401c90b90dfe1ec42098ccd008e00cc1dd9063227e169402b8ce6806b000c209800b00b60154669803500f203446324035800e00d401980030826038c345900500aa016c023805d006e00e485c80810e0a1d2c63594e7032e333a01bc0e3082601743468c77010200dc61c937d028a317c93387050e96065ca738c7e806b334c02a805b000e00cc001841300a601e40448c77184e00d40404089807242e4380870d01024054616408181ca418a03cc0070066011c02e800b194a31c401c90bd218213242d28c530266085a02ac05b000e00cc0018413008e0174005868b00f2038c8428055199631e465383e9007242e41d986ff0f6244fc1498cda80f3016c0038053001601c463c8ca7185e42847e7901480e31a2c1e0807080b7001c01980030826011c02e868b00b630741e0908500e31b340c5405d8cea19cc15485c100b9016e001841300b612d466980030826306c0038c0f0016304c02386890d920a046038261202a1c3c3da954929da169425f82171b6e545a033cc0f0b1a306202ec6890d16002c33a86c90542083413d85f300b227dc0478caf1906096c64e4057855218f2023c007008d00ce0198003091e01aa019cc23000600cc003805d00e2002c6568c81083e3344069803900e61bfc38087b10e1a552466c93a900ce015a038c05d1846000c01980070016104c6568c81005a034c03986ff0e023e4438694f71922019c64d804f0bb6481454e8ceb0bba3362033cc81001632b446a80e3202a30ca02ec003000e0174209802d1846002c65680d300e61bfc3af85a5006632040058cad00f208c477b87af193606cc7ce405d8006001c2d28033083e002c03c823119a61eba02dcc1b183e19d433986890d9219dc235847108de30742f88c2109be143404384c504c900ce003800b184632b46408cc119ca00e40198c6e80af326c2ed804e80a7002c06980c91851011e005823080670564855402d806630640238c0e800f19d433986890d92014c016805b0162155c10d85c7000e2e4c01d84711a2200b402d80b100a6086c34486730cea171c0038b930c6a00ee64695a6800f014c016821b0ce619d402d80b10b8e155c005803b00b218d46688cd9184632b46488ceb1e5a117c0698006807719d4364871d0be100b6029868b0cea19e4001805d0076015c085802d06fa01c41a9808100ce09ac9f0808906ed019e02e80810076014c1a9807100ae042c00181cd0cea019c9f08185011344f40b5406780b21b2420f81770d121a2c3468067204212fc162931e810300ec029835306c600b4344820914f501c610d8052805b014c10d80570076000c0298071083e02240618353005a12fc1fc84db026a0b146fd8ce318da0204045402da04200b40a140c38cea4f841a98f5a8113305c60f832f058a12fc7ad407180ae042c0b5803a80af015c8f4805c80af00ec0a2805d0006014c005868b0cea19cc36286890186100410d85c300e2058c02b8c131952314c6328c8701a204b465080890aca03a465540578076014c001805d0186086c03881630cea19cc2e184010d161b143448057183e302c60680d90112159461080e99bc2009c2a984c70ba62ec206ccc0d00161b141d795ab00ed022636282ab230227e202bc03b00a6000c06183fb043601c40b180570cea19cc2e185a5028a034c93386ff0e0a1c1c7c8874b0ef2022406c80e90382045401840a98d8a02a2074c0d300161b2413e8c97190a314463180e329ca04b40c78015192a366446784c71931036612c800b0d8a1b2411c82851f3209f415e8c6101c60e6c64588cf01531594035408981a6058c02b81450d161a340fc81b329ca323c6278c610ab2527a038c5a500161a2c3468c09187e310c61d90bb050e1bfc7c88f99040630f40d9813904de062a01dc03b020501b62d58b92807701b402e800300a6002c3458689183e32a466280d321761c1c3bc803b188e086c4148089191e03e412c828718b20af41cc823f063a1fdc636403b801632a485d87011efe00ec345868904be1694200807118b205248aa4071801632a410d8141191e0c74054406d80ba000c0298679083e01c403680d918120b140a584bf181654dc455837681b320a407c8c0b029e3032036c07100161a2c0a880d9043620a404480f904b2314c627828700d90366038815902ae30da038c68b0d121a340c0897f080205a4102406d80da1dd438192672176054462b406d81a61a2415e8399047e01d44bf815102b2313202ec00300a6073400586c50d121b2434681032656308c6568ce5007601b40af90b90dfe1c047cb870d00ba20a407c80fb18b631740a88f9301b2)) (q (ReplayFast.packedGroup 6 0x27c4019805900760124027804713da4d540288f26808f27c401f885b15a6011c5e8404f809e4d54019803b13e2015402c80531e4d01564f8803f0036025441b87a3105a1da456a89ed275e3bd417d913480a727c4347803f0066006c04a882d0efe012401d882b1e0a201c02882b715aa0c2488d82fb0cde0df44e4837480a327c4347803f003602544158f0510661bdc416880700b226ec43c89ed05660aec88d9297274e0bec1be838508b6153410e93a306ee12fc0b0404f91c227c2024c03b13e200fc0198043142628e44d38047856e06ec9aa403b8076010c522403b93e200cc02c83050212238401f89f100662f6c00d809510563c1441688070efe0c24174803b17ae4e8c9aa403b800a27c401f803300360254416877f06120ba402c8305021215e406a80248067475c01f935913e200ec02880472ac64d54424882b1e0a20cc37b883703ca00cc4d6887900de27ac17d80530f1e069c94792b506fa0e0c1c280db08b615341bb821d097e03d2019c2d500a227c49aa804f0d1e00fc92286110065011e02889f126aa21244158f050076010c01f8a13008e0154502929124561824024405580a200ec9aa82d5008d014e10886092a19011e002803f0086284c4f88849106e1e8c41986f70d1e269c15b834727a2502c99e8a4306fa1824502858104220bec35586870b963fd41a284d921c100ee9aa803b00a227c4424882b106e3c1402982d5008d014e4f88849106e1e8c41986f7007e2b4c4f482b7018e0d1c99e8609179e543c542405193e200ec021803f00ea174c2e88ad3150a29049aa8bcf0d2a0bac1c0858100a227a415b93af019601143ce879903f61824417878b1e0a465435c86eb174501464f880750076174c5428043148200fc56993550d2a0e040138f55021617445e795af07a1013e0e6803b008627c49aa804f00a228c47b6935280a327c434780750ba62a145208381004e4c32027c9f10076010c01f8ad3015e284a01dc03f26b22dcc05681e1039a27c40278051007e4d543478053007a040408c800300760e24129914f22e60312029c00513e215ec0cc88f9135a0bec681802513d6002c1be800306560f7483c405191f2010c50289a7012a01d441688330ed21bdc47080fc809f4d544f888f900860e040278923148a27bc11381710f3a211415a839f258a49ec0c9846904261d2c4708831263e053c2a9949e809f0e044f8869511f2010c0278171134e4ebc02280c10f3618240e68174809f27c447c8043056e269c11380c1108a0734962864513210126a6e8a42808f2a1401f8ad326aa0684915812f148100fe1c789f101d64d4c01f86fd00d500fe02389f100b2010c01f88250dc2291447888fd1515011e03589f100b24d5437094ff008628e402c88f111fa2a2201fc9f111f2095a01dc57b0bfa417413681948073035c09d40378dba01aa01ac7f10fd2078c1038061064100ce00d824f0bfe0de401795e6805b0c2c013c77d0efe3c143cd90bf0da1002e2e88df0800f035c0c9813a800b19dc36486890d8a19cc0038005005a000c042812b082e4ce40138003000e04ac00284172672002c36486c50cc2021401686890836195401d8223197e327c3228cbc804f12fc27282c5007e312c622815f2b0a009a016c00500161b243628661000a001c34586750ce61a246728cb90446170c12f40278b4e2e4a002c007000a08a401a8003008e001c005868b0d121b24346802700660b1425f8037082e320451e8b8b03a608dc4f08083005a53ca01bc035004e000c023800700161a2c34486c90d1a28f45c58083190200dc0e9802d13c100ce6728027808e001400380270066088c01c4033804e001400386750ce655ac02480350006001c04282c5097e1a2c344803304bd0126013800500161a2c33a86730d8a1a2436486690092171c12f40498446001a013c003008e001c20b8415004e002c36286c90cd21a240248b9d18e2192463d402780161b143648669008e328c0138cc280931a2c3448048806b000c0238005000e002c34586c50d121b2401a8223195231f46728039082e10543348cdd198a19242c68bf28073323c67286750ce61a2466685c700d900d6003868d006a229c3448047006a25fc345804f00a2014c01c8c39009316345c54039800e012433986c50d121a34968880f007e00ac01c807f0aca13b2029c0070d8a1b240af803f18de053c62d404f800e000c33986c50d121b243468f17009e057c407803f03220c62028c007188600fc634814f18ad013e00380050446000c005868b0cea19cc36286890d923c5c20a86690b8e15a402840478152011c085804f006a061401c9537097e05ca01ac0350005013e00180a9000a001c00580750106233c042808c808f000c0028007008e05940b39282808f02a40038131000a002c36286c90072023403a803f02bd00e60028007001619cc33c813128ba023201bcce919ca334426282c4800b00140354035810a001a002d59b014e001c33a86730d1211c401a8417197a32e46598037000a171c2d58b932972561201bc0350552230201ac471000e039c053849e800f001c0018035000e002c6704035892a01aa019c68909da1254687402d9c4609ea013c6491f65001e095800b0d16001c0198003006a009c6098067046200e4a828c250c8a2e22013c0330006) (q (ReplayFast.packedGroup 6 0x1bdc78280250d0215e44d080c3008a00ec5c88b970d9e00ca012c3990036002401a80250422469c04580e0806b0164424882b1e0a20b440383990036268401a8045928e0e141c180c300b2212441986f70ffa20b4403839900360c74347940b1bea192c43989db13ba028c2b88d370cba178201dc80709fe00d4a0589db237a277201acb9123762e5a009c0090d1e209400980c1039a00d453c89ab0076040201ac00901820734013868f00ea0254033882d0a2e1dfc555803280270664013868f03de2114962927b0c1214748788563018207340f089910232004c78a4009804e00544ec8b8d11f61a3c01a8ac5008a29cc00d82eb070201ac2a4805b0d6e029c5c482b7275e174490080090f3901160358549012a20dc3d1882d00ea005401a8ac513b223ec5c68043008a1d840f4839d1f8e4ebc23482b5055e064c5c4824d014e051408b813c808b0254416804300ea0df48f6813c806b01ac00a8027141a000c0ae8493040a0152013c043147e01ac021803511f226940138a3b008a28e430681bb128e0ab415b837d1d5a01da022c043004e28ec01a88f9134a17f437e8105056e03c41249219039a071403a8a01012e4d1201dc6fd0bfa01d4001893702f60c0c88c40358086005451a4027802a01ac412824a803b1a3c98680271321005601a801d002a01ac15180ab01d6012c5338b33166e4a44309860929ba2cba01ac01d002a0a8c06480b8803b007401a8b33166e01bc597868f012a20bc00a82fb03ae2cc4328803b29b900d601a80150a2e00cc0bf91ed06fa01145cd81e90a3a4b2c034404585f605fc1bd8239012a20b440387f500ea06ac8e54035802a02544158f05105a1fd403a805101924d5200ec0150c06023403540198a1a00ca00ac0bb00d6162c00a910d003a016400d8095003220b200ec015221a029c5378015221a01349ae8695006900560ef80a70d62005400e80750086174c51d841b00e2074c8eb8083136500760ef80450b160074026c043012a20b42c5813c803b0bec0bf91ed003a29940b7837b030a0c9c965818700ca14242f7917f201a01fc0548339045901160ef8a8300e600d635b882d0b160066021813c802b162c035801500b2006c0e480950692021c4168403027900560358359014e00540218033271e4d1442d91d6802b05fc532816f0195002634a882f0d6e3d7c3c582e507024da418e83990036176c79f8325033a131c00a839f0f361e643d087691e0a06942348035029605440928f55001200640de84fd09621f9c298400988d20a540b682030eaa1d643ae8faf0e1a1d3c3ef87f1048614c431290610a2e13f42e986430e7203742bb80090136076c77a403588d20a54263819d016100564178f5f0d2a0e043c58325033a3cfc0a78035008a035c00a94e50eb21d2c0264015802a3f3201ac82f1ebe1a541c0878b064a053c263819d1e7e1adc9b4831d0732006c2ed829508d200d499e8799016302c429887e70e621d5cade40b188d20a54263819d105e1adc27e8739037a41b42e98733040615dc3ae403588d20a5406b803520c1025e18e801b01070c74039c17f14ca0c5ca2d402d8d1e00b47b44053812e36441698ead0dc2010c02980b10106041c04e82db0dc20f0a029d23d0a3a0b4c756837d0dc2256402980d10dc2364402182d300e6020c756810700a635b4177836512fe034c41a94230fd9034e6b6836513e101ce91e8d6d044608a44c28d9105a63ab417783650dc22564029851d20ca1b84a9f837d008621741d58417289e01cc968880f25da20d401980d300b248940758b5081a725fc5c58b93180639a40698dfd1bbe053c77840d394962d342148c0080e703444bf8b8b1726300cabd80731bfa051c6ef40d180b248940758b8c81974b2c01840c982fe093c1798379284e12bc48840c78c1a0e749ce879b0f3e19ac40386f70c9d030e02c928e8173145c01940838106209a002c005017102c60028d5a815f00142a540ad800a473a055c005244502a600289fa814f0014af8408f800a33fa046c00521f9022e0028f6e81130014a1f4085800a462a041c0052091020600286ca80ff001434340798d4233b2039cd931b1a36546c488571b2d01c651d931f14f101b642483df0d6d019e5998101139d0176465803280b70bac1c0882d105620dc3bf8f050f0e1e8c09792c524f6070c99e839f0c42188c7e2819d056a093202bc4690499015602a80eb26a501560758a73130e487a029c005284901462ff824f0ca2079c168827e809f093c2ff837525c245cc15580fe808f0bac1c08780806701ac01986d90d7a0f0c01986d90a3d00fe06b821c80674d54002803313e200fc023804f0035011e4f8804700a2238c055405180a2011c12c85db0066095c4129352808f011c4ea405196e20014019804f8bf6068a023c0050066488c035403b86fa250a008ce77002100ce4f8803b11f2011c0198043148100ce4f893550d1e00fc02380330036025441986f7105a201c02c804f00862914a898a28809f011c01987b8808f475c019804716e101262178452808f00fc01989f10036025441793550d1e011c02c8f2705764d4c01d89f1006601649aa8f270d1e00fc00d809510563c1488d88330dee4a5c9d3819f08b6096441688071eda073ca8987db11be4622023cad315aa183417d81b68077) (ReplayFast.packedGroup 6 0x43dc0a380f70e92527a023c56d07020bac34d943924f60c8c7a691911cda073c0e981d5108601840ff818f01ae1dfc7aa8fc501ee1d243ba817903520b042418ee0803b011ca1c88311eae4d340c9805f003901ee03a8564805701ec03540218056008443282550be501a6034807700ea01aa004d2cf0011021eaff8008810b228c0044083aa760022040d149001101fe53f800880f71b0c00440779e9e002203ac6d9001101c6353800880db1a9400440698d46002200bc01715b5019e00b8abe80cb005c03b405b802e2b7202cc01715ad015e00b895a80ab005c50b4053802e2852028c01715bd013e00b89bc809b005c4df4005802e002436c807714f2011400289ab115a3be2002c005009a29da022c0090b9a0112026c60d0016299a025c3690011011653f8a74807b022c1bd403ba296002201ac01700ee0e045004033802e45cc3bb402d801229fc05e84971755009ea088008804702fc067401b81160dda004c009002f005c035400b8ade002c32592b3102e1114935400b8896223a004c009005a1804005804b0066008c013801b00ee011402a82b705f600ba009c08b0025008e0138009005a1804019800b00ae012c5ba801a80330bac34d8722801700242fe802c801301ac01180090015004601a85648017002c0458011003205bc01d837b0bd2226c04d8e4501060614018811b285100ee045816f00320c0c06540238016002404580110d8e00ec342801301364ff4011834a8077022c3ec40358786028a019c00b007900be063837d01620dda016c0090023022c01780ad002205bc00c802d0106032a016c02d003205bc0058187030a4b2c80680a1123a00c48a780f906b202a468e8068805b1a0434188930135004600580110d021a0c33d8084802300bc005802d004a026c342837706f63cec00581c704720df433e8091011a16742788010805b00bc056800b030e4b2c93a9139005900be040800b04ae00cc0178099004a026c23e813e806753d41bd83790d063faa017c00b04ae00640b78187030a4b2c48e88f700620dec04180f906b2235404d806901be17bc04483a51a390066043809701350056306911b1ef61342005c00b0012022a008c04b00da019c02d80b32526009a005c009030e01ac04f809d0016025400a806b00a6027c0058095013a0044708801913f9002e0058013010e066a008c42500d6014c00880ab00da554c04a93fd20ca012c9728e1111aa0f3c062856f223200bc153867f007600d42e58a4b00b64acc2259114805f0df4025808b06f61a1433f868305f6026c21292e5005a20e49b182a70b96019a008c009002100b61bd913306f10046008802f011600b46d486e3012a4b2c0c3809d018a091c038837b1a021a14180809b123254f2017c02f011600b46d4803308ea026c342808701060ddc468819b074e027c08340338116024ca1380c4805f014c02c402d8116009400580130d020f34302819b11a250642d04025811600ca00bd001002d0066043809a802f005c1c883ab0005005e7569125247a005c021804f135e145c04a4017a24a48f400b82df00d2029c00c82eb1eaa1df478287870a3a0eb41be89af1eba208c29d802e803301fc03d80b100a1005e00b821f059a1b844d7894d0b8a11e4275401780ea449402180af009a019c1c78017008a019c2fe804b0ae20b8402d80a71eaa0bac3c1877d0fa2200478284a50bbe1094012801902220152012c5fd0a3a019c02582e100b6029c1c78065004a3d543c18801022202544d74025804a4ac401640b18a2e022a057d12505a60b84021806d00ce02bc525801a815f029c026806d007a15b49b640a7a47a029c03dc6e100f60d340d889af0a760d42053c6e100f6042c0c2805303162ea48928069201a1fb2051c4fb0a8d00ce28880328137144c0194099886200ca04bc4330065025629c8032812314dc019408b82fe00ca043c4b90065020e25d803280ff014c8464075815a01aa039c381013101c618183b080b313ec02c406f82fa00ca004c009269501b60048b8a80d300244bf406780122e4a032c00907ed016e0048c0280b300245a0405780122b3202ac009166901460048a6a809f0024515404d801228f2025c009173101160048a7a807b00244f0403b8012301201ac00916b100be0048bc2805b0024551402780122e82012c009153d006e0048b9c802b4eac06240138a1e00ca005d2ef0065002600588f90011002e00a8b8d00d60024055800b0012005401280130d6202540368f5f0006006c12f820505e6013c35484010239002e01380151712009403b882b106e3c140f28a7300160df48f69352804b01ac0298008803b035c14580568027000c00480131b2201aa009c015001223e45c68027158a01ac4c28b89002629cc00d82eb070217fc016801d021607340c2802f0315004e00a8b8900160bec009400b812a20ac7828015171a1a3c004911b0ec2002c5c3860929ba2e12009c095105a201c00a800906fa435c98a837504720242004c06b004e004c4f18009104a2e7c06081e1004a00f417d884126a9009600480c1039a004c59b802714fa264428b8059023200cc2fe80ae8027002400980770dfa0164012837d244a1474009923d00ed00960098077075a002406082251d59004e00488250732004c02c801b109220b4419882b100e)))) (q (q (ReplayFast.packedGroup 5 0xe7401f839e800f19fc03b4001800218640138a770c12000c00380270002184c53c40018006000430c80431472184c3048a3b000f17ec014806a800301940078061001a00042b682eb0c42184c31186970702001c87b809100721e6c41084cb0042018a007c00105d6188c03283811e7e00643c4878b0efe1e74986800f0739003600082eb261e074c3c1877d0ff21e1c89485a91e7e0192000c00d000218243098619002e004c0014021807601aa009c05b0bf600a40ee8058801b00043098619017e014430485fd001a1df401087870af643c417592bf016a011c02b801300ce01b40474013863a169425f812900f254d42d485af0282375a006c241261900062d28001001a0bac3be82e50f0e00dc79f400d817e4c340e6925b1341000617586190c261a5c304800d0b5a00dc39c80012402147425280128003000430486970c46184c3108619001a00dc172930d03a201842d681fd004a43dc1758739094a3d540268e6d0a3a004e27e8012809b063c7e280f7046500de34b86230c42000403085ad03fa009487b83810f3a21141cf839d24f60ad40c982eb0a9e00dc7aa877d0fa2132c27e821c806f051c126402587020bac3c486fb0f161dfc410884b0f3a4c347aa80f324f60e7c1ce81d103260ad410982150fbe12a4256854f0a6100361c082eb1e7e0064191878b0a3a1e741ce82ad0a9e003403d8be0801b00dc33085fb25922d2c28b80248003186430986090002003402d8085009d003605f80511cee0132000c2eb0c26188c34b83810112017c000800d014a490c418878b03b21e743a890b70739022630486130c32022c044806d07020bac31086230d2e001c79f90f70b5a048c048851d00721e6c41084a509c500e61cf80390739022e17586190c42184c31186970c12022c04640919cda00e4900408b817e0e040238085129621f4045408d8702011c04680911cee253c441808a8123011c1c0893101162652046c0470702267449e808b800e208a044c089177a279c73b8bb4811302fc04289e480c7019c34b838100c6184c3048b65010a274a01cc18f0071001e37d878b10961e74369839f000e0e72031c56d05d64c3c090877d0b524bca025c2eb10862114425877f0f161e8c18594d121ed00ae111802a809308a40154047809600aa007c56d008e073c0ea80d70112074c1c082eb0d36022c030800f00c6490c4d887890f1a184c30c87c310421ff416080cd0b6a1dcc3bd87790b1a1efc3e7854f09fa146c24580488117035c023819305d604ec05b922b0e96153c421884503521dfc3c586ee8113064c175869b08d2149c9628843108a1dfc410878b1eaa) (ReplayFast.packedGroup 4 0x2e002806502160e04533851700b9001e003800b063a0032005c02100d6001c18e80050216051400581410fd9002e0a28007063a000c03e802b0092020433d867f005a01fc03a8005021615942b48185078654fc0fb8197082e028c50f803300de00c40e58245054a007c0058a50800f009c5004005800a009c0218a0100d600ec0218027000a001c51c800d147e280c51d8a2f0c1a446c4218845100e1e2c411866f05d2177c2f08a27085208e401e400d806a28fa003c06b010600140678043000e0014006806b147e26940328081001601c40208a00801b014c4d48a4f056e01ac040800b00e207d4503400b810201fc0388a5500aa003450440078086019400280271402002c002800700d601fc006c00d056e2692006c1f5146d002e0028a3e800f008c002c065001e0034035802714f2002400589ab000e29dc2fe8a7314ce0114002844b233d001e53c800b13560adc03a8a67000e00ba005c0870106299c5398a77008a1834005400f801a009c53e400d80ca3d543be878705d601ac03a803b00ee003433f882306fa004400d400d80d615247aa877f0f361df43c38f0516d22d9447590f7035a1a6c93d92c507023d14946800d024e14ac27e8295037a05b2006cf550efe1e6c3be87871e0a43dc0d6927b258a0e040938469052a)) (q (ReplayFast.packedGroup 2 0x1dfc40389491eaa020c4bd82010312043c00a87db084e03bc0dc400592fa0006021802700020014085823c8003002c0068a79000e019402592c5000201a45c8400d800601ac0058007000a019403a803b00fe00b400682eb009648ac0f88b60801b01940a28a75000220f40a0814702aa01ec6e788cf1bb9) (q (ReplayFast.packedGroup 1 0x364bd894916ea2552005c007010e01aa003c0050002010c4a9802700ca01ac01d898112ee25b42a4895510aa25c417583810d360074039938703aa) (ReplayFast.packedGroup 0 0xc03590f9008e00044c0800500d6019400380010016009c00685fd0011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31408 : (runProg 6 (evenMask 217) (s31408,get4 s31408 0) p31408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h64 h69 h78 h79 h80 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),(R (R Z5317 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1799,Z5869,Z1799,Z1799⟩,⟨(R u126 Z2809 126),(R Z7428 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z185,Z4239,Z185,Z185⟩,⟨(R Z1128 u94 94),Z5476,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,(R Z6394 u116 116),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7661,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4570 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5680 u36 36),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u46 Z2300 46),Z6753,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3352⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1560,(R (R Z5772 u42 42) u106 106),Z1560,Z1560⟩,⟨(R u121 Z2544 121),(R Z7038 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),(R Z5358 u36 36),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6018,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2842,(R (R Z7472 u80 80) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4338,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u71 Z1167 71),(R Z5507 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u102 102),Z6498,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3034 57),(R Z7742 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4635,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1362 u28 28),(R Z5705 u36 36),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2404,(R Z6841 u28 28),Z2404,Z2404⟩,Z3390⟩,⟨⟨Z764,(R Z4903 u127 127),Z764,Z764⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5788 u42 42) u106 106) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R Z7193 u80 80),Z2611,Z2611⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u29 29),Z5391,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u46 Z1926 46),(R Z6130 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2878,(R (R Z7527 u28 28) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4474 u36 36) u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R (R Z5609 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2190,(R Z6594 u116 116),Z2190,Z2190⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4719 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1391,(R Z5730 u102 102),Z1391,Z1391⟩,⟨(R (R Z2450 u79 79) u127 127),Z6910,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3446⟩,⟨⟨(R u65 Z843 65),(R (R Z5247 u36 36) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5815 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),(R Z7251 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5449 u36 36),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6298 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2926 u116 116),(R Z7596 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4525 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R (R (R (R Z5653 u36 36) u42 42) u102 102) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2237 u108 108),(R Z6682 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3306 126),(R Z7830 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z574,(R Z4840 u36 36),Z574,Z574⟩,⟨Z1436,(R (R Z5756 u42 42) u106 106),Z1436,Z1436⟩,⟨(R (R Z2501 u108 108) u110 110),Z6976,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3519⟩,⟨⟨(R u84 Z894 84),(R (R Z5275 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5840,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7298 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),Z5322,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1813,Z5958,Z1813,Z1813⟩,⟨Z2825,(R (R Z7444 u28 28) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u36 36),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5484,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u36 36),(R Z6410 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7692 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z436,(R (R Z4578 u42 42) u106 106),Z436,Z436⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5689 u36 36),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,(R Z6762 u116 116),Z2332,Z2332⟩,Z3359⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4875 u127 127),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1572,(R (R Z5776 u42 42) u106 106),Z1572,Z1572⟩,⟨(R u121 Z2551 121),(R Z7093 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),(R Z5365 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,Z6058,Z1879,Z1879⟩,⟨Z2854,(R (R (R Z7484 u80 80) u108 108) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z306 7),Z4359,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5590 u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R Z6518 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),(R Z7748 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z503,Z4651,Z503,Z503⟩,⟨(R Z1366 u28 28),(R (R (R Z5709 u42 42) u102 102) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2413,(R (R Z6846 u28 28) u116 116),Z2413,Z2413⟩,Z3415⟩,⟨⟨(R Z780 u14 14),Z5202,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5794,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2620,Z7202,Z2620,Z2620⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,Z5403,Z1053,Z1053⟩,⟨(R u46 Z1933 46),(R Z6162 u116 116),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2897,(R Z7568 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z335 7),(R Z4485 u36 36),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R (R Z5613 u42 42) u106 106),Z1210,Z1210⟩,⟨Z2198,Z6626,Z2198,Z2198⟩,⟨(R u126 Z3204 126),(R Z7780 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z548,(R (R Z4774 u42 42) u106 106),Z548,Z548⟩,⟨Z1423,(R Z5738 u102 102),Z1423,Z1423⟩,⟨Z2454,Z6920,Z2454,Z2454⟩,Z3471⟩,⟨⟨(R u65 Z856 65),(R Z5255 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5819,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z7258,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4191,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5458 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z6318 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2930 u116 116),Z7612,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4551 u102 102) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R (R (R Z5663 u36 36) u42 42) u106 106),Z1235,Z1235⟩,⟨Z2241,(R Z6702 u116 116),Z2241,Z2241⟩,⟨Z3319,(R Z7839 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z593 u80 80),(R Z4847 u36 36),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1440 84),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6993 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3528⟩,⟨⟨(R u84 Z902 84),Z5286,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5851 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2755,Z7342,Z2755,Z2755⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),(R (R Z5342 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨Z2829,(R (R (R Z7449 u28 28) u80 80) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z247,Z4291,Z247,Z247⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2062,(R Z6442 u116 116),Z2062,Z2062⟩,⟨(R u57 Z3020 57),Z7717,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4586 u42 42) u106 106) u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,(R Z5696 u36 36),Z1317,Z1317⟩,⟨(R (R Z2345 u110 110) u125 125),Z6794,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3376⟩,⟨⟨(R u7 Z713 7),(R Z4888 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1581 93),(R (R Z5780 u42 42) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7133 u28 28) u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3606⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5374 u42 42) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1911,(R Z6086 u108 108),Z1911,Z1911⟩,⟨Z2863,Z7495,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z312 7),(R Z4421 u36 36),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1186,(R Z5595 u36 36),Z1186,Z1186⟩,⟨(R Z2105 u42 42),(R Z6538 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3071,(R Z7753 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z518,Z4681,Z518,Z518⟩,⟨Z1374,(R (R (R Z5713 u42 42) u102 102) u106 106),Z1374,Z1374⟩,⟨Z2423,(R Z6880 u108 108),Z2423,Z2423⟩,Z3425⟩,⟨⟨(R Z784 u14 14),Z5216,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5800,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2634,(R Z7217 u28 28),Z2634,Z2634⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3997,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1060 93),Z5409,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u46 Z1942 46),Z6186,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7588 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4498 u36 36),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,(R Z5624 u127 127),Z1217,Z1217⟩,⟨Z2212,(R Z6646 u116 116),Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7812 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z555,(R Z4783 u127 127),Z555,Z555⟩,⟨Z1427,(R (R Z5742 u102 102) u127 127),Z1427,Z1427⟩,⟨Z2459,(R Z6939 u80 80),Z2459,Z2459⟩,Z3491⟩,⟨⟨Z881,(R Z5263 u102 102),Z881,Z881⟩,⟨Z1706,Z5824,Z1706,Z1706⟩,⟨Z2671,(R Z7263 u116 116),Z2671,Z2671⟩,Z3701⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4211 u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1112,(R (R Z5466 u42 42) u106 106),Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z6358,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7627 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4558 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5667 u36 36) u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,Z6725,Z2261,Z2261⟩,⟨Z3326,(R (R Z7851 u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4859 u42 42) u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),(R (R Z5764 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2518 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩,⟨⟨(R u84 Z906 84),Z5293,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1788 u36 36),(R Z5859 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2766 u125 125),(R Z7399 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R (R Z5352 u36 36) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,Z5998,Z1857,Z1857⟩,⟨Z2836,(R Z7455 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R Z271 u14 14),(R Z4322 u36 36),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5498 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2075,Z6482,Z2075,Z2075⟩,⟨(R u57 Z3030 57),(R Z7734 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4610,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1339 u94 94),(R (R Z5701 u36 36) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6818,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3384⟩,⟨⟨(R u7 Z720 7),Z4895,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R (R Z5784 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2605,(R Z7173 u80 80),Z2605,Z2605⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5378 u42 42) u106 106),Z1023,Z1023⟩,⟨(R (R Z1921 u69 69) u102 102),Z6114,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨Z2874,Z7514,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4431 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1198,(R Z5599 u102 102),Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7759 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z535,(R Z4691 u127 127),Z535,Z535⟩,⟨Z1385,(R Z5719 u102 102),Z1385,Z1385⟩,⟨Z2429,Z6904,Z2429,Z2429⟩,Z3437⟩,⟨⟨(R u1 Z823 1),(R (R Z5237 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1668 1),Z5808,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2652,Z7227,Z2652,Z2652⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4011 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5433 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6218 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,(R Z7592 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4514 u42 42) u102 102) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R Z5637 u127 127),Z1222,Z1222⟩,⟨Z2230,(R Z6666 u116 116),Z2230,Z2230⟩,⟨(R u126 Z3302 126),(R Z7821 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z564,Z4832,Z564,Z564⟩,⟨(R u84 Z1431 84),(R (R Z5752 u102 102) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2467 46),(R Z6945 u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3503⟩,⟨⟨(R Z887 u20 20),(R (R Z5271 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1735 u36 36),(R Z5831 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7277,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3722⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4221,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1123 u94 94),(R (R Z5470 u42 42) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),Z6378,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),(R Z7632 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4563 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5671 u36 36) u42 42) u106 106) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6738 u28 28),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3337⟩,⟨⟨(R Z625 u29 29),(R (R Z4863 u42 42) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5768 u42 42) u106 106),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z7018 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩,⟨⟨Z915,(R Z5302 u127 127),Z915,Z915⟩,⟨Z1793,Z5864,Z1793,Z1793⟩,⟨(R Z2771 u125 125),(R Z7418 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5318,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1803,(R Z5871 u127 127),Z1803,Z1803⟩,⟨(R u126 Z2813 126),(R Z7439 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u84 Z186 84),Z4241,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,(R Z5480 u127 127),Z1129,Z1129⟩,⟨Z2038,Z6398,Z2038,Z2038⟩,⟨(R u121 Z2962 121),(R Z7674 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4571 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5684 u36 36),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u46 Z2304 46),(R Z6754 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3353⟩,⟨⟨(R u78 Z683 78),Z4868,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1562,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1562,Z1562⟩,⟨(R u121 Z2547 121),(R Z7043 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),(R Z5360 u36 36),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6022 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2843,(R (R Z7475 u80 80) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z302 7),Z4346,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z5508 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2081,Z6502,Z2081,Z2081⟩,⟨(R u121 Z3046 121),(R Z7743 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4637,Z493,Z493⟩,⟨(R Z1363 u28 28),(R (R Z5706 u36 36) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,(R Z6842 u28 28),Z2407,Z2407⟩,Z3397⟩,⟨⟨Z775,(R Z5196 u36 36),Z775,Z775⟩,⟨Z1637,Z5790,Z1637,Z1637⟩,⟨(R Z2612 u116 116),(R Z7196 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u29 29),Z5392,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1928,Z6138,Z1928,Z1928⟩,⟨Z2884,(R (R Z7529 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4475 u36 36) u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,(R (R Z5610 u42 42) u106 106),Z1206,Z1206⟩,⟨Z2193,Z6610,Z2193,Z2193⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7765 u28 28) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4726 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1392,(R (R Z5731 u102 102) u127 127),Z1392,Z1392⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6915 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3449⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5248 u36 36) u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5816 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),(R Z7252 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5451 u36 36),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6302 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2927 u116 116),Z7598,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4527 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),(R (R Z5659 u36 36) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2238 u108 108),(R Z6690 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3315 u127 127),Z7831,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z575,(R Z4841 u36 36),Z575,Z575⟩,⟨(R u84 Z1437 84),(R (R Z5757 u42 42) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6980 u116 116),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3521⟩,⟨⟨Z897,(R (R (R Z5276 u42 42) u106 106) u127 127),Z897,Z897⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5842 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7302 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z947 84),Z5325,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,Z5962,Z1814,Z1814⟩,⟨Z2826,(R (R Z7446 u28 28) u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4274 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5485,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u36 36),Z6414,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7693 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4579 u42 42) u106 106),Z440,Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5692 u36 36) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R (R Z6783 u28 28) u80 80),Z2336,Z2336⟩,Z3372⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),Z4876,(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R Z1574 u29 29),(R (R Z5777 u42 42) u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2560,(R Z7097 u28 28),Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),(R Z5371 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨Z2855,(R (R Z7488 u80 80) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z308 7),Z4362,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z5591 u36 36),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z6522,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),(R Z7749 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z512,Z4659,Z512,Z512⟩,⟨Z1370,(R (R (R Z5710 u42 42) u102 102) u106 106),Z1370,Z1370⟩,⟨Z2415,(R Z6847 u28 28),Z2415,Z2415⟩,Z3417⟩,⟨⟨(R Z781 u14 14),(R (R Z5212 u42 42) u106 106),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R Z1654 u94 94),Z5796,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2623,Z7203,Z2623,Z2623⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1054 93),Z5405,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u46 Z1935 46),Z6166,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7576 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4486 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R (R Z5614 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2202,Z6630,Z2202,Z2202⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7781,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z550,Z4778,Z550,Z550⟩,⟨Z1424,(R Z5739 u102 102),Z1424,Z1424⟩,⟨(R u46 Z2455 46),Z6926,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3472⟩,⟨⟨Z859,(R Z5256 u36 36),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5820,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z7259,Z2665,Z2665⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4195,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5462 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z6322 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7615,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4553 u42 42) u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1239 57),(R (R (R Z5664 u36 36) u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z6710 u116 116),Z2248,Z2248⟩,⟨Z3321,(R Z7842 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4848 u36 36) u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1443,(R (R Z5761 u42 42) u106 106),Z1443,Z1443⟩,⟨Z2507,(R Z6995 u28 28),Z2507,Z2507⟩,Z3530⟩,⟨⟨(R u84 Z903 84),Z5287,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5852 u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2758,(R (R Z7360 u28 28) u116 116),Z2758,Z2758⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,Z5344,Z958,Z958⟩,⟨Z1845,Z5986,Z1845,Z1845⟩,⟨Z2830,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R Z268 u14 14),Z4302,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1146 7),Z5495,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,Z6446,Z2064,Z2064⟩,⟨(R u57 Z3021 57),(R (R Z7728 u108 108) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4587 u42 42) u106 106) u127 127),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1328,(R Z5698 u36 36),Z1328,Z1328⟩,⟨(R (R Z2346 u110 110) u125 125),Z6795,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3378⟩,⟨⟨(R u7 Z714 7),Z4889,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,(R (R Z5781 u42 42) u106 106),Z1584,Z1584⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7150 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3610⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5375 u42 42) u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1914,(R Z6094 u116 116),Z1914,Z1914⟩,⟨Z2864,Z7504,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z314 7),(R Z4422 u36 36),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1191,(R Z5596 u36 36),Z1191,Z1191⟩,⟨(R u121 Z2121 121),(R Z6542 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3079,(R Z7754 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z522,Z4682,Z522,Z522⟩,⟨Z1375,(R (R (R Z5714 u42 42) u102 102) u106 106),Z1375,Z1375⟩,⟨Z2425,(R Z6883 u116 116),Z2425,Z2425⟩,Z3427⟩,⟨⟨Z811,Z5219,Z811,Z811⟩,⟨Z1659,Z5802,Z1659,Z1659⟩,⟨Z2635,Z7218,Z2635,Z2635⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1064 93),Z5410,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1947 u54 54),Z6190,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2907,(R Z7589 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z340 7),(R Z4502 u36 36),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z5626,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2214,Z6650,Z2214,Z2214⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7813 u108 108) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4789 u42 42) u106 106),Z557,Z557⟩,⟨(R u84 Z1428 84),(R Z5744 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2461,(R Z6940 u80 80),Z2461,Z2461⟩,Z3498⟩,⟨⟨Z882,(R (R Z5268 u42 42) u106 106),Z882,Z882⟩,⟨Z1712,Z5825,Z1712,Z1712⟩,⟨Z2677,Z7264,Z2677,Z2677⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4213 u42 42) u106 106),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1114,(R (R Z5467 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z6362 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),(R (R Z7628 u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4559 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1265 121),(R (R (R Z5668 u36 36) u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6727 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3327,(R Z7852 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4860 u42 42) u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z5765 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2524 57),(R Z7000 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3546⟩,⟨⟨Z908,(R Z5297 u127 127),Z908,Z908⟩,⟨(R Z1789 u36 36),Z5860,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2767 u125 125),(R Z7400 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5353 u36 36) u42 42) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6002,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2838,(R Z7456 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4330 u42 42) u106 106),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u71 Z1161 71),Z5500,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z6486 u116 116),Z2076,Z2076⟩,⟨(R u57 Z3031 57),(R Z7736 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4614,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1340 u94 94),(R Z5702 u36 36),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6823,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,Z3385⟩,⟨⟨(R u7 Z722 7),Z4896,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1614,Z1614⟩,⟨(R Z2607 u116 116),(R Z7178 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1044 u29 29),(R (R Z5379 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1922 u69 69) u102 102),Z6118,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R Z2875 u127 127),Z7516,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4441,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R Z5600 u102 102),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R Z6558 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7761 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4706 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1388,(R Z5723 u102 102),Z1388,Z1388⟩,⟨Z2432,Z6905,Z2432,Z2432⟩,Z3441⟩,⟨⟨(R u1 Z825 1),Z5239,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R Z5810 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,(R Z7244 u108 108),Z2656,Z2656⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5437,Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z6226 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,(R (R Z7593 u28 28) u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4515 u42 42) u102 102) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,Z5639,Z1223,Z1223⟩,⟨Z2233,Z6670,Z2233,Z2233⟩,⟨(R u126 Z3303 126),Z7822,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4835,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1432,(R (R Z5753 u42 42) u106 106),Z1432,Z1432⟩,⟨(R u46 Z2469 46),Z6953,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3505⟩,⟨⟨(R Z888 u20 20),(R (R Z5272 u42 42) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5832,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2719,(R (R Z7288 u108 108) u116 116),Z2719,Z2719⟩,Z3725⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4227,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1124 u94 94),(R (R Z5471 u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6382,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4565 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5672 u36 36),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2295,(R Z6744 u108 108),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z4864 u42 42) u106 106),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5769 u42 42) u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z7023 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3551⟩,⟨⟨Z917,Z5305,Z917,Z917⟩,⟨Z1794,Z5866,Z1794,Z1794⟩,⟨(R u126 Z2800 126),(R (R Z7419 u80 80) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5319,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1805,(R Z5872 u127 127),Z1805,Z1805⟩,⟨(R u126 Z2816 126),(R (R Z7440 u80 80) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u84 Z187 84),Z4243,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1132 7),Z5482,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z6402,Z2044,Z2044⟩,⟨(R u121 Z2963 121),(R Z7676 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4575 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5685 u36 36),Z1288,Z1288⟩,⟨Z2306,Z6755,Z2306,Z2306⟩,Z3355⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),Z4869,(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨Z1563,(R (R Z5774 u42 42) u106 106),Z1563,Z1563⟩,⟨(R u121 Z2548 121),(R Z7049 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1007 84),(R (R Z5362 u36 36) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z6026,Z1871,Z1871⟩,⟨Z2848,(R Z7478 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z303 7),Z4347,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1171 71),(R (R Z5587 u36 36) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6506,Z2083,Z2083⟩,⟨(R u121 Z3047 121),(R (R Z7744 u28 28) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z496,Z4639,Z496,Z496⟩,⟨(R Z1364 u28 28),(R (R Z5707 u36 36) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2408,(R Z6843 u28 28),Z2408,Z2408⟩,Z3412⟩,⟨⟨Z777,(R (R Z5198 u42 42) u106 106),Z777,Z777⟩,⟨Z1639,Z5791,Z1639,Z1639⟩,⟨Z2613,(R Z7197 u80 80),Z2613,Z2613⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1050,Z5394,Z1050,Z1050⟩,⟨(R u46 Z1929 46),Z6142,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2885,(R Z7530 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4478 u36 36),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1207 u20 20),(R (R Z5611 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2194,(R Z6614 u108 108),Z2194,Z2194⟩,⟨(R u126 Z3200 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z546,(R Z4727 u127 127),Z546,Z546⟩,⟨Z1393,(R Z5734 u102 102),Z1393,Z1393⟩,⟨(R (R Z2452 u79 79) u127 127),Z6916,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3469⟩,⟨⟨(R u65 Z847 65),(R Z5251 u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5817,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),(R (R Z7253 u28 28) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5452 u36 36),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z6306 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2928,(R Z7603 u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z366 71),(R Z4531 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R (R Z5661 u36 36) u102 102),Z1228,Z1228⟩,⟨(R Z2239 u108 108),(R (R Z6694 u108 108) u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3317,(R Z7837 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z580,(R Z4842 u36 36),Z580,Z580⟩,⟨(R u84 Z1438 84),(R (R Z5758 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6986,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3522⟩,⟨⟨Z899,Z5279,Z899,Z899⟩,⟨(R Z1761 u102 102),Z5844,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3821,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z948 84),(R Z5326 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1815,(R Z5970 u80 80),Z1815,Z1815⟩,⟨Z2827,(R (R Z7447 u28 28) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4275 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5488,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u36 36),Z6422,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z443,(R (R Z4582 u42 42) u106 106),Z443,Z443⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5693 u36 36),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6789 u80 80) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R u7 Z707 7),(R Z4882 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u29 29),(R (R (R Z5778 u42 42) u106 106) u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2576,(R Z7105 u116 116),Z2576,Z2576⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R (R Z5372 u102 102) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1894,Z6074,Z1894,Z1894⟩,⟨Z2857,(R Z7491 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z309 7),(R Z4366 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R Z5593 u36 36),Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z6526 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3060 121),(R (R Z7750 u28 28) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z514,(R Z4671 u127 127),Z514,Z514⟩,⟨Z1372,(R (R (R Z5711 u42 42) u102 102) u106 106),Z1372,Z1372⟩,⟨Z2418,(R Z6865 u108 108),Z2418,Z2418⟩,Z3422⟩,⟨⟨(R Z782 u14 14),Z5214,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5797,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2626,Z7204,Z2626,Z2626⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,Z5406,Z1056,Z1056⟩,⟨Z1937,(R Z6174 u80 80),Z1937,Z1937⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7578 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4490 u36 36),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),(R (R Z5615 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,(R Z6638 u108 108),Z2207,Z2207⟩,⟨Z3231,(R Z7783 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z551,Z4779,Z551,Z551⟩,⟨(R u84 Z1425 84),(R Z5740 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2456 46),(R Z6934 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3475⟩,⟨⟨Z864,(R (R Z5257 u36 36) u127 127),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5821,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z7260,Z2667,Z2667⟩,Z3694⟩⟩,⟨⟨⟨Z141,(R Z4206 u36 36),Z141,Z141⟩,⟨Z1106,(R (R Z5464 u42 42) u106 106),Z1106,Z1106⟩,⟨(R u71 Z2010 71),(R (R Z6334 u80 80) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),(R Z7621 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R (R Z4554 u42 42) u106 106),Z387,Z387⟩,⟨(R u57 Z1244 57),(R (R (R Z5665 u36 36) u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2249,(R Z6716 u80 80),Z2249,Z2249⟩,⟨Z3323,(R (R Z7844 u108 108) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z4849 u42 42) u102 102) u106 106),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5762 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2509 57),(R Z6996 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨(R u84 Z904 84),Z5288,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,(R Z5856 u127 127),Z1765,Z1765⟩,⟨Z2761,(R Z7379 u108 108),Z2761,Z2761⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,Z5346,Z961,Z961⟩,⟨Z1848,(R Z5990 u28 28),Z1848,Z1848⟩,⟨Z2832,(R (R Z7452 u28 28) u80 80),Z2832,Z2832⟩⟩,⟨⟨(R Z269 u14 14),Z4303,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1148 7),Z5496,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2073,Z6458,Z2073,Z2073⟩,⟨(R u57 Z3022 57),(R Z7729 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4591,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1336 u94 94),(R Z5699 u36 36),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6808 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3380⟩,⟨⟨(R u7 Z716 7),Z4891,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1590 93),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7156 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5376 u42 42) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1919 u69 69) u102 102),Z6102,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R Z2872 u127 127),Z7506,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4429 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,(R (R Z5597 u36 36) u127 127),Z1196,Z1196⟩,⟨(R u121 Z2123 121),(R Z6546 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7755 u28 28) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z523,Z4683,Z523,Z523⟩,⟨Z1377,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1377,Z1377⟩,⟨Z2426,(R Z6902 u80 80),Z2426,Z2426⟩,Z3428⟩,⟨⟨(R u1 Z814 1),Z5220,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5804,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,Z7220,Z2637,Z2637⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4009 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1067 93),(R Z5411 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1977,(R Z6194 u28 28),Z1977,Z1977⟩,⟨Z2908,(R Z7590 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z341 7),(R Z4506 u36 36),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z5628,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2226,(R Z6658 u108 108),Z2226,Z2226⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7814 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4803 u42 42) u106 106),Z559,Z559⟩,⟨(R u84 Z1429 84),(R Z5745 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2463,(R Z6941 u80 80),Z2463,Z2463⟩,Z3500⟩,⟨⟨Z884,(R (R Z5269 u42 42) u106 106),Z884,Z884⟩,⟨Z1718,(R Z5827 u127 127),Z1718,Z1718⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7274 u108 108),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4214 u42 42) u106 106),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1118,(R (R Z5468 u42 42) u106 106),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z7630 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4561 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5669 u36 36) u42 42) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6731,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3333⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4861 u42 42) u106 106),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5766 u42 42) u106 106),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u57 Z2525 57),Z7003,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3547⟩,⟨⟨Z909,Z5299,Z909,Z909⟩,⟨(R Z1790 u36 36),(R Z5861 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2769 u125 125),(R Z7411 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),(R Z5355 u36 36),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1867 u116 116),Z6006,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2839,(R (R Z7459 u80 80) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4331 u42 42) u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1163 71),(R Z5502 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u102 102),Z6490,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3032 57),(R (R Z7737 u28 28) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4618 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1341,(R Z5703 u36 36),Z1341,Z1341⟩,⟨Z2401,(R Z6835 u108 108),Z2401,Z2401⟩,Z3386⟩,⟨⟨(R u7 Z723 7),Z4898,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5786 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),Z7179,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5380 u42 42) u106 106),Z1046,Z1046⟩,⟨(R Z1923 u69 69),Z6122,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2876 u127 127),(R Z7524 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4469 u36 36) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R (R Z5607 u102 102) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u106 106),(R (R Z6562 u28 28) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7762 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z541 u79 79),Z4709,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1389,(R Z5727 u102 102),Z1389,Z1389⟩,⟨Z2438,Z6906,Z2438,Z2438⟩,Z3443⟩,⟨⟨(R u1 Z827 1),Z5241,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1677 1),Z5811,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2657,Z7247,Z2657,Z2657⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5443 u36 36) u102 102),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6286 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2924,(R Z7594 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z360,(R Z4519 u102 102),Z360,Z360⟩,⟨Z1224,Z5640,Z1224,Z1224⟩,⟨Z2234,(R Z6674 u108 108),Z2234,Z2234⟩,⟨(R u126 Z3304 126),(R Z7827 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4838 u36 36) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1434 84),(R (R Z5754 u42 42) u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2472,(R Z6961 u28 28),Z2472,Z2472⟩,Z3506⟩,⟨⟨(R u84 Z891 84),(R (R Z5273 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1741,(R Z5836 u127 127),Z1741,Z1741⟩,⟨Z2735,(R Z7289 u108 108),Z2735,Z2735⟩,Z3727⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4229,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1126 u94 94),(R (R (R Z5472 u42 42) u106 106) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6386 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4566 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5673 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2296 46),(R Z6749 u80 80),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3341⟩,⟨⟨(R u78 Z632 78),(R (R Z4865 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,(R (R Z5770 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z7025 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3563⟩,⟨⟨Z932,Z5310,Z932,Z932⟩,⟨Z1796,(R Z5867 u127 127),Z1796,Z1796⟩,⟨(R u126 Z2803 126),(R (R Z7421 u80 80) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),Z5321,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1808,Z5954,Z1808,Z1808⟩,⟨(R Z2821 u102 102),(R Z7443 u80 80),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z189,(R Z4251 u127 127),Z189,Z189⟩,⟨(R u7 Z1135 7),Z5483,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u36 36),Z6406,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7688 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4577 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R (R Z5686 u36 36) u127 127),Z1296,Z1296⟩,⟨Z2310,(R Z6760 u108 108),Z2310,Z2310⟩,Z3357⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),Z4873,(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨Z1571,(R (R Z5775 u42 42) u106 106),Z1571,Z1571⟩,⟨(R u121 Z2550 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1877,Z6046,Z1877,Z1877⟩,⟨Z2852,(R Z7482 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z304 7),Z4358,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5588 u36 36) u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6510,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z7747 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z499,(R Z4647 u127 127),Z499,Z499⟩,⟨(R Z1365 u28 28),(R (R (R Z5708 u42 42) u102 102) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2409,(R (R Z6844 u28 28) u108 108),Z2409,Z2409⟩,Z3413⟩,⟨⟨(R Z779 u14 14),Z5200,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1641,Z5793,Z1641,Z1641⟩,⟨Z2619,(R (R Z7198 u80 80) u108 108),Z2619,Z2619⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),(R Z5396 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1931,(R Z6154 u108 108),Z1931,Z1931⟩,⟨Z2888,(R (R Z7562 u108 108) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z334,(R Z4483 u36 36),Z334,Z334⟩,⟨(R u84 Z1209 84),(R (R Z5612 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2196,(R Z6622 u116 116),Z2196,Z2196⟩,⟨(R u126 Z3201 126),(R Z7772 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z547,(R Z4730 u127 127),Z547,Z547⟩,⟨(R u84 Z1422 84),(R Z5736 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6917 u80 80),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3470⟩,⟨⟨(R u65 Z849 65),(R Z5253 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5818,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4046 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5454 u42 42) u102 102) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2929 u116 116),Z7604,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4543 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,(R (R (R Z5662 u36 36) u102 102) u127 127),Z1232,Z1232⟩,⟨(R Z2240 u108 108),(R Z6698 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3318,(R (R Z7838 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z586,(R Z4846 u36 36),Z586,Z586⟩,⟨Z1439,(R (R Z5759 u42 42) u106 106),Z1439,Z1439⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6992 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3524⟩,⟨⟨(R u84 Z901 84),Z5282,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u106 106),(R Z5846 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2748,Z7337,Z2748,Z2748⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z950 84),(R Z5340 u36 36),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1816,Z5974,Z1816,Z1816⟩,⟨Z2828,(R (R Z7448 u28 28) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4278,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5489,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R Z6434 u108 108),Z2061,Z2061⟩,⟨(R u57 Z3019 57),(R Z7696 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z454,(R (R Z4583 u42 42) u106 106),Z454,Z454⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5695 u36 36),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6793,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3375⟩,⟨⟨(R u7 Z710 7),Z4886,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1580 93),(R (R Z5779 u42 42) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7112,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5373 u42 42) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1897,Z6078,Z1897,Z1897⟩,⟨Z2858,Z7493,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z310 7),(R Z4367 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1184,(R Z5594 u36 36),Z1184,Z1184⟩,⟨(R u57 Z2102 57),Z6530,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3069 u127 127),(R (R Z7752 u28 28) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z515,Z4679,Z515,Z515⟩,⟨Z1373,(R (R (R Z5712 u42 42) u102 102) u106 106),Z1373,Z1373⟩,⟨Z2420,(R (R Z6879 u108 108) u116 116),Z2420,Z2420⟩,Z3424⟩,⟨⟨Z783,Z5215,Z783,Z783⟩,⟨(R (R Z1656 u80 80) u94 94),Z5799,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2632,Z7215,Z2632,Z2632⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1058 93),(R Z5407 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u46 Z1939 46),Z6182,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7587,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4494 u36 36),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2210,Z6642,Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7796 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z553,Z4781,Z553,Z553⟩,⟨Z1426,(R Z5741 u102 102),Z1426,Z1426⟩,⟨(R u46 Z2458 46),(R Z6937 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3489⟩,⟨⟨Z873,(R (R (R Z5258 u42 42) u102 102) u106 106),Z873,Z873⟩,⟨(R u65 Z1704 65),Z5823,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R Z7261 u108 108),Z2668,Z2668⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4207 u36 36),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,(R (R Z5465 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R (R Z6342 u80 80) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4555 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z5666 u36 36) u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2252,Z6720,Z2252,Z2252⟩,⟨Z3325,(R (R Z7849 u108 108) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4858 u102 102) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5763 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2512 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩,⟨⟨(R u84 Z905 84),Z5289,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1787 u36 36),Z5857,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,(R Z7398 u80 80),Z2764,Z2764⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z5347,Z969,Z969⟩,⟨Z1851,Z5994,Z1851,Z1851⟩,⟨Z2834,(R Z7454 u80 80),Z2834,Z2834⟩⟩,⟨⟨Z270,(R Z4311 u127 127),Z270,Z270⟩,⟨(R u7 Z1149 7),Z5497,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,(R Z6478 u108 108),Z2074,Z2074⟩,⟨(R u57 Z3029 57),(R Z7732 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z469,Z4599,Z469,Z469⟩,⟨(R Z1337 u94 94),(R Z5700 u36 36),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6814 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3382⟩,⟨⟨(R u7 Z719 7),Z4892,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5783 u42 42) u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2596,(R Z7172 u116 116),Z2596,Z2596⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5377 u42 42) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z6110 u80 80),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R Z2873 u127 127),(R Z7508 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4430 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1197,Z1197⟩,⟨(R u121 Z2125 121),(R Z6550 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7757 u28 28) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z529,(R Z4690 u127 127),Z529,Z529⟩,⟨Z1379,(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),Z1379,Z1379⟩,⟨Z2428,Z6903,Z2428,Z2428⟩,Z3430⟩,⟨⟨(R u1 Z817 1),(R Z5235 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5806 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R Z7223 u108 108),Z2651,Z2651⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4010 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u69 69),Z5415,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1981 7),Z6202,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2913,(R Z7591 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4510 u36 36) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z5632,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2228,Z6662,Z2228,Z2228⟩,⟨(R u126 Z3301 126),(R Z7817 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z561,(R (R Z4828 u42 42) u106 106),Z561,Z561⟩,⟨Z1430,(R Z5750 u102 102),Z1430,Z1430⟩,⟨(R u46 Z2465 46),(R (R Z6944 u80 80) u116 116),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3501⟩,⟨⟨(R Z885 u20 20),(R (R Z5270 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5829,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7276 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4215 u42 42) u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1121,(R (R Z5469 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6374,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z7631,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4562 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5670 u36 36) u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u36 36),(R Z6733 u80 80),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3335⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R (R Z4862 u42 42) u106 106),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5767 u42 42) u106 106) u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2530,Z7016,Z2530,Z2530⟩,Z3548⟩,⟨⟨Z910,Z5301,Z910,Z910⟩,⟨Z1792,(R Z5862 u127 127),Z1792,Z1792⟩,⟨(R Z2770 u125 125),(R (R Z7413 u28 28) u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),(R Z5356 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6014 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2840,(R (R Z7470 u80 80) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z290 78),Z4334,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1165 71),Z5506,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u102 102),(R Z6494 u28 28),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3033 57),(R Z7740 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4627,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1358,(R (R Z5704 u36 36) u127 127),Z1358,Z1358⟩,⟨Z2402,(R Z6839 u28 28),Z2402,Z2402⟩,Z3388⟩,⟨⟨(R u7 Z725 7),Z4901,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5787 u42 42) u106 106) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),(R (R Z7192 u28 28) u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u29 29),(R (R (R Z5381 u42 42) u106 106) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1925,Z6126,Z1925,Z1925⟩,⟨(R Z2877 u127 127),(R Z7526 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4473 u36 36) u42 42) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1204 u20 20),(R (R Z5608 u42 42) u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2189,(R Z6566 u28 28),Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R (R Z7763 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z543,Z4711,Z543,Z543⟩,⟨Z1390,(R Z5728 u102 102),Z1390,Z1390⟩,⟨(R Z2449 u79 79),Z6908,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3445⟩,⟨⟨(R u65 Z840 65),Z5244,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5812,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z7248 u28 28),Z2658,Z2658⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R (R Z5444 u36 36) u42 42) u106 106),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6294 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2925 u116 116),(R (R Z7595 u28 28) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4521 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z5647,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2236 u108 108),Z6678,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3305 126),(R (R Z7828 u108 108) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4839 u36 36) u42 42) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1435 84),(R (R Z5755 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2488,Z6965,Z2488,Z2488⟩,Z3517⟩,⟨⟨(R u84 Z892 84),(R (R Z5274 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,(R Z5837 u127 127),Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7292 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3729⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4231,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1127 u94 94),Z5473,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2024,Z6390,Z2024,Z2024⟩,⟨(R u121 Z2957 121),(R Z7651 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4567 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R Z5679 u36 36) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),Z6751,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3351⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z4866 u42 42) u106 106),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1559,(R (R Z5771 u42 42) u106 106),Z1559,Z1559⟩,⟨(R u121 Z2542 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3564⟩,⟨⟨Z935,(R Z5315 u36 36),Z935,Z935⟩,⟨Z1797,(R Z5868 u127 127),Z1797,Z1797⟩,⟨(R u126 Z2807 126),(R Z7423 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31408 ok31408)
