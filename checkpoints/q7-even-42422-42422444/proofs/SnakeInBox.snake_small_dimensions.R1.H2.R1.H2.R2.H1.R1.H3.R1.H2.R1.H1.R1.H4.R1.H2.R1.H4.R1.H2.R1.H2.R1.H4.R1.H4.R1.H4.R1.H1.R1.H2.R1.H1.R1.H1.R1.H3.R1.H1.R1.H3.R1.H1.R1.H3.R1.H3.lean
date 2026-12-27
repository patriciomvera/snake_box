import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s40813 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 702645110793535512) (lf 8781587036667273412678) (lf 90117)) (node (lf 90068884532267570048622602) (lf 14362165334) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7584096337) (lf 954868680159297600) (lf 7584096337) (lf 7584096337)) (node (lf 2056371) (lf 1130534363923857512) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 918817893981454360) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025196665124454420) (lf 954857685043019820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 6272559594774731063308) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 9150395794262824747036) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 954862083089530932) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130514566271811592) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 8191048005539336503318) (lf 3244351) (lf 3244351))) (node (node (lf 10537312397) (lf 126455380754476) (lf 10537312397) (lf 10537312397)) (node (lf 7047159879) (lf 963870382929657910) (lf 7047159879) (lf 7047159879)) (node (lf 8121098345) (lf 1130517866685792292) (lf 8121098345) (lf 8121098345)) (node (lf 3391859) (lf 8781505954281794551846) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 10201415704) (lf 8781650092559614853200) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 16643981418) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 8486511185782886891584) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 7969669054559328321544) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 1035911484024766488) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 8486511174787770613804) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 1035945569153761366) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 7305604284502109274124) (lf 3211543) (lf 3211543))) (node (node (lf 1253401) (lf 837755299711893532) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 1116991671688183860) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 1130514566540247052) (lf 7181459523) (lf 7181459523)) (node (lf 3293515) (lf 7674728322658879438870) (lf 3293515) (lf 3293515))) (node (node (lf 15033663640) (lf 102266795671606) (lf 15033663640) (lf 15033663640)) (node (lf 50032947060803) (lf 9150666024534118629430) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164155175485482) (lf 1130511270018580522) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3441021) (lf 7674737340853250474026) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 7822230218754297856024) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 7822239236948668891180) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 8265105227498765598796) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712122584) (lf 7305766411889671651336) (lf 16712122584) (lf 16712122584))) (node (node (lf 12013756563) (lf 112160655638556) (lf 12013756563) (lf 12013756563)) (node (lf 4362510361) (lf 8264961099116549947444) (lf 4362510361) (lf 4362510361)) (node (lf 136903762026649) (lf 1035951066711900256) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178789) (lf 7969876222341210996748) (lf 3178789) (lf 3178789))) (node (node (lf 10268876937) (lf 954848890023739420) (lf 10268876937) (lf 10268876937)) (node (lf 14161600707) (lf 8264979114614571089974) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7969849208440028119066) (lf 3359067) (lf 3359067))) (node (node (lf 15235080355) (lf 123157785346106) (lf 15235080355) (lf 15235080355)) (node (lf 12249124496039062568972) (lf 8486457139288823463994) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856946257) (lf 1130525564072607792) (lf 62129856946257) (lf 62129856946257)) (node (lf 11543085063) (lf 8781623053369664536624) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 10201669764) (lf 8855256894083166552088) (lf 10201669764) (lf 10201669764)) (node (lf 3959857203) (lf 7822284272944942678060) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1080976068272013388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640521278) (lf 8560181037701221892104) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117110136283283) (lf 774704903854850076) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455803985946) (lf 7896071253637961613364) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305037) (lf 138001460928574) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 7674701299961603538964) (lf 3244337) (lf 3244337))) (node (node (lf 10470252690) (lf 9150593952646429409308) (lf 10470252690) (lf 10470252690)) (node (lf 954875284410613892) (lf 918834385582129206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 1130496975293464602) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424615) (lf 7674701308757696561188) (lf 3424615) (lf 3424615))) (node (node (lf 1368103) (lf 13690945612) (lf 1368103) (lf 1368103)) (node (lf 990906280989720716) (lf 9150593969139103825978) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132506722107568) (lf 1130517868967493702) (lf 132506722107568) (lf 132506722107568)) (node (lf 1008922871206674443) (lf 7674737355146901635140) (lf 1008922871206674443) (lf 1008922871206674443))))) (node (node (node (node (lf 286727) (lf 9150287705672744402968) (lf 8560289158177139441734) (lf 286727)) (node (lf 11544125602) (lf 15435874394) (lf 11544125602) (lf 11544125602)) (node (lf 15101206733) (lf 8855392024062220468288) (lf 15101206733) (lf 15101206733)) (node (lf 1126035161941164210) (lf 7674476113383164837896) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112161729912964) (lf 954846689926742040) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517749035156) (lf 8855392013067104190508) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777753) (lf 9150621005030519259220) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765))) (node (node (lf 84023517438318590189256710) (lf 7896026204447548293148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592315) (lf 8855392017465150701620) (lf 4362592315) (lf 4362592315)) (node (lf 193520556769360) (lf 1130531058946473992) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375425) (lf 7969741119849947774998) (lf 3375425) (lf 3375425))) (node (node (lf 990878240020267148) (lf 100067638165556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047094341) (lf 1035927976699183158) (lf 7047094341) (lf 7047094341)) (node (lf 16712081641) (lf 1130500274633703462) (lf 16712081641) (lf 16712081641)) (node (lf 3252619) (lf 7674737338654227218470) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 6715389545532692463640) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 963886882651390098) (lf 1035933474525855808) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130775) (lf 7674584199774221926408) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 8486511163792654336024) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 1035922479409578028) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426865689) (lf 1117010363385987158) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326231) (lf 7969732107153134878732) (lf 3326231) (lf 3326231))) (node (node (lf 1677910025) (lf 7822284264148849655836) (lf 1677910025) (lf 1677910025)) (node (lf 1441187619047702576) (lf 9150593965840568942644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859747) (lf 1130534357749841932) (lf 1859747) (lf 1859747)) (node (lf 3490125) (lf 7969885235038023893014) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (node (lf 12175328511995280900106) (lf 8265006138411358617658) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7584194637) (lf 1130522265135022122) (lf 7584194637) (lf 7584194637)) (node (lf 3359103) (lf 8560262121186212380714) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 8486313005409049673752) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 8855256905078282829868) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 1008918473160212556) (lf 121510330671253) (lf 121510330671253)) (node (lf 958573) (lf 8560145008904202862600) (lf 958573) (lf 958573))) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (node (lf 1405158271735988248) (lf 9150404814656219037748) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 9150593986187843240088) (lf 1117015860944126048) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3227943) (lf 8560262104693537964044) (lf 3227943) (lf 3227943))) (node (node (lf 972861642219094152) (lf 8265105201110486532124) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 9150422830154240180278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1130496975025029142) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490139) (lf 8781541976481743814682) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 963872580879171642) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 891817187676307518) (lf 62129454063665) (lf 62129454063665)) (node (lf 15435874315) (lf 7674728344649111994430) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1245321) (lf 9150422813661565763608) (lf 1245321) (lf 1245321)) (node (lf 12148170915) (lf 864785693569187884) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 8265105231896812109908) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 7969930263337716285448) (lf 3219847) (lf 3219847))) (node (node (lf 117108257235077) (lf 8855211860285916020764) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078634) (lf 864790091615698996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832738461) (lf 138004682154094) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 7969876226739257507860) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 1080949679992946716) (lf 1286173) (lf 1286173)) (node (lf 14430036163) (lf 8855355989767643299894) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 8191246171619522560036) (lf 3359083) (lf 3359083))) (node (node (lf 88859811120685952352403462) (lf 131955086458956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1958097) (lf 1080966172667363386) (lf 1958097) (lf 1958097)) (node (lf 974931) (lf 1130525565817438282) (lf 974931) (lf 974931)) (node (lf 7114276875) (lf 8781541999571487998020) (lf 7114276875) (lf 7114276875))))) (node (node (node (node (lf 548875) (lf 102264782405656) (lf 8560226109981379395658) (lf 548875)) (node (lf 1417261) (lf 126458870415456) (lf 1417261) (lf 1417261)) (node (lf 131956429430988) (lf 8486466149786613104704) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023543) (lf 7010429355525432049672) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 8855392002071987912728) (lf 385041) (lf 385041)) (node (lf 3691405351) (lf 963864885371519020) (lf 3691405351) (lf 3691405351)) (node (lf 48934106603545) (lf 1035945568885227606) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 8191020978444014092300) (lf 3211535) (lf 3211535))) (node (node (lf 118207768879251) (lf 8855256896282189807644) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341791) (lf 8486466143189543338036) (lf 4228341791) (lf 4228341791)) (node (lf 15101321425) (lf 1130488178260787212) (lf 15101321425) (lf 15101321425)) (node (lf 3227975) (lf 7231979443291280621590) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (node (lf 7046995977) (lf 8486511180285328752694) (lf 7046995977) (lf 7046995977)) (node (lf 59930564976683) (lf 1130512369261789222) (lf 59930564976683) (lf 59930564976683)) (node (lf 3449251) (lf 8191327237512327004198) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 774702704831594520) (lf 4630585349) (lf 4630585349)) (node (lf 96768634421388) (lf 8264952087519248678956) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544308436063486623764) (lf 1116998268758081600) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577650871) (lf 7674593206973476683784) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 1035911484293300248) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220062870) (lf 1116987273641803820) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 1080987063388209242) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 7674611223571009454092) (lf 3277083) (lf 3277083))) (node (node (lf 5972893717) (lf 864776897476165660) (lf 5972893717) (lf 5972893717)) (node (lf 5033730115) (lf 1080962874132480052) (lf 5033730115) (lf 5033730115)) (node (lf 15638225061) (lf 1130494775867523092) (lf 15638225061) (lf 15638225061)) (node (lf 3424597) (lf 8191327228716233981974) (lf 3424597) (lf 3424597))) (node (node (lf 3422904355) (lf 12214681654) (lf 3422904355) (lf 3422904355)) (node (lf 13691871426) (lf 9150449853951027707962) (lf 13691871426) (lf 13691871426)) (node (lf 62129856929895) (lf 855780694075883568) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473791) (lf 7969876242132420296752) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221798021) (lf 6863008534118911098904) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333678096) (lf 7896044227642150830124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 990909030104334484) (lf 1117004865827717196) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413))) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399003) (lf 837768492777685044) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909905995) (lf 9150666050922397696102) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 7969669061156398088212) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 1008892084881145884) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704818693) (lf 864791190053584950) (lf 5704818693) (lf 5704818693)) (node (lf 108203214782563847118798886) (lf 1130512368188047382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 8781623041275036631066) (lf 3375457) (lf 3375457))) (node (node (lf 99517413499043) (lf 12885639232) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510062301381) (lf 1008908577555562554) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312604388730732592) (lf 1130522266477199422) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 98962086723595) (lf 7969885257028256448574) (lf 98962086723595) (lf 98962086723595)))) (node (node (node (lf 614411) (lf 864774698452910104) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 7896125292435443646508) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 9150548947436481200212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 8191327221019652587528) (lf 3285391) (lf 3285391))) (node (node (lf 117110136348821) (lf 7084360458003596869660) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575931) (lf 7896125296833490157620) (lf 4362575931) (lf 4362575931)) (node (lf 6510338139) (lf 1130488177992351752) (lf 6510338139) (lf 6510338139)) (node (lf 3309881) (lf 7674755343157132083220) (lf 3309881) (lf 3309881))) (node (node (lf 10478020865789331144716) (lf 100067101294636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 126458200121538) (lf 8265096208204882935862) (lf 126458200121538) (lf 126458200121538)) (node (lf 8781695141208057757862) (lf 1130531060154433562) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506539) (lf 8781623046772594769956) (lf 3506539) (lf 3506539))) (node (node (lf 126456052375714) (lf 123159530176596) (lf 126456052375714) (lf 126456052375714)) (node (lf 1827015) (lf 7896125303430559924288) (lf 1827015) (lf 1827015)) (node (lf 679987) (lf 1130525566220091472) (lf 679987) (lf 679987)) (node (lf 1117015860944044043) (lf 8781587035567761784900) (lf 1117015860944044043) (lf 1117015860944044043))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117657945423896) (lf 8191327260602071187536) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 15435907174) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 1035933474257322048) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 7010438362724686807048) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961448981879765155846) (lf 8486466127796380549144) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 34638307680295) (lf 1035922479141044268) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901719) (lf 8486511197877514797142) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 7453160222693544607756) (lf 3326223) (lf 3326223))) (node (node (lf 117657945956498) (lf 7896044218846057807900) (lf 117657945956498) (lf 117657945956498)) (node (lf 105565935583414) (lf 1008905279020679220) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101272273) (lf 792710508083281932) (lf 15101272273) (lf 15101272273)) (node (lf 3408201) (lf 8191210135125922136086) (lf 3408201) (lf 3408201))) (node (node (lf 15100780697) (lf 126455917625396) (lf 15100780697) (lf 15100780697)) (node (lf 7047159817) (lf 1035927976967716918) (lf 7047159817) (lf 7047159817)) (node (lf 13355938164705535475786) (lf 1130525563401519142) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3219847) (lf 7969786166841337839658) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 9150359763266782461976) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 9150395803058917769260) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237843) (lf 954875278302806092) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121032793) (lf 7231916385199915925512) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 7527091336166825705524) (lf 8120623157) (lf 8120623157)) (node (lf 123709622509721) (lf 1117019159478976602) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391773) (lf 7231979437793722482700) (lf 3391773) (lf 3391773))) (node (node (lf 119307280507029) (lf 9150503880653881835548) (lf 119307280507029) (lf 119307280507029)) (node (lf 13356277955) (lf 7527109351664846848054) (lf 13356277955) (lf 13356277955)) (node (lf 15571108004) (lf 1130512368053829652) (lf 15571108004) (lf 15571108004)) (node (lf 3359063) (lf 7010510430214329516058) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 112162668904506) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 8486421110491804434490) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 1130514568956166192) (lf 61030076833839) (lf 61030076833839)) (node (lf 85767946993675) (lf 7969930285327948841008) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 319495) (lf 819738701105381400) (lf 319495) (lf 319495)) (node (lf 16107700401) (lf 837764095804915756) (lf 16107700401) (lf 16107700401)) (node (lf 52232775720983) (lf 9150593979034708475980) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986733119) (lf 8781532959386884407304) (lf 7986733119) (lf 7986733119))) (node (node (lf 99516071190675) (lf 7084324429206577840156) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576050203) (lf 8855274923874838855732) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 137999045009434) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 7969786154746709934100) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957988797898440714) (lf 1116978477548650524) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14295867589) (lf 8855301946572114755638) (lf 14295867589) (lf 14295867589)) (node (lf 131407277777095) (lf 1130525562327777302) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 7010555471708161441828) (lf 3490145) (lf 3490145))) (node (node (lf 12148121765) (lf 131954281152576) (lf 12148121765) (lf 12148121765)) (node (lf 990906280989769924) (lf 1116994970223067194) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507124957392) (lf 1130534361105285182) (lf 132507124957392) (lf 132507124957392)) (node (lf 102261695397899) (lf 8191327250706466537534) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 81000833945388945089052676) (lf 7896125281440327368728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 918828889097732140) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 1080980466318393428) (lf 135804653068439) (lf 135804653068439)) (node (lf 3482023) (lf 5534689831825006821388) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957885309074) (lf 8264952078723155656732) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575925) (lf 918833287144243252) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1130500272620437512) (lf 6376054815) (lf 6376054815)) (node (lf 3473723) (lf 8191327227616722354196) (lf 3473723) (lf 3473723))) (node (node (lf 14832345243) (lf 116559775957036) (lf 14832345243) (lf 14832345243)) (node (lf 4765294601) (lf 9150539923744552026166) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 1130500274499485732) (lf 1908841) (lf 1908841)) (node (lf 3457393) (lf 7674701309857208188966) (lf 3457393) (lf 3457393))) (node (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 918839884214009920) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 1071975466422616152) (lf 2023635) (lf 2023635)) (node (lf 6715317487938654404632) (lf 8781650085962545086532) (lf 6715317487938654404632) (lf 6715317487938654404632)))))) (node (node (node (node (node (lf 155653) (lf 8486204919017992585240) (lf 8191327255104513048646) (lf 155653)) (node (lf 90068884532267569981440010) (lf 131955757547606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223377) (lf 8265096213702441074752) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 5460866824533992112136) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 8855355973274968883224) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 8265096202707324796972) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 9150593983432754987092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 6493920523659648335884) (lf 3227913) (lf 3227913))) (node (node (lf 47830836387863) (lf 6863008536317934354460) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 8265096207105371308084) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 1130517864806744072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277119) (lf 6272640665065582018582) (lf 3277119) (lf 3277119))) (node (node (lf 14832345237) (lf 11543593004) (lf 14832345237) (lf 14832345237)) (node (lf 5973270537) (lf 8855401025763917086774) (lf 5973270537) (lf 5973270537)) (node (lf 16175145191) (lf 1130525563267301412) (lf 16175145191) (lf 16175145191)) (node (lf 3424627) (lf 7305793449980110340134) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 131951596797976) (lf 8781695128555888640080) (lf 1597587)) (node (lf 97318390292645) (lf 136355548954736) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1008911876761583680) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 6272586614173472079880) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 83569997987864) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 1008900881645305900) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 8855473100950141190230) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227927) (lf 7674539165976971395084) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 8855274910680699322396) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356260913) (lf 8486511179185817124916) (lf 35738356260913) (lf 35738356260913)) (node (lf 7181459491) (lf 936825696159399948) (lf 7181459491) (lf 7181459491)) (node (lf 3342667) (lf 7969876227838769135638) (lf 3342667) (lf 3342667))) (node (node (lf 15033958556) (lf 105565330604086) (lf 15033958556) (lf 15033958556)) (node (lf 58829979623499) (lf 7822284280641524072506) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194667) (lf 1130512369530224682) (lf 7584194667) (lf 7584194667)) (node (lf 3473789) (lf 8781541985277836836906) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074084997) (lf 7896017195049270280216) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 819749696221659180) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 8486466156383682871372) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708339416) (lf 7453340364479616499720) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 8120705077) (lf 8486322028001467220020) (lf 8120705077) (lf 8120705077)) (node (lf 136904298930329) (lf 8855473106447699329120) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195173) (lf 8191246158425383026700) (lf 3195173) (lf 3195173))) (node (node (lf 14563877013) (lf 8855392004271011168284) (lf 14563877013) (lf 14563877013)) (node (lf 15235342531) (lf 8486340043499488362550) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 1130488178931875862) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 8191210137324945391642) (lf 3391835) (lf 3391835))) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531337228) (lf 954865382698156090) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856946225) (lf 1044931878425788464) (lf 62129856946225) (lf 62129856946225)) (node (lf 11543085067) (lf 8781695110963702595632) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 10201669764) (lf 9150404799263056248856) (lf 10201669764) (lf 10201669764)) (node (lf 3959873587) (lf 864785692495446060) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1117004865827848268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014103650366) (lf 8781541966586139164680) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 99516339658901) (lf 8264916049926136627228) (lf 99516339658901) (lf 99516339658901)) (node (lf 11584825526706189451290) (lf 864790090541957172) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101304989) (lf 138001997799494) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 8191210134026410508308) (lf 3309873) (lf 3309873))) (node (node (lf 12483526811) (lf 1035913683316555804) (lf 12483526811) (lf 12483526811)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1130500273828397082) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 7969849213937586257956) (lf 3457383) (lf 3457383))) (node (node (lf 10846928735012479320070) (lf 123158993305676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712331) (lf 1035930175990972474) (lf 1712331) (lf 1712331)) (node (lf 958563) (lf 1130525565549002822) (lf 958563) (lf 958563)) (node (lf 116555346771979) (lf 7969885260326791331908) (lf 116555346771979) (lf 116555346771979))))) (node (node (node (node (lf 548871) (lf 94568200896536) (lf 8781650087062056714310) (lf 548871)) (node (lf 12483657899) (lf 868442) (lf 12483657899) (lf 12483657899)) (node (lf 16174948557) (lf 9150539929242110165056) (lf 16174948557) (lf 16174948557)) (node (lf 991349) (lf 7969624018563054534664) (lf 991349) (lf 991349))) (node (node (lf 112161730035853) (lf 8265096191712208519192) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148048020) (lf 9150539918246993887276) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348821) (lf 1080980466318524500) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546404981246148614) (lf 8264961085922410414108) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592311) (lf 9150539922645040398388) (lf 4362592311) (lf 4362592311)) (node (lf 123710025212121) (lf 1130534357481406472) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408193) (lf 8781397859094644441110) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 102266661453876) (lf 2080595991) (lf 2080595991)) (node (lf 5436383241) (lf 100062672404534) (lf 5436383241) (lf 5436383241)) (node (lf 136355549880550) (lf 855775196517744678) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375481) (lf 7969885243834116915238) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 7527046284777389129752) (lf 872488965) (lf 872488965)) (node (lf 96768634470564) (lf 7822230229749414133804) (lf 96768634470564) (lf 96768634470564)) (node (lf 1744981) (lf 8855473088855513284672) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 7969732104954111623176) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 1008889886529028120) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 8855473077860397006892) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 9150666042126304673878) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 8191102043237306908684) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 864776896402423836) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575601) (lf 1035926877456089140) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 1130485979774369812) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 7674755344256643710998) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 12214550582) (lf 2617548835) (lf 2617548835)) (node (lf 12175328519691929477130) (lf 8486367067296275890234) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7584194605) (lf 1130525563669954602) (lf 7584194605) (lf 7584194605)) (node (lf 3383707) (lf 7969849220534656024624) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 810731502924365848) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 9150404810258172526636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573217476) (lf 1035940071327088716) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958525) (lf 8781505937789120135176) (lf 958525) (lf 958525))) (node (node (lf 29139004497941) (lf 126454307012636) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405189058732671000) (lf 7084387492795500675124) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1117012018962530456) (lf 9150666047623862812768) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3260711) (lf 8781650055176219508748) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 8486466129995403804700) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 1130500273559961622) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539291) (lf 8560226083593100328986) (lf 3539291) (lf 3539291))) (node (node (lf 10773132750418740527108) (lf 112163071557696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121509793849541) (lf 8486466146488078221370) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992464) (lf 1130512370872401982) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 868359) (lf 7969876249829001691198) (lf 868359) (lf 868359)))) (node (node (node (lf 106507) (lf 7527136356769936703512) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 8855301941074556616748) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 8486466160781729382484) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 8191291192222633558024) (lf 3227907) (lf 3227907))) (node (node (lf 117110136316053) (lf 9150359765465805717532) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998078618) (lf 8855301945472603127860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927826794610844) (lf 1130480481410842632) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178809) (lf 7674737328758622568468) (lf 3178809) (lf 3178809))) (node (node (lf 15944730714125) (lf 1116978477548781596) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503777987) (lf 9150503894947532996662) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 1130517866014703642) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 7969903257133114802212) (lf 3391851) (lf 3391851))) (node (node (lf 127005875298467) (lf 136353133035596) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663175) (lf 1116994970223198266) (lf 1663175) (lf 1663175)) (node (lf 974899) (lf 1130534361910591562) (lf 974899) (lf 974899)) (node (lf 131948912263179) (lf 7969930296323065118788) (lf 131948912263179) (lf 131948912263179))))) (node (node (node (node (lf 286739) (lf 105563317338136) (lf 8781587038866296668234) (lf 286739)) (node (lf 26941055131685) (lf 15033253984) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 963875880487796800) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 7674512142180183867400) (lf 991351) (lf 991351))) (node (node (lf 385035) (lf 9150539907251877609496) (lf 385035) (lf 385035)) (node (lf 4228309031) (lf 8855401020266358947884) (lf 4228309031) (lf 4228309031)) (node (lf 6510288983) (lf 117654858448982) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 8559955859918876213260) (lf 3244303) (lf 3244303))) (node (node (lf 118209782161559) (lf 9150404801462079504412) (lf 118209782161559) (lf 118209782161559)) (node (lf 96111964126363120197550110) (lf 963869283418030132) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890961617) (lf 1130493675819008012) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260743) (lf 7453340372176197894166) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 117659824472116) (lf 6375596055) (lf 6375596055)) (node (lf 7047159889) (lf 1008906379203444790) (lf 7047159889) (lf 7047159889)) (node (lf 61030076801099) (lf 1130514568285077542) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473785) (lf 8560262118987189125158) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 8486276976612030644248) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 8486313016404165951532) (lf 3288719403) (lf 3288719403)) (node (lf 102762974708232082422267924) (lf 9150666030031676768320) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1117028512710705334) (lf 7969741112153366380552) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10134659219) (lf 8855473066865280729112) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9150666019036560490540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 1117015860944044122) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 7969759128750899150860) (lf 3293467) (lf 3293467))) (node (node (lf 5972893705) (lf 8855301932278463594524) (lf 5972893705) (lf 5972893705)) (node (lf 5033746499) (lf 1116991671688314932) (lf 5033746499) (lf 5033746499)) (node (lf 15235326117) (lf 1130496974890811412) (lf 15235326117) (lf 15235326117)) (node (lf 3473749) (lf 8560262110191096102934) (lf 3473749) (lf 3473749))) (node (node (lf 6644129827) (lf 131953610063926) (lf 6644129827) (lf 6644129827)) (node (lf 1679437) (lf 7896125300132025040954) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 1130507971886301232) (lf 7584211051) (lf 7584211051)) (node (lf 3506559) (lf 7674737344151785357360) (lf 3506559) (lf 3506559)))) (node (node (node (lf 7231862348606289805445) (lf 7527091320773662916632) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132504104607917) (lf 837764094731173932) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573102740) (lf 8486511192379956658252) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2048220) (lf 7969876220142187741192) (lf 2048220) (lf 2048220))) (node (node (lf 83417800140907063963435012) (lf 6641602571436743295004) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064422427) (lf 8264979113515059462196) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909840411) (lf 1117024657037197418) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7969732111551181389844) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 1035913683048022044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 8265006136212335362102) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 1130514567211335702) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408225) (lf 7969741127546529169444) (lf 3408225) (lf 3408225))) (node (node (lf 11611185315) (lf 123158187999296) (lf 11611185315) (lf 11611185315)) (node (lf 114912724033677) (lf 1035930175722438714) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074449) (lf 1130525565012131902) (lf 132507192074449) (lf 132507192074449)) (node (lf 1008905279020367883) (lf 8560181067388035842110) (lf 1008905279020367883) (lf 1008905279020367883)))) (node (node (node (lf 1155085) (lf 8855301930079440338968) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 918828888023990316) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 1008922871206723668) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 8560262102494514708488) (lf 3293443) (lf 3293443))) (node (node (lf 117110136283269) (lf 7527082315773431414812) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124085) (lf 918833286070501428) (lf 4094124085) (lf 4094124085)) (node (lf 6510338135) (lf 1130493675550572552) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 7969930269934786052116) (lf 3359035) (lf 3359035))) (node (node (lf 1279055281468375052) (lf 102266124582956) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 5436399685) (lf 8486457137089800208438) (lf 5436399685) (lf 5436399685)) (node (lf 9076843046387410583718) (lf 1130534358689366042) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3285391) (lf 7010528451209908797478) (lf 3285391) (lf 3285391))) (node (node (lf 15436529831) (lf 126458065109076) (lf 15436529831) (lf 15436529831)) (node (lf 1958087) (lf 918839883140268096) (lf 1958087) (lf 1958087)) (node (lf 13651122103079349665842) (lf 1130531063778312272) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 136347495776267) (lf 8191327254005001420868) (lf 136347495776267) (lf 136347495776267))))) (node (node (node (node (lf 1204357) (lf 10201284632) (lf 8560262142076933308496) (lf 1204357)) (node (lf 26941055082509) (lf 131956831289446) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 105560230543424) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 7231799291609604079624) (lf 974951) (lf 974951))) (node (node (lf 1140957193) (lf 963853890255241240) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 94565114265644) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 1008923971389489238) (lf 5973401625) (lf 5973401625)) (node (lf 3178773) (lf 7674521151578461880332) (lf 3178773) (lf 3178773))) (node (node (lf 963870386017198226) (lf 837755298638151708) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12886466746) (lf 1035926877187555380) (lf 12886466746) (lf 12886466746)) (node (lf 1013431976714764496) (lf 1130500272888872972) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457353) (lf 8781505945485701529622) (lf 3457353) (lf 3457353))) (node (node (lf 15101075613) (lf 12080463924) (lf 15101075613) (lf 15101075613)) (node (lf 12101532535098593296452) (lf 8855473083357955145782) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 13355938164705535475754) (lf 1130534359494672422) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375485) (lf 8191210146121038413866) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 6715425574329711493144) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 6863008545114027376684) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 8855392030659290234956) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543863466164312) (lf 7305703361494888349704) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (node (lf 4362526745) (lf 7822239241346715402292) (lf 4362526745) (lf 4362526745)) (node (lf 136903762043033) (lf 131948912394330) (lf 136903762043033) (lf 136903762043033)) (node (lf 3440925) (lf 7305766414088694906892) (lf 3440925) (lf 3440925))) (node (node (lf 10268893321) (lf 954848888949997596) (lf 10268893321) (lf 10268893321)) (node (lf 13624713411) (lf 7822257256844736544822) (lf 13624713411) (lf 13624713411)) (node (lf 127558517031076) (lf 1130514567077117972) (lf 127558517031076) (lf 127558517031076)) (node (lf 3408215) (lf 7231979445490303877146) (lf 3408215) (lf 3408215))) (node (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 918836585679126586) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 936845487368699952) (lf 16175194343) (lf 16175194343)) (node (lf 1008892084880637963) (lf 8191291214212866113584) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 581639) (lf 8264961083723387158552) (lf 581639) (lf 581639)) (node (lf 131954281685164) (lf 8855274919476792344620) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106488855) (lf 1035940071595622476) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449862207) (lf 7674737322161552801800) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108257235091) (lf 7527046286976412385308) (lf 117108257235091) (lf 117108257235091)) (node (lf 32439015923739) (lf 9150422829054728552500) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224209946) (lf 137999716098084) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522861) (lf 8781442893991406600212) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897410068490) (lf 8486511165991677591580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 9150449851752004452406) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 1130534358420930582) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 7969786163542802956324) (lf 3514795) (lf 3514795))) (node (node (lf 11611185285) (lf 136352327729216) (lf 11611185285) (lf 11611185285)) (node (lf 936861435992506508) (lf 8486511182484352008250) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124957360) (lf 1130512371275055172) (lf 132507124957360) (lf 132507124957360)) (node (lf 1008911876090232839) (lf 8560262132181328658494) (lf 1008911876090232839) (lf 1008911876090232839)))) (node (node (node (lf 81000834017446539126980612) (lf 918817892907712536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187605) (lf 8855355984270085161004) (lf 3557187605) (lf 3557187605)) (node (lf 135804116066455) (lf 1117009263874228308) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 5682263784414951669772) (lf 3514795) (lf 3514795))) (node (node (lf 7822230218758660702340) (lf 8486313007608072929308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575917) (lf 8855355988668131672116) (lf 4362575917) (lf 4362575917)) (node (lf 12913153249393756520478) (lf 1130507969201946632) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3506491) (lf 8781623037976501747732) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 117659287601196) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973352519) (lf 963870381855916086) (lf 5973352519) (lf 5973352519)) (node (lf 66528037642343) (lf 1130507971080994852) (lf 66528037642343) (lf 66528037642343)) (node (lf 3482023) (lf 7969849215037097885734) (lf 3482023) (lf 3482023))) (node (node (lf 58827831894059) (lf 14362034262) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223437) (lf 8855355995265201438784) (lf 6510223437) (lf 6510223437)) (node (lf 2023603) (lf 1130534362850115672) (lf 2023603) (lf 2023603)) (node (lf 6862891440528599253016) (lf 7969930297422576746566) (lf 6862891440528599253016) (lf 6862891440528599253016)))))) (node (node (node (node (node (lf 286725) (lf 702645111867277336) (lf 8560262136579375169606) (lf 286725)) (node (lf 102815948431523) (lf 136353804124246) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965201) (lf 8486457142587358347328) (lf 7583965201) (lf 7583965201)) (node (lf 1859763) (lf 7231754255613330292744) (lf 1859763) (lf 1859763))) (node (node (lf 94568470126724) (lf 9150503878454858579992) (lf 94568470126724) (lf 94568470126724)) (node (lf 12148162724) (lf 8486457131592242069548) (lf 12148162724) (lf 12148162724)) (node (lf 9076798002144061472918) (lf 1035944469642133588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260681) (lf 7010429357724455305228) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 7084369465202851627036) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 8486457135990288580660) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 1130522262853320712) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309887) (lf 7010510428015306260502) (lf 3309887) (lf 3309887))) (node (node (lf 14832345229) (lf 131952938975276) (lf 14832345229) (lf 14832345229)) (node (lf 7047012361) (lf 9150548930943806783542) (lf 7047012361) (lf 7047012361)) (node (lf 16712016103) (lf 1130534359360454692) (lf 16712016103) (lf 16712016103)) (node (lf 3473779) (lf 7674728331454972461094) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597603) (lf 136349643374616) (lf 8560289168072744091736) (lf 1597603)) (node (lf 97318390292621) (lf 6862999537914772619308) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 8855446067257749012544) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7674539163777948139528) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 1080947480969560088) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 8855446056262632734764) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 9150621006130030886998) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 6272631652368769122316) (lf 3277079) (lf 3277079))) (node (node (lf 1677910037) (lf 9150422815860589019164) (lf 1677910037) (lf 1677910037)) (node (lf 4362592305) (lf 1008905279691817012) (lf 4362592305) (lf 4362592305)) (node (lf 1892579) (lf 1130517865075179532) (lf 1892579) (lf 1892579)) (node (lf 3391821) (lf 8781532967083465801750) (lf 3391821) (lf 3391821))) (node (node (lf 15033958552) (lf 112162400469046) (lf 15033958552) (lf 15033958552)) (node (lf 58829979607107) (lf 7896071256936496496698) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742797) (lf 1130514568553513002) (lf 7315742797) (lf 7315742797)) (node (lf 3506557) (lf 8191291210914331230250) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 810731501850624024) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 8855401037858544992332) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712007896) (lf 7674701293364533772296) (lf 16712007896) (lf 16712007896))) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120606745) (lf 819754095341912116) (lf 8120606745) (lf 8120606745)) (node (lf 1117015867454570708) (lf 9150621011627589025888) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162407) (lf 8560181039900245147660) (lf 3162407) (lf 3162407))) (node (node (lf 119307280490633) (lf 9150539909450900865052) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161633475) (lf 837769593363054646) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1130493676490096662) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 7674728324857902694426) (lf 3440987) (lf 3440987))) (node (node (lf 15235113123) (lf 12483117114) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 8855392020763685584954) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 1071953476190060592) (lf 62129856716849) (lf 62129856716849)) (node (lf 12080021511) (lf 7305793463174249873470) (lf 12080021511) (lf 12080021511)))) (node (node (node (lf 1122436) (lf 7822257240352062128152) (lf 1122436) (lf 1122436)) (node (lf 12282405043) (lf 8265006130714777223212) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 9150666036628746534988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 7674755336560062316552) (lf 3187075) (lf 3187075))) (node (node (lf 117108525703317) (lf 8486276978811053899804) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276715) (lf 8265006135112823734324) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 138002668888144) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 7453367392674450538516) (lf 3391797) (lf 3391797))) (node (node (lf 102265051635858) (lf 8855473069064303984668) (lf 102265051635858) (lf 102265051635858)) (node (lf 6912925767) (lf 8486421108292781178934) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941383) (lf 1130507970409906202) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506535) (lf 7674737337554715590692) (lf 3506535) (lf 3506535))) (node (node (lf 10847144907794593103878) (lf 126457528238156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712327) (lf 8855473085556978401338) (lf 1712327) (lf 1712327)) (node (lf 958547) (lf 1130534361642156102) (lf 958547) (lf 958547)) (node (lf 1080980466318344203) (lf 8191246189211708604484) (lf 1080980466318344203) (lf 1080980466318344203))))) (node (node (node (node (lf 155659) (lf 98966247473176) (lf 8781695123058330501190) (lf 155659)) (node (lf 102266125508770) (lf 16107044954) (lf 102266125508770) (lf 102266125508770)) (node (lf 16175079633) (lf 963875879414054976) (lf 16175079633) (lf 16175079633)) (node (lf 958549) (lf 8559919828922833928200) (lf 958549) (lf 958549))) (node (node (lf 918828892453707908) (lf 8486457120597125791768) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 963864884297777196) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1117009263874359380) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7674512144379207122956) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 8486322014807327686684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341815) (lf 963869282344288308) (lf 4228341815) (lf 4228341815)) (node (lf 15101321437) (lf 1130484879725854732) (lf 15101321437) (lf 15101321437)) (node (lf 3522881) (lf 7305703369191469744150) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 105565196386356) (lf 4228112411) (lf 4228112411)) (node (lf 7047159877) (lf 1080963973643976758) (lf 7047159877) (lf 7047159877)) (node (lf 61030211084387) (lf 1130507971215212582) (lf 61030211084387) (lf 61030211084387)) (node (lf 3408249) (lf 7969930279830390702118) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 7822194189957278826520) (lf 1409359877) (lf 1409359877)) (node (lf 96768634470540) (lf 7896017206044386557996) (lf 96768634470540) (lf 96768634470540)) (node (lf 48933972254741) (lf 9150620994035402981440) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 7231871349203642138632) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 8855446045267516456984) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161174) (lf 9150620983040286703660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 1035951066443415642) (lf 6510288921) (lf 6510288921)) (node (lf 3195163) (lf 7010528436916257636364) (lf 3195163) (lf 3195163))) (node (node (lf 5972893719) (lf 8265006121918684200988) (lf 5972893719) (lf 5972893719)) (node (lf 12953567408) (lf 8855473082258443518004) (lf 12953567408) (lf 12953567408)) (node (lf 15504007331) (lf 1130488178797658132) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 7969930271034297679894) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (node (lf 12175328519691862294538) (lf 864793390150582330) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315497005) (lf 1130531061228175402) (lf 7315497005) (lf 7315497005)) (node (lf 3408255) (lf 7305793455477668479024) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 8855247886883911794712) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914795126800) (lf 7084387488397454164012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990910679573217428) (lf 112157300310092) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 892989) (lf 7305793433487435923464) (lf 892989) (lf 892989))) (node (node (lf 46731190542357) (lf 10469851164) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 1080990361923174502) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3309863) (lf 7010438369321756573716) (lf 3309863) (lf 3309863))) (node (node (lf 50029725442067) (lf 963856089278496796) (lf 50029725442067) (lf 50029725442067)) (node (lf 5704818755) (lf 7822284278442500816950) (lf 5704818755) (lf 5704818755)) (node (lf 61029808136231) (lf 855766400424722454) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211615) (lf 8781587012478017601562) (lf 3211615) (lf 3211615))) (node (node (lf 1315075282931302404) (lf 116561118134336) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112713566560397) (lf 963872581952913466) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 1130514569895690302) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 868363) (lf 8781532989073698357310) (lf 868363) (lf 868363)))) (node (node (node (lf 221195) (lf 7822284261949826400280) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 9150449846254446313516) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 963886875604074580) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 8560226073697495678984) (lf 3252619) (lf 3252619))) (node (node (lf 99516339626117) (lf 6715425576528734748700) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 9150449850652492824628) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 1130484879457419272) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 7969885233938512265236) (lf 3227961) (lf 3227961))) (node (node (lf 33537051025429) (lf 9150666010240467468316) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023044291) (lf 7896161326730020814902) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 1130522264061280282) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441003) (lf 7969930278730879074340) (lf 3441003) (lf 3441003))) (node (node (lf 12215181474) (lf 117661971955796) (lf 12215181474) (lf 12215181474)) (node (lf 1827019) (lf 9150666026733141884986) (lf 1827019) (lf 1827019)) (node (lf 811091) (lf 972891876573773904) (lf 811091) (lf 811091)) (node (lf 123152416636939) (lf 8191291225207982391364) (lf 123152416636939) (lf 123152416636939))))) (node (node (node (node (lf 548883) (lf 112160387203096) (lf 8560262138778398425162) (lf 548883)) (node (lf 33538393350187) (lf 131956428636256) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839167571) (lf 9150548936441364922432) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 7969660047360073564168) (lf 8121147495) (lf 8121147495))) (node (node (lf 385031) (lf 963853889181499416) (lf 385031) (lf 385031)) (node (lf 4228309015) (lf 9150548925446248644652) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769431) (lf 1080981565830021206) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 8781316788803793485836) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 7084387479601361141788) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405495) (lf 8855401024664405458996) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305049) (lf 1130494775330652172) (lf 15101305049) (lf 15101305049)) (node (lf 3293511) (lf 7674701301061115166742) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 12080332852) (lf 6375858207) (lf 6375858207)) (node (lf 5973352457) (lf 8855446061760190873654) (lf 5973352457) (lf 5973352457)) (node (lf 61030076604459) (lf 1130517866820010022) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 8781623047872106397734) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 774702705905336344) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 810742498040643628) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 8265096220299510841420) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 7674611221371986198536) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1116976278525526040) (lf 10403094675) (lf 10403094675)) (node (lf 4362526773) (lf 6863008549512073887796) (lf 4362526773) (lf 4362526773)) (node (lf 119311441764505) (lf 126450951569498) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326235) (lf 7010555458514021908492) (lf 3326235) (lf 3326235))) (node (node (lf 10330573011789929414664) (lf 9150449837458353291292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5570650179) (lf 9150666023434607001652) (lf 5570650179) (lf 5570650179)) (node (lf 15637979301) (lf 1130500273425743892) (lf 15637979301) (lf 15637979301)) (node (lf 3490133) (lf 8781623039076013375510) (lf 3490133) (lf 3490133))) (node (node (lf 11208532131) (lf 136351656640566) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 918836584605384762) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 1130511270421233712) (lf 7584211047) (lf 7584211047)) (node (lf 3539327) (lf 7969885249331675054128) (lf 3539327) (lf 3539327)))) (node (node (node (lf 73735) (lf 7822239225953552613400) (lf 73735) (lf 73735)) (node (lf 12886352044) (lf 8264979109117012951084) (lf 12886352044) (lf 12886352044)) (node (lf 1761367) (lf 1008918473831350348) (lf 1761367) (lf 1761367)) (node (lf 7986864223) (lf 8191237149027105013768) (lf 7986864223) (lf 7986864223))) (node (node (lf 83418980732527781374738436) (lf 6715389547731715719196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115755) (lf 8486340042399976734772) (lf 34638576115755) (lf 34638576115755)) (node (lf 50033349713947) (lf 137997837049864) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 7969759133148945661972) (lf 3260715) (lf 3260715))) (node (node (lf 85232590831888008332066826) (lf 85769021243420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931139) (lf 8486367065097252634678) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118569510) (lf 1130517865746268182) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440993) (lf 7010528450110397169700) (lf 3440993) (lf 3440993))) (node (node (lf 12148056227) (lf 126456722931776) (lf 12148056227) (lf 12148056227)) (node (lf 121510062301325) (lf 102261695660090) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192074417) (lf 1044939575007182910) (lf 132507192074417) (lf 132507192074417)) (node (lf 98963160465419) (lf 8191264200311683235902) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 42334217805837) (lf 9150449835259330035736) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 8265060173910305767468) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1035944469373599828) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 8781623031379431981064) (lf 3318163) (lf 3318163))) (node (node (lf 6641530511650192507012) (lf 7822230220953321111580) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124077) (lf 8265060178308352278580) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 1130494775062216712) (lf 6376087639) (lf 6376087639)) (node (lf 3391803) (lf 8560226080294565445652) (lf 3391803) (lf 3391803))) (node (node (lf 10537361557) (lf 105564659515436) (lf 10537361557) (lf 10537361557)) (node (lf 5973270597) (lf 954863183674900534) (lf 5973270597) (lf 5973270597)) (node (lf 9076870068535266164902) (lf 1130494776941264932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375473) (lf 7305766428382346068006) (lf 3375473) (lf 3375473))) (node (node (lf 126456052375714) (lf 14227947604) (lf 126456052375714) (lf 126456052375714)) (node (lf 1958111) (lf 8265060184905422045248) (lf 1958111) (lf 1958111)) (node (lf 2056439) (lf 1130534362313244752) (lf 2056439) (lf 2056439)) (node (lf 85772107743256) (lf 8560262135479863541828) (lf 85772107743256) (lf 85772107743256))))) (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 8781623070961850581072) (lf 1335429)) (node (lf 59926672416805) (lf 136354877866086) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107619411) (lf 1080969471202115648) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 7305586267904576503816) (lf 974935) (lf 974935))) (node (node (lf 3288473613) (lf 9150548914451132366872) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 1080958476085837868) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 8855446079352376918102) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 8191029985643268849676) (lf 3227925) (lf 3227925))) (node (node (lf 117659959230615) (lf 8264979100320919928860) (lf 117659959230615) (lf 117659959230615)) (node (lf 12886466742) (lf 98963160776756) (lf 12886466742) (lf 12886466742)) (node (lf 1859683) (lf 1130507969470382092) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 7305793441184017317910) (lf 3195211) (lf 3195211))) (node (node (lf 15101075609) (lf 131953475846196) (lf 15101075609) (lf 15101075609)) (node (lf 12101532535097922191368) (lf 1080963973644107830) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13355938164705535279146) (lf 1130500274902138922) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391869) (lf 8781505956480817807402) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 6862999526919656341528) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 7084369473998944649260) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 9150539935839179931724) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905708339416) (lf 7674638242969750470664) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (node (lf 8120705079) (lf 7896026217641687826484) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930389) (lf 136347495776346) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 7674701295563557027852) (lf 3490077) (lf 3490077))) (node (node (lf 14563877015) (lf 8265096193911231774748) (lf 14563877015) (lf 14563877015)) (node (lf 14161584323) (lf 7896044233139708969014) (lf 14161584323) (lf 14161584323)) (node (lf 15168209060) (lf 1130517865612050452) (lf 15168209060) (lf 15168209060)) (node (lf 3424599) (lf 7305766421785276301338) (lf 3424599) (lf 3424599))) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 9150503897146556252218) (lf 44535388872717) (lf 44535388872717)) (node (lf 16108085478) (lf 1130517867491098672) (lf 16108085478) (lf 16108085478)) (node (lf 85769020735499) (lf 8560226095687728234544) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1122313) (lf 8486322012608304431128) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8855473095452583051340) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 7969885227341442498568) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516339626131) (lf 7822194192156302082076) (lf 99516339626131) (lf 99516339626131)) (node (lf 11584834534455804051498) (lf 7527136372163099492404) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1558295504352788506) (lf 138000118751274) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 7231979442191768993812) (lf 3178801) (lf 3178801))) (node (node (lf 102814874558611) (lf 1008892085552283676) (lf 102814874558611) (lf 102814874558611)) (node (lf 13758931077) (lf 7822338321638029361206) (lf 13758931077) (lf 13758931077)) (node (lf 135805324288199) (lf 1130493676758532122) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359079) (lf 7231979450987862016036) (lf 3359079) (lf 3359079))) (node (node (lf 12148056197) (lf 116561923440716) (lf 12148056197) (lf 12148056197)) (node (lf 990906280989769868) (lf 1008908578226700346) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507124760752) (lf 1130534361507938372) (lf 132507124760752) (lf 132507124760752)) (node (lf 1008911876090232843) (lf 8781623061066245931070) (lf 1008911876090232843) (lf 1008911876090232843)))) (node (node (node (lf 95118293049477) (lf 8265060162915189489688) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074901) (lf 9150503889449974857772) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 8486511196778003169364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 7822230220957683957892) (lf 810733701947621404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 9150503893848021368884) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1130511267736879112) (lf 15101321431) (lf 15101321431)) (node (lf 3522875) (lf 6272586621870053474326) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230805) (lf 11543461932) (lf 121506572230805) (lf 121506572230805)) (node (lf 7047094343) (lf 8265105215404137693238) (lf 7047094343) (lf 7047094343)) (node (lf 7584161895) (lf 1130512369127571492) (lf 7584161895) (lf 7584161895)) (node (lf 3506545) (lf 8191210143922015158310) (lf 3506545) (lf 3506545))) (node (node (lf 90067113590792198824411146) (lf 123159664394326) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965261) (lf 9150503900445091135552) (lf 7583965261) (lf 7583965261)) (node (lf 2056419) (lf 1130531064717836382) (lf 2056419) (lf 2056419)) (node (lf 7822122132363240767512) (lf 8191291226307494019142) (lf 7822122132363240767512) (lf 7822122132363240767512)))))) (node (node (node (node (node (lf 548869) (lf 8855139800492854706200) (lf 8781623065464292442182) (lf 548869)) (node (lf 102266125508770) (lf 15033172058) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396716473473078755344) (lf 954868681233039424) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 112160656171140) (lf 7896161310237346398232) (lf 112160656171140) (lf 112160656171140)) (node (lf 12148162708) (lf 954857686116761644) (lf 12148162708) (lf 12148162708)) (node (lf 9076798001593970114710) (lf 8855473099850629562452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 7231790286609372577804) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 7822239228152575868956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 954862084163272756) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818512) (lf 1130525561388253192) (lf 193520556818512) (lf 193520556818512)) (node (lf 3350935) (lf 7453232285785140805654) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 136350985551916) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973352517) (lf 1008906378532306998) (lf 5973352517) (lf 5973352517)) (node (lf 136905372803303) (lf 1130496976098770982) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506547) (lf 7969876236634862157862) (lf 3506547) (lf 3506547)))) (node (node (node (lf 106663500726404) (lf 6641602569237720039448) (lf 8781695132953935151192) (lf 106663500726404)) (node (lf 95119232770189) (lf 7084360466799689891884) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 7305649318299359805448) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1116976278525394968) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 9150593961442522431532) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 1080981565830152278) (lf 5973385241) (lf 5973385241)) (node (lf 3293463) (lf 7010501415318493364236) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 7527136358968959959068) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575921) (lf 8855446060660679245876) (lf 4362575921) (lf 4362575921)) (node (lf 1859779) (lf 1130525561656688652) (lf 1859779) (lf 1859779)) (node (lf 3457357) (lf 7674737329858134196246) (lf 3457357) (lf 3457357))) (node (node (lf 123158188490904) (lf 116560447045686) (lf 123158188490904) (lf 123158188490904)) (node (lf 12175256454401242972170) (lf 864793389076840506) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7315742765) (lf 1130517867088445482) (lf 7315742765) (lf 7315742765)) (node (lf 3539325) (lf 8191327239711350259754) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 8264952076524132401176) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 819749697295401004) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 9150548943038434689100) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 7969849198544423469064) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 10469720092) (lf 1220629) (lf 1220629)) (node (lf 8120705049) (lf 8855256909476329340980) (lf 8120705049) (lf 8120705049)) (node (lf 1008925627905638552) (lf 1080987063388291168) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211559) (lf 8560226075896518934540) (lf 3211559) (lf 3211559))) (node (node (lf 14563877001) (lf 963856088204754972) (lf 14563877001) (lf 14563877001)) (node (lf 15235375299) (lf 8855274924974350483510) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1130494776001740822) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473755) (lf 7674737332057157451802) (lf 3473755) (lf 3473755))) (node (node (lf 8338730055520019054755) (lf 131953878499386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 9150539925943575281722) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129722499121) (lf 1130534360165761072) (lf 62129722499121) (lf 62129722499121)) (node (lf 12080021515) (lf 7453367415764194721854) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 10201669764) (lf 837753099614896152) (lf 10201669764) (lf 10201669764)) (node (lf 12550840499) (lf 8486367059599694495788) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 963886874530332756) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 7969903241739952013320) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190661) (lf 774704904928591900) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 8486367063997741006900) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 138003608412254) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 7674728321559367811092) (lf 3424565) (lf 3424565))) (node (node (lf 12483518610) (lf 9150620974244193681436) (lf 12483518610) (lf 12483518610)) (node (lf 12027736550504384708614) (lf 918834386655871030) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941351) (lf 1130512368456482842) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539303) (lf 7969885242734605287460) (lf 3539303) (lf 3539303))) (node (node (lf 10847144912193109417990) (lf 13691076684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1827025) (lf 9150620990736868098106) (lf 1827025) (lf 1827025)) (node (lf 974947) (lf 1130517869235929162) (lf 974947) (lf 974947)) (node (lf 7114276871) (lf 8560181070686570725444) (lf 7114276871) (lf 7114276871))))) (node (node (node (node (lf 286731) (lf 100065759117336) (lf 8191291228506517274698) (lf 286731)) (node (lf 12483649698) (lf 16643981402) (lf 12483649698) (lf 12483649698)) (node (lf 132506252353741) (lf 8265105220901695832128) (lf 132506252353741) (lf 132506252353741)) (node (lf 958517) (lf 5534689829625983565832) (lf 958517) (lf 958517))) (node (node (lf 253969) (lf 954846691000483864) (lf 253969) (lf 253969)) (node (lf 4228309043) (lf 8265105209906579554348) (lf 4228309043) (lf 4228309043)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 7969660049559096819724) (lf 3162383) (lf 3162383))) (node (node (lf 100615582834835) (lf 819740901202378780) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341807) (lf 8265105214304626065460) (lf 4228341807) (lf 4228341807)) (node (lf 15101321433) (lf 1130485979237498892) (lf 15101321433) (lf 15101321433)) (node (lf 3547567) (lf 8191147084731138834454) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 112162266251316) (lf 6375596059) (lf 6375596059)) (node (lf 5973254153) (lf 1116992771199811638) (lf 5973254153) (lf 5973254153)) (node (lf 61030211084363) (lf 1130511269750145062) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424633) (lf 8191291208715307974694) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 7895981166252251250712) (lf 2483101701) (lf 2483101701)) (node (lf 95119165653132) (lf 810742496966901804) (lf 95119165653132) (lf 95119165653132)) (node (lf 12544308436063486623812) (lf 1080969471202246720) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781943) (lf 7305658325498614562824) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 9150593950447406153752) (lf 3422773267) (lf 3422773267)) (node (lf 1107986125593821334) (lf 1080958476085968940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901657) (lf 123152416637018) (lf 8120901657) (lf 8120901657)) (node (lf 3244315) (lf 7231889365801174908940) (lf 3244315) (lf 3244315))) (node (node (lf 1677893641) (lf 8486367050803601473564) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 9150620987438333214772) (lf 1597507) (lf 1597507)) (node (lf 15638225093) (lf 1130493676355878932) (lf 15638225093) (lf 15638225093)) (node (lf 3391829) (lf 8781587010278994346006) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 126456051843126) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 8855301948771138011194) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 1130534359763107882) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 7674728336952530599984) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 9150395792063801491480) (lf 13221666949) (lf 13221666949)) (node (lf 91882494649641645491191824) (lf 7527109346167288709164) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 972894631594852500) (lf 1080976068271882316) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 208914994790460) (lf 7453367386077380771848) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 46732801155093) (lf 131951865233436) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638710399019) (lf 7822257255745224917044) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117015867454554264) (lf 1117019159479009382) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326247) (lf 7674521155976508391444) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 9150548916650155622428) (lf 50031738724379) (lf 50031738724379)) (node (lf 5704884293) (lf 7896071254737473241142) (lf 5704884293) (lf 5704884293)) (node (lf 108203214782563847118798918) (lf 1130507970141470742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 8191327230915257237530) (lf 3318163) (lf 3318163))) (node (node (lf 1315079680977813508) (lf 117660629778496) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121509793849485) (lf 9150548933142830039098) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510795824) (lf 1130517868430622782) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 837764092583575559) (lf 7674737351848366751806) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 352267) (lf 7896071238244798824472) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 7822338316140471222316) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 8855401042256591503444) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 8781587002582412951560) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670533) (lf 6862999529118679597084) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126002723126591642) (lf 7822338320538517733428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034775) (lf 1130485978969063432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277113) (lf 8781541973183208931348) (lf 3277113) (lf 3277113))) (node (node (lf 1279055281468424212) (lf 98967589650476) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15503909063) (lf 954863182601158710) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394278) (lf 1130525562596212762) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 8191327236412815376420) (lf 3457387) (lf 3457387))) (node (node (lf 15436406946) (lf 14227816532) (lf 15436406946) (lf 15436406946)) (node (lf 1958091) (lf 7822338327135587500096) (lf 1958091) (lf 1958091)) (node (lf 811059) (lf 1130522267685158992) (lf 811059) (lf 811059)) (node (lf 1117015860944044039) (lf 8560226106682844512324) (lf 1117015860944044039) (lf 1117015860944044039))))) (node (node (node (node (lf 548899) (lf 116558433779736) (lf 8781623067663315697738) (lf 548899)) (node (lf 26941055131661) (lf 136354475212896) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1008911876090445888) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 6272568599774962565128) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 8265105198911463276568) (lf 385055) (lf 385055)) (node (lf 3691307031) (lf 1008900880974168108) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348761) (lf 1117010363385856086) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 7231799293808627335180) (lf 3293455) (lf 3293455))) (node (node (lf 100065759912082) (lf 7822257242551085383708) (lf 100065759912082) (lf 100065759912082)) (node (lf 105565935583414) (lf 9150548929844295155764) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305041) (lf 1130496974353940492) (lf 15101305041) (lf 15101305041)) (node (lf 3342663) (lf 7969849206241004863510) (lf 3342663) (lf 3342663))) (node (node (lf 12953297049) (lf 123157382692916) (lf 12953297049) (lf 12953297049)) (node (lf 7047094281) (lf 9150593966940080570422) (lf 7047094281) (lf 7047094281)) (node (lf 58830516477995) (lf 1130522264866586662) (lf 58830516477995) (lf 58830516477995)) (node (lf 3187075) (lf 7010555475006696325162) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 8855211858086892765208) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 8855247897879028072492) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486509076) (lf 8486457149184428113996) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147481) (lf 7969759126551875895304) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 3691421721) (lf 7084369478396991160372) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930391) (lf 1080990361923141722) (lf 136904298930391) (lf 136904298930391)) (node (lf 3375389) (lf 7969786150348663422988) (lf 3375389) (lf 3375389))) (node (node (lf 10268893333) (lf 8486421093999130017820) (lf 10268893333) (lf 10268893333)) (node (lf 6644392003) (lf 7084387493895012302902) (lf 6644392003) (lf 6644392003)) (node (lf 15571108036) (lf 1130507970007253012) (lf 15571108036) (lf 15571108036)) (node (lf 3539285) (lf 7969732114849716273178) (lf 3539285) (lf 3539285))) (node (node (lf 11476967587) (lf 105565599039546) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162635) (lf 8265060181606887161914) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960551) (lf 1130512369932877872) (lf 7449960551) (lf 7449960551)) (node (lf 837755296490422283) (lf 8191246178216592326704) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 188423) (lf 7896026202248525037592) (lf 188423) (lf 188423)) (node (lf 16107577516) (lf 8486340038001930223660) (lf 16107577516) (lf 16107577516)) (node (lf 52232775721031) (lf 8855446073854818779212) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864191) (lf 8560172030501967134728) (lf 7986864191) (lf 7986864191))) (node (node (lf 86321931657363) (lf 6862963500321660567580) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576115739) (lf 837768493851426868) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275530) (lf 137998105485324) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 7674638249566820237332) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897477251082) (lf 1080949679992815644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295802051) (lf 864791191127326774) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643239) (lf 1130522263792844822) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473761) (lf 7969759141945038684196) (lf 3473761) (lf 3473761))) (node (node (lf 99517413499013) (lf 12885770304) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 1080966172667232314) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789224625) (lf 1130531062570352702) (lf 132506789224625) (lf 132506789224625)) (node (lf 1080962874132037643) (lf 7969930293024530235454) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 80999653353768227677749252) (lf 7822338305145354944536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6863008549520194945170) (lf 8486421102795223040044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976533143) (lf 116555346821204) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 8560289124092278980616) (lf 3449251) (lf 3449251))) (node (node (lf 7822122132367603810436) (lf 810733700873879580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124061) (lf 8486421107193269551156) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 1130496974085505032) (lf 6376087583) (lf 6376087583)) (node (lf 3440955) (lf 8781587009179482718228) (lf 3440955) (lf 3440955))) (node (node (lf 10537361549) (lf 112161729380396) (lf 10537361549) (lf 10537361549)) (node (lf 7047012421) (lf 8855392018564662329398) (lf 7047012421) (lf 7047012421)) (node (lf 9076870067985174806694) (lf 1130496975964553252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 7453340380972290916390) (lf 3408241) (lf 3408241))) (node (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (node (lf 1071978771065159878) (lf 8486421113790339317824) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023651) (lf 1130525566756962392) (lf 2023651) (lf 2023651)) (node (lf 6346382606463792283672) (lf 8781623064364780814404) (lf 6346382606463792283672) (lf 6346382606463792283672))))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 8560289163674697580624) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 16107044970) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 1116998268757950528) (lf 14430150867) (lf 14430150867)) (node (lf 974903) (lf 7674521149379438624776) (lf 974903) (lf 974903))) (node (node (lf 5435957261) (lf 1008889885857890328) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 1116987273641672748) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 9150593984532266614870) (lf 6510288981) (lf 6510288981)) (node (lf 3162391) (lf 7231817308207136849932) (lf 3162391) (lf 3162391))) (node (node (lf 117659959222418) (lf 8486340029205837201436) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819316918) (lf 1080962874132348980) (lf 12819316918) (lf 12819316918)) (node (lf 7181492323) (lf 1130512367516958732) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 7453367393773962166294) (lf 3260747) (lf 3260747))) (node (node (lf 12886179992) (lf 136351522422836) (lf 12886179992) (lf 12886179992)) (node (lf 1663051) (lf 1116992771199942710) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 1130507971483648042) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3416479) (lf 7674728333653995716650) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 7527082313574408159256) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 7527091331768779194412) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785989) (lf 963882476483821644) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712122600) (lf 7231979435594699227144) (lf 16712122600) (lf 16712122600))) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 8120623129) (lf 819754094268170292) (lf 8120623129) (lf 8120623129)) (node (lf 123709622493337) (lf 1117024657037197402) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522845) (lf 8191210129628363997196) (lf 3522845) (lf 3522845))) (node (node (lf 119307280507017) (lf 8486457122796149047324) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235326147) (lf 837769592289312822) (lf 15235326147) (lf 15235326147)) (node (lf 15570862244) (lf 1130525562193559572) (lf 15570862244) (lf 15570862244)) (node (lf 3490135) (lf 7674701303260138422298) (lf 3490135) (lf 3490135))) (node (node (lf 12013854883) (lf 12482986042) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386436) (lf 8265096210403906191418) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974385) (lf 1130522265537675312) (lf 1974385) (lf 1974385)) (node (lf 1080949679992307723) (lf 8560262124484747264048) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 9739988966106397196292) (lf 819738702179123224) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421747) (lf 7527136367765052981292) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 9150621000632472748108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652350) (lf 8191246156226359771144) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108525670547) (lf 7895981168451274506268) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455804051482) (lf 7822284277342989189172) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305045) (lf 138000521404464) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 7305766418486741418004) (lf 3211569) (lf 3211569))) (node (node (lf 102265051635858) (lf 8855446047466539712540) (lf 102265051635858) (lf 102265051635858)) (node (lf 14295801989) (lf 7896125297933001785398) (lf 14295801989) (lf 14295801989)) (node (lf 128108608413863) (lf 1130494776270176282) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408231) (lf 7305766427282834440228) (lf 3408231) (lf 3408231))) (node (node (lf 810742502000967812) (lf 117661435084876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990904631520952460) (lf 8855446063959214129210) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1085498367650955440) (lf 1130514570432561222) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 116554273030155) (lf 8781650082664010203198) (lf 116554273030155) (lf 116554273030155)))) (node (node (node (lf 112710479093893) (lf 8486421091800106762264) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 7896161321232462676012) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 1008922871877861460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 6124985642184786214924) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957885309060) (lf 8855247889082935050268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074925) (lf 7896161325630509187124) (lf 4094074925) (lf 4094074925)) (node (lf 15034212566) (lf 1130512367248523272) (lf 15034212566) (lf 15034212566)) (node (lf 3211583) (lf 7010456384819777716246) (lf 3211583) (lf 3211583))) (node (node (lf 121506572230797) (lf 123156845821996) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436399625) (lf 8486466144289054965814) (lf 5436399625) (lf 5436399625)) (node (lf 8121032807) (lf 1130514568150859812) (lf 8121032807) (lf 8121032807)) (node (lf 3359091) (lf 8560145025396877279270) (lf 3359091) (lf 3359091))) (node (node (lf 90068884478223274941366282) (lf 126458199326806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 7896161332227578953792) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 1130534363252768862) (lf 2056403) (lf 2056403)) (node (lf 7895909108658213191704) (lf 8560226107782356140102) (lf 7895909108658213191704) (lf 7895909108658213191704)))))))
set_option maxRecDepth 524288 in
private def p40813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84c6c28049010a022400581591bd6134c6ff83e71bea0f242368dfb06f611dc6f243c98c8e13fc0cd831a8017371c10b8d29001637ac0acc3eb079a0f246f28ddd06e637d2005cdc7042e34a40c08d4101560ecc119806f22a21774005912d1bfe457c38f86710d6205640fc88a31976065c1248c1aa2bf01bc1d3833322bb0fc46f2400b82aa1ab435886690ce21a4438f809900160e9a8a8c3b307ce0f4c6ff8ddd031e45428abd15b0cee44fc8ab8daea2b7191c8acc32b0635455e6e38213042e02846c28d291a1645560248064a2a7191c146831ea2a30cc40aa83a70d621dcc38f514f807e01928a6c64702c5452e0598116a293041c0f186a58d4a1dcc365514781424516083805f22871a7c8a0c7970cfd44fe323820aa27b04ec0315113814e02b4889513b84fe00e40e551398cea1b3289bc7ad0ed71e7c3b551358d9a44ce04c86750d2d44c6323912aa25f06bc0f1512d8c8e064c0c78d5b1ae644ae05d8166a2531e5c3475127814a449612591238dba4486332868f0131443e023808494a337941f58dea8cef294433b910ea23f17fc2fa897d101613d4278897b12fe12e4240511ba2320192887c6470c02261c4b8897d12e60ae415f896f10160a1c06c80e3116e05948874a8f836a07b2528c6770bea29442c28a8f003600740f88d9b0c8225c414b8d5b023e12ec08b4a8f94a216242bc8677151e14d46ee85f5060a19048408d0b12e2260c4c2861f0b460e2c85ad0b50cbd2a3e30085f50c820a144b8897d12de0adc40584bb098613fc4bd84f51bfd29462fa863e8cef294433b911b1a1519de54785f50cee18fa88ec44701f519de54783050af216242c28985130219dc4c15117836a07ba3bcc5cd0cf319e43bc4a8f951e445c4c346778b46147c30d865f0f521ebc33e86770eea1d842e5837f0a9d446e84091198bfa010c022853ca22f15e45288489060a4456309865f209f413c31d4a8f8bfa14e429b89871c02160454785d913092a3e0288a8f1c020e14883c3e51bc929462fe8dfb14a214e429b8e0100a20e64547c0651a1529465289107151e2ac2888c01f155b00940ef4a8f8af229446fd91111566160c556861b0a3e44543d786770ec2153c1c18375151d4456182865ea223294454f8579060a17fc2fa85a32222172c3ba867d0ed21ea4331865f09da13d42f38a950b3212042698115222744246b951119bf60e1c1ca8a8f9bba342c53fc04500c9294654791111bf612bc889810f221235cc32886470bfe12642528a8d14a229fc0a7844d01ca237a889c499105d44462ff85f5022604548898de508fa44441f68deaa22337ec88884af106a0e8c2528375105620b41ac8ddca22744246b98dfb07d611dc6f58dff09a644462578830a213191c0b34a8f951e4422887c14f1ae52a3e6fd85ff0bea0a8c6ad86391c02443c88884831bca13fc22d8dff151e13c454651118abe444401281eea22317fc2fa837107e21202887cdfb1ab617fc2fa910b0906379422d897aa21b07bc0da853ca21719441f283f10a35442630085f5055d441e2fa8640a20b191c18d50b3895610042c090b2a207139422551018966190287fc1bf0382182233dc67b0f2943f608982aea1f718542bf863aa1f3053c0b750f78c261982372c79f0dc943d607190f0a1e718841b2845ea1e3099414350ef84de009a86dc64f0a0e436c3ce50ed8c561902875d0dd0a0943a684980268e1319f438450e78c5212ec32050e58c3e1982871c0e321c3099c14350df8a06437639790db8f3e1d4a84ac41f096a139c072844c8dcf193c84a86e6a1b3099c86bc0eb050d435620b8430a1a716d41b29000a1a3124c1b290068f071e0c2f946bb8d761cc63c88730a19f161c866c6270c7d432e3a4875b0df5432639690c78f561d02862c7410f561e2a31ec5870c79430e2f987450f221e0a860c45f217f1cb439cc7ab0e7142f63128497020a118285dc5fd20c942e6272835907b142de32e90b58b961ea43d58774a16718ec858c503215f1e3c3c88754a15b18342468415085d42ae00d802306c142a60dc81b705dd429e17790a5836e0822851c4df034142868508e6906fa3972850d09b1cda0e0472d509f849a427636287970db90bbe32382eea1370e4c1bd8e608e271c4c84cc7730d49425e1338284a12b1e443d05093837206ec304447f87d611fa848c3ed1a0d423e09d819ea11b02e4214508b89c20f72844c5f70c061202843c6270c854216011833d067e03f41418608a10704ec0d05081828e018a83fc3e720e541f60a184cea0f704dc83cc0b301ed41de27083e0890b12142fc847ea0eb145c32950739a02134c6835071834241be2868652a0db0f9423f506b884a109c303828520d307740ea8026a0cf17fc832c4e90ca5418e1d185a520c3135c82fc64f0e8241763d5879aa0b716941d1859ca0b316b482bc21f0db3193c36c877b0f4541562ff905389c2194a828c3a309b9413e3c5904d8f561ea2825c0c302c141268248c81091e3272824c495094231ba823c4210846009a821d043208b169c50f5043930a41060ec899ca07f16ac12485d0a07b098c18382f105b940ee0de81f4a07313bc81bc41d09ad40d62d483bea06740bc15e9031935a12544d4502f939e12544e9502d857a26ca815cc150926309a31dc60b0c7540a61fe840118b1) (ReplayFast.packedGroup 6 0x465e6d686391b51464e366874f0e29463602c805b1b21462e0d4820ea2ff06bc0f2517d8252041a6bcc33308ba0d9a33ac021041d19a66dc83eb1b6d00a61f58de2801300a48a9913f0016191c30080091b3a345c11c806b013a0c6c18f828d0546352433a8669231644248a681751a5e006c01082870436077c6bb466980ae20dc04c8cf70d2619b43348d0f8d46041a33ac0a7015a44246b046698242049403080411a650026334800b047e01bc0149153227e191c18d831f051a0a8c0048d0f0cea084c6898d790bba34942e2911f943e07e44e34d7987ce349c0c988371b7e33aa41bc057014204a404c868f0d261994336867f0d46000e02f8003020d19d602b8321047e01bc41b86751a4a260c2ca83e31a4119d60528674849f093c04c48378316064c6888d27229a05d41f381971a1a177469281250b8a20da004c321047e01bc10b809d0012260c4be8d790b6613dc4c28d5907ce17726dfc04300c935e63e091248013085c11f806f013a34bc19089830b66261400485dd07ce41fa697c3210c0244248a68175003600840b48197050e077c6bc8d2f024a202a6bcc09d006a01dc125868b1a6b1e6436f4669801608fc037802922a6191c3008d1b06360c7c14682a31a9634d46e0911f043219a46bc8d63036a44248a68175003645f269acd4b00ae08fc03783e70bba36f404f8d351ac6463405680990d2619b4351810d020e115409684ff0a1e36fa69ad14d02ea065c69a812522fd447e6a5823f00de37043348d63229a05d469a8125223d19a60c98057015a464c35186690cda05ac3498d350132026c67c919582821a828c9c19300ae041c0908125025234d467c86a18082019a334c6a10d4619a433686ad0d26055404c84d3013e36e48c8c3e31b79463e3c486a2985730bc2db8c2aa2ff20842d988229b6b1a8c371c7890d2500a6014804922aa002c323831b063e0c84151916d22fe08446da467581321714127c697049e19d43714db58c8e36d48c5918d20fe0f9c1f685dd231e062c6aa8d530b8a16545f481511975463e6b58d690b8a165450f507fa0fe35bc0c98d42a0ff062c0c78d589b6b41fc6b18d9d1b6a0fac1f88db9231237026dacdb7036a17f42fa81ef0ada019467c853506f236d283fd1870012028483f806519ed46262ca84d3141541fe050806519e246141f1907f1a021b462ca8a0a801308e412591250dba002402b805b0cca35246a886d107d607fc2ca8d52a30f01b40378d60a30b02940508d02a2ff06d40248601230645f614381dea2ef0d5429b4029a2aa002c3238601045645dc18d831f06420a34151828522da460c014917d12de09fc30085ff018a34d46958d2d0472062c8bf51818b6e28ca8bfc06d00ae02b489280a5014246042ff85fd19da34f401f83e307ca022401383d3069145f66ae918922fd00a611591830642463c8c380290bba102c04491851a8a3574056917ca30b084c6b08d49230a34ca8c7d1892316084c8c6cd630316352a8c5cd61031635228c4cd4503163572014c22b230618041428321230e00a46ae917f80da45fa8c3cd631af2352c69a9185815a46028c1c181221d460602b827f024a0b240839147a2f61baa014c2131ac2352402b80ad230202140148047007e34cc8a38cf6a30306040cb8d3304fe049442585b3109945fe11586010bfe35e46a28d5d1aee015c056917d011202141d98181018a34bc0138125065e0ebc0838d7f0d421654334871d075145f602b8029008e00fc6978cf3228f04948a3517b8f2e1a7a894c05f013244a433f51798ee61ac28bbc01d22aa08ac00586470c0245ac15181eb050a45d48bc91771aee3524042831b0302065c699827f024a20328bcc01d0bfa28642da8a1f0bba02241e9853ca2ef191c0fc85b7138545d64c185b71301455632391728017191c00591552226456c1159173837a083a8b7c34b0a79444e8aa8d851b3606ac02c800b0422191c889808f012e456c6e3831f063645a6146832122c9427684e824aa227444c8ad8dc6a22745546c28d9b0356002c10886470c0217fc2fa8247046a08ac107801d004244246b9806d22c202940508df51a160f9c840831f055e0f94889847d0231458611a80590c8e02648928693064219b418c86c922930a340f15141a2821b12889c059024204ec6ad9113052e062c8a45155a2d204848b0916d1ae645ac14691551a16015400582291b8e089c6d7823322de199434f86c5225e366c1518d5b222645c60c58106a2df458400582291b8e455468580a1044e36bc11982110c8e1b741258321063545a6323831b22c245b46b9916b051a002c1148dc722aa342c0508055044e36bc119806f04220c848b486650d8a4494897818b1b360a8c6ad516d82ee45328b4c0a100aa19fc36e824b0642067c0c09168a2d7191c18f51699a82459e016812f00bd45568aa9160a2cb092c84e81e2a2c71e5c36251618016457e8ad9152a2af1e6435651538c8e4546116912d846219de0db820e801744fc6d7915b1b8e19dc10b8d29042636140248085030235040bb8d73225a05a4005512d8092048409780631a15002e33b913f1b5e456c6e382171a52084c6c28049010a06046a0823300de02ac8ab800b1ab6015c0c591530e3f041c35186718cda0f2634980988017455c33b913f1b5e456c6e382171a52)) (q (ReplayFast.packedGroup 6 0x134c1d6c5950759495632d8daaa44308f49105253870a0dfc6f9525186061dfa927c23d05b2005400b815b074a080a926c65b1b81492e22e91c69a1f1e24687524987c63732923d223046e367a922d1871ac206bc91c5243a486090c1228d8ca487366c1208dd8805300a46f45241841e06a40f2523f8cb6367a91ec54d22fd48ee2ca8bd4a47344d40f2523782520012381c70301311e063cf87810be548d61dc89a4a4670c244d05231835e0b6410881fca45f175c12c522d86162cf290fc30b243d48ae3238b51061a2e9a913c055244d48a616c83128d071a0c3705227805e017a912cdaf240e3612911c23d046636ca910c2451b5d451614a8dcc8d0f0a546cf400580aa000c3a786cd03c6004c00291448007015434386a700051b8e37181e6a43f191c1848b3e8e071a543b98702a43b175c12b521b815a062c03782d90536054c901918f0d5d2eb63848baca4331a5c0fe86d78e9e1b5a90bc5d50b79485690a8d72a40f06dc903521585b236ba359c18d00da1aca38bc7070e2d484e323822504151ace18981530e0a1d3c3595211a34a0262907c049044e48360db81dea4171a4404c52099b3a0b646d952078c8e088c1065205809a06d40ef468d8d061a32901c0ad020d480620e84ef09b147fe2dd85fd0bea15b48fec3e50bb147ee32391f9841e08ba8fbc2f305f22eb28fac7ad0deb1e7c37a46d58ee61b528f9c5850c7d47c630085f50555478e30991dd89e242ca8e5c229234d45d68ad8d62a26744cc06580cf128144ce44780d11009435630082868ce71d3c3394d458c9e1e343cf879c8f9b121c09e847c8cf719ec39a47cba15e14123a1d15b0c02472c884916d050e008400d915303bd1d063d6812b8f3e1d0a093c6010c8e049c4eb812b02ce02d43a089b1056a0a1c4cd47418e82040430085f5055a191c093831a8257191c4e2812713ae0c2418d8d64824f191c3e581271aca1f34095831e8f9b049c3a08821025204948f8412b8f96049c6b2915b0bea18043a08101055e0024505819d142613c41fa8d6e824f1f2c3a08a0b0c8e059c0b1801b016a065c0cd88211426018427887cd0a0a04ac0938cec8f9b13c43a987590f3e1d6c3a187b309b217a433047cb8e82040432389c50c0217d4182830d23c51e3e3c8878e8e83191c4e28a0b0c0217d43a0899b050e0a140268d450f9634ac18689b123ba0ab409b80b3227a208408c8cf1026635b42368d6f09e2284c0cd84b120f51f2e3a0899b0c020a1c142804d018e191c4e28a0b0f9a1f2c8ad91ef239604dc059913d1ac6208408b811919e20a3415181330142357c6b6823523ca11b436684f72265355e34b80989a8b191c4e289d706120c6c695cd652262353a3a0c2790c8e27143a08d4322da059c0b18021003602d4695827f1a8a077c6ab8821032e275c184915f1a9d355e6958131025e355c8408cee8e8309e450585f5226247cc41082c1058a43544eb8a210e5a19043d591750e8227d406784171a5a136405980f909e2066c50951f3a26219442fa85ff027a04dc3208d6d089a28844fa82b9091e26c40898a00a1ab183c50585f5058a2884320848922ea27d406790d4a2eb282c25e84b3142613fc8ba51f19a5a1a8467851ef9a86472c69551ed8e7e1d6c3d9472f8f3e1cba8f5c0e3050d478e15689b08e130c84323870923c5479e32391e6a3d317145f451e78e122eb28f2c0590c8e44bc0f1918b1ac11c26186830916ad1bce38486f2a3c70c2c5a251e18c3a13cc33051df835208328eed1310c0217d432382ad158a0a1c8edc0b502cd45d62788d6ea0e7191c015802d1a3a34dc05a817b02c934be131830d05bd1e6e3cd864e8f531eac3d490f68ad3091c2fe85f50ad2002c004898322ea16cc2b7858313091f0e6b085951ad11f068398cf08ad344fc2fa86010c8e0c7c2b482af2262461c8ed831b064225cc4be87c107de0fa41fa84f7224a02946f88de709a635aa27bc15109ee35ba2b4c64706360c7c89f83050bea17fc151856907e60fd4243897d12f6260427a83651bc515a62d785f50ad2156c31f83f5130e182c309865f0f5a1e7c3a187810f86260c4be864712e617d42ff848712f613d46ac8dab046647746b7916d1a5e349a8eec41d029e0b6c45b85f30336165c81c897ea3b708cc11a8d86a39702d48844d13a396344c68b51d98086019a336cda507d6368a332c05904720264349866d0d921a3c33286dd0c8e45fc897828d06320c842da8250a2c3191c105820f042206a48b051d7835e15340f451d580b244bc0f3854d1b45474e371912ea3a31e2436451cf9a9234cc67b91cd8246041a8e5c21b042e35da341c7890d05472668083eb19fd46e602c91b8a38f015c04c8db5021947160528098a3871eac37951c18a3206928dfc3e3230946f62a68ccca3770a5c5cc4d35985230ae2da8c2a849b1b4c69a824c9a27084c68951b9805a017a8dbc6470c0217d4157831ea36b364c2a68ddea3671e6434551b1a24609328d7c28d225d41768ce90828eff17cc327905d0efd46b68d48660a357182c87b91a98c9e41743d4467d8cfa1ea433047a18f42193a8d3c04901091b8e37186c8a13f364c680917f0142427a8d2c68f0f2e1a228d1c03f0109468632385b317c5467e3238cb717ca053c4b2519da27a466e328803f008206228ccc7890e21) (q (ReplayFast.packedGroup 6 0x19c20a6c1b1029a17f42fa83e707e20fd46ec915d1b96336c3958db70bba0024912c5c50aee468650d85b7143d1cae0d8814d07e21cac8aec1b1029a0fd46ec83f107ce17f42fa837f1b9e45742ee80091b2a15dc2a68a190b66286a8aec1b1029a0f9c1bf8670a23b37f42da8be89bfb191c8d08be49b2f08e41218d889afb0a6c2ca8b4499b70f9c1f88de0836305341f681b089ef0f9c203cd252426369a0e6cdaf242634a20d8c1b10146026c050814d07ce35d46f38dbd1a4a484c27b8da68367165420341b1829a0fb40e6823d031a0534036805501321a443cc86ad0da61c740d98cdb03620fc46ef4cdb836608040a64665831a01b4332420187e20fd46f241b3839a08f4036818d00aa026434887990d5a1b4c38e8d7d036205341f3927a83630b6411e818d00da135492785950752080c10083b30b5a004c0d681b30362084432b815302d20c0c03a877f19ae336c6c7c049011935f60a6837f1aeb0f9c1fa8df4839b05341f6814d039a45548c88d31a2aa45720e6cdfd029a467c698814d031a01b40e646c187e236420e6c24500aa0264323820b041e08440d481b707e21a3c3cb86c11afa00bc0e64d31848a01b40c6805501321a4c3c486c90c8e0d8c6988d93236a4902698c06d00aa0264199922503971a443cc86670d1e1e5c360867f00da0154323820b041e084400e8021035206dc6ba802f0032017c0e580ab024209e41c183791a62365c88e8d8ea44b0154323854d041e06a491c415980aa05628cfd15d23230fc46d1515d86fe0f9c6d34dfd829a0fd48ae837f07ce37d26c1c6930f121b2434787970cfe36bc8aa8d9b060a490c02a8647244a06ac913820f03c60484010828d0536045c6ad4d7f846e09046c446c580aa191c6c892411b451996056829b238d05662a69238829b05640a6854b87d6378c1bf83e31be1053693e81591bfe37a40a680a101363704693915b1ba6484c6d584f78b2a0b64203c64713890e862eb8dfc853315345f1414da4fa05646ff8de9029a374c10e8dab0b2a0a649478d98853349f40ac8dff043a36ac036814b0c8e456c6e0866509ee271210ec0550c8e455489f8d99041e0c7c18d8211048606a4146832103c61b143cb86dd04964a020a6d27d02b237fc0368055031a091404c86910f321ab4369871d029a45546d5859505b24974101801302a5053693e81591bfe01b40c68055048a026434887990da636640a68dab0b2a0b640d78202829b05646cc927d1bfe01b40c68055048a026426a814d1b8208742e282991be10c8e2c9877e85330154323820f03520f9491c854d1bc5087612280990d261e24364868f0f2e1b74673864704a246c41918211041a06a40db923903c6360c2a58549053208743bf414d8d221e64333868f0f2e1a240ac806d00aa191c909820b041e349c10881a900564a4403b83a1029a00620acd27d1afe05642039191001249a41bf9248a32349f46bf840707c64a34338d15b1b9d05666bf867102b20284051924922b646420acc15924fa19c46ec823f1afe0fac0c7806d00aa0264349878924e649dc364837f07c6467a93bcdd91b9636443328db6a4e749f4036818f02b219c46ec823f00aa026434987890d9235fc1f583e324e649da946c3eb24e549de8cf8de0a4e70dfc395519f847e01543238d951b9e06bc2a6831f051a07a2395d15b1b9519c693e8d7f080f196c1f58de506fe49da0acd27d02b2101c8aa928f1b3d101e338927d02b237646bf9273080e490c11c824322b63622203c647041e00941d883b307c6082c10885f507d617f42bb818f00da015404c868f0f2e1a243959291251a484c04185dd09e2499c8cf84071b2a15346f052678b6616d48d0814f12c537660058dd88ce305646bf83eb24fa063c03680551b5e361c6cf824324e619c48eac6c90486191c18f828d23a9498e6f283791bb905666bf927302b2455493383e322aa498a939c0a10136028c93983e31b7a484c6924159a4fa0c149218d7f031e01b402a80990d1e1e5c344865b02b14a46015807aa51b34941bf8d1e82b301b43238daf0416083c1088025036e0ec46c283b302b200bc03d8d289aff49f42698deb1afe369411f818f00da01549468099014236e48ad9290a51b49f42698deb1afe4a346d24d7f89a635fc050809b1b72484c69052918cb63732946c6930f121b24946928b1b9a4a3e8ad8008a51b08fc3238d930cb6373418f828d00aa44ba945c65b1bd54a261498d929aff49f42698deb031e01b402a864722aa083c6c98021035206dc1218d7f013200bc34786930f2e1e2433f86c900be078c090828d022e0c7c937829b1b9949f61f4927d1be20fcc1bf8de29a37028404d8d1a842b08543bf528786fe373a942c2130ad14a0e1198836a503456c6e0527f87d237c293ec4d324fa0fbc1f98ddea4fb0fa426983ef24f70dfc6f352799bfe11746ad527787c637d293ad2711bd549266e98dcf09a64922939cdab1b4e134c1f18da48d331a6404c52718cb637a292ec2d90b2a134c26a924f0402080c1d48ce70cae0c0c92e526f9ab2134c6a9526d9bca196c6f15265a4424992935c687240549a66e58dd307d6134c6e652678cda134c6d552659b3e08fc6ec526386fe369a930d2551b5d497e0918108a4bb06cc0d8925b8b5a1dfa92cc1270f8635ca92bcd211a52) (ReplayFast.packedGroup 6 0x15404c86910f321c7436986ad22aa0fe40d882150bba0dfc0a6814b0c8e45fc1f8854aa2ff191c6f28da30b8a0b645eb4ce38d8a0fe40d882150bba0dfc0a68ce307e2462c0a6837f042a0fe40d885dd0d8a338c1f5924300da0154323917f1bb237342e28cbb23621654108820b1b3d45fe0a6837f042a0fe40d885dd19c60fc4323917f041e082c0d4821123a649da926c65b1b31474e036805501321a4c3c486c9029a44940f1828d243d45fe036805501321a443cc871d0da61ab41fc81b1042a17741bf814d0296191c2a5c54b0cb629446d79215249e2f5c1fe83a699c717f42fa8de50aee4942362c1b1042a0dfc6d98db71b8e06c41f8924c842b0dfc0d8806d0296191c10a831f051a49f4362915505460fd41f9907f1aa24a0c6d146c5836249f4323831f051a01b402a83f507e636446f18235031e458404c91d31b4508561bf81b1029a01b402a864724fe1b148aa924707ea0fbc1f9918b19c6377c6f18dcb1b46026416c869117aa1e642c885970cb21ab4369815b002602c4057821503f91b161bf86c524fd36b61cb8dac8d8b053403680550c8e0fd41f9918b1b22372c12080990d1e1a4c3cb87890dba1b2436285410b7a16fc8d882510422487c105828d225e368a362cd9100aa45fc362527f836249f61f98db6a4f716cc65a52518b8a365a91dcdb3249a371a918cdcd0b2a32ea912c5b317ad365e65d85b7196d19962e28a0c875b490c6cb911285a7191c107820b035208448b241b185a60eb40c6915b0362462a1d6d15b075a0b4c3329155029a336e66d8d1f1bba441c8c8c65b0a95441e6e783e51b95377668f91071be934c66d383e51b45347e1f483f31bc10eb68ad83ac99c3026468f8690875b0b4c332915500da01546708ce924ca026434887990e3a0b4c674866522aa05340368d31076e0f9c1f68d75075a379a674c3f524fd3386169866522aa0534036805519c2499404c86910f321c746748d9f1b07373c6ec83e3075a3732674c06d00aa026434887990da61ab4169814d0c8e360c16c8bd502b6055c32d8659002602c40578ce91bea0f8c0fe928b0606169c2cb877e9b07196c6c14ce58b26163c3bf4ce180da191c1f783e91bce373c67292251b4d152e3238de31b5637fc1f582d9247637a21dbc14d00da37fc6d5854b075a37a2169d15b05a50eb619983ac866f32bc2798c92866b191c5e884f317910b4e1bf82d3031a462c1f88dca85a70dfc332915524a249940a6806d00aa191c04c86910f321c746ee8ce11b3e372c6ec83eb07e237346e9859524622f541d58335066e0b6c1698655076e1dfa6eec66522aa4944932806d00aa02641bf83f9029a191c6ee865b23220b645ea85950b6616dc5eb8bd30bb2157c6f183ed1bbd46468c88daa9a6345546988daaa4a319948aa814d00da015432383f507de0fcc8c5837f1b96338c6d18de31bbe489616c823d17aa02642c885970cb21a443cc86ad0da6055c0ad8013016202bc92881fca31706340c78dd28ccb456c332421d843a36aa371c6e30131375e11d912e8ccb19948c58dcf1b1a05342fe85f507ca0fa46e585771bb2153465a85b3196e175c1c28dd6a31719948c5814d0bfa17d432383e707e20fd41f68d7519b636546f385770a9a32d45e98595061216cc8cf8c19196e094c105518b8cca4894921918b24da0f94938cdf10cb637d28c5c5fd0bea0d8c2bb9277031a01b402a80990d261e24364814d0c8e49c42a68bd305b20c3432d8dab231607a2938c18d00da015404c86910f321b4c356814d0c8e37fc6748df51b060f8c94582d9035e2f540ab815b03fa49762c885970cb202c40579250a44b0634332806d00aa18042fa83ef07d20fcc6f38df11b2a3784199824101321a4c3c487110d1235e41b38d55070611546f78df3827a4892344c5410a8e16f42ea8df28ccb1a2433283f11bb70dfc6e54d1f8f321c72344c66507e20fd4921868906fe3642344c06d031a015404c86910f321c74369868f0f2e1a241f683f1029a191c1bf82011bbe376c1d583a70b2a001c68f525b852607a2332c37f029a01b402a86651ba633846e5818f07d60fcc6e692431bb2026434786910f2e1e6434486ad0da61c749188007002a005c19a833702b6055417b925d1b3e0b6c2ca81ff0756195492d525d8c8e484c1058d1d04220ee403d5231875a0e9c6cf83b924263472332c37f029a01b402a818d2462490c04c86910f321c7493683eb1bba199492e83ad24e1497632d8de91b560e9c90983b91a4d19961bf8055029a48c4036818d248602646ee926d0d221e643569277072a1a4c3c486c9065e005400b815b05b2199422a83710a820792332c6470cca196c6ac8dab1bee083c238925c9bbb1a443cc86d30d5a06340368a511b06493c6ee52779b32196c6cd4ddd8d221e6438e86ad031a05340368a511b060e9c16c83b3076a0ee40ab8ddd1a5205a4939c04b010d48c60c6806d0c8e0fbc1f98ddf1b22090404c868f0d221e5c3cc86890d5a1b4c38e8ddb074e001c9278d1f9b46484c1058d1f042201ea6edc24100da0ecc1da83b91bb6347c909804b1b4648c40444d159b0e484c68a52699a3a484c6cf525d8042492609e8118a48318042fa9225855604728aec151138d1cae1fc85dd0bfa17d49128db6821302646da81088ce30f9c6e741b187ce)))) (q (q (ReplayFast.packedGroup 6 0x34e4037829b02461c7a344c015024e015468a806f01321a4c3c486a31a3e16546c98d530d1234ea68fc0551ab635043448d9a9a2b015402e821d1b0e3524038829b013236d48e74ce38146005409380550c8e359c6b983eb0f8635a49039213041601c46ae8d110422026401783b9234a01ea66dc2ad03d91cae0c88d5b1aa61c462ca8d488d130a6c8e6454ba2da34a2187cdaf0a9a361a169c3e90d120b4c1f483a5002a17d432385ff07de0fd41f9814d0a960dfc6b58ce91bce44c40b380711aaa121c053845d17920c3c388454b802a0fd40a683f307d20e9402a8647075a359c037823d2262059c04c8d51014e02d43498d390f12048c35181070a960a6c6c84711861a471a368c45d24bd1b0630085f5055a07d234bc2411b0d0b4e1f482d30d13373c1f98dda85a70fa416983a5802a026c0518d2522da35aa169c01507ea05341f982d3047a01bc1f480550c8e026434987890d460e942a5837f1ad633a489881671aaa029c05a866588ba497c69e454b802a01543238d672262059c6a88021014e02d469c8123020e13de14681ec874b0b4c037823d002a0fd40a6805501321a443cc866707e60fbc1f483a506fe365427b8de6874b01bc00a812700aa191c6b38d911bbe059c0d783a5014e02d400c802d1a710b4e1f482d322aa369c203c3f306fe0eb20e6c0150c8e35940e68d9e85a7101c00a83ef07ea0fcc16983ad043a053412084f6880f026c051840689ef01c400a805501321a4c3c4871106fe35ac6748689226235e46aa43ad802a191c6b381cd1b450b4e00a86471abe07346c3421d802a191c6b48da5039b19d40b3414d832206546ac91311add00560a680150142028c0e6821d1b7a0fa4671421da2b607360e6814d002a028404d80a305a60eb410e8dd907c61b446e643a19b1a37642fe85f50aee372c2a68cb4843b191c0a6821d039b005405080a305a6199400a809b01460b4c0e684f724d20e848aa92548743005404d8d15014613dc16981cd029a0054050809b01460b4c1d685fd0bea0f942bb926d0a9a32d42d9865b070a0e846cb43ad8c8e36f46e78df5080e0b6432d8bd51be216541f68de685a70fa400a80a3013602840a686471b7a373c203821d85b226fa10acdcf0c0217d43238d9505560a4c59f41cba3e20cb40d8d21f245500560d8814d0a96005434b800b00120eb40e5805500ba17f42fa8647137e282c2db81f90b2a16cc504909f07d615da0e5c2150a9600541db81b10d2e00241d6800b00da01541f381cb0132063c10e41cb802a191c18f828d06360c8410a854b076e0f940d8869700120eb400586930f121b0416981cb1b210b4e02a82d28d8347546c34697802a152c10a8647063e1b04119869707d20a340368d950546355468f8ce9015a062c92546978a961b0411980150c8e0c7c146821500da015489786cd0e9e1a5c04c818f19d11b0600a854b042a0fa41dbc647063e0a3418d832100aa369c8aa913f041e365410881a9046a459200ac215029a1b048aa8cdb1b021cac10a911300da01542a581b10d82455492380990d221e6438e814d1b0636043958215222601b402a854b03621b048aa924701321a443cc871d0da61ab40a682d902b6055c00a8013015605a40fe8211042e084c6db806d07ce0f8c1db92570cb602146a0804d1b0936de3238bd50bba48946fa4d818e560854889806d00aa152c0d886c122aa491c04c868f0f2e1b740a68daf1b3e491c1968325183616cc128472b842a444c03680550a9606c43609155248e026434887990da61ab43958d8107d2373a6c0c215029a01b416c815b02ae004c055816903fa084410b821307d234f46928d81009a0212395d15507d2369a360d1490d82053410a81f719b51b068a48215220e45246db872b1b361b04926472b842a444c6db92430e5645246db814d1b5e467c8c8472b8a96191c3955149842a444c03680551b6e490c04c86930f121b2434887990da61ab42a58363229245fc16c8d8d247a37628bfc5f50bfa15dc0a6806d0c8e2f540ad815717a6004c05581690b6e07f46a092630422085c02780851a5145262fa8db70bfa0d8c2bb9243042a444c2a5814d00da015432391491b1a367c6ec854d196a48e40d485b3041a08448d85149829a06c410a8db72292444c0368055248602648bf8d8703970f8c0e583331b2545fe0a681b1042a36dc8a4911300da015492180990d221e6438e854b0c8e0f9c8bf872b841e1cac105517f9b5e48fc1db51498bea17f41b185771b2a17746fa854d24f632da889c18d0ce2462a6dbcdb707d206c410a814d0c0217d43238dcf05b20aac196921f174d36de1f4854b042a191c6ca8da71b9e0904107820b031a1cae0d4821123a5152e10a81b1029a36f4395854b19c7338c0048d891b8e17f42fa83630a9a15dc5044ce387ca36da395c1b10a960854332cdbd07ce48ea2a5c1b1042a0fa46de43ab85b20a6c59f421587f206c40a682150bba152c00491130cca0dfc0d882150a960024889872b075a0fe42ee806d00aa36241d58099031e0fc46e043ab80aa191c34886930f321e2438e86c907563674107831f035245221d5c3eb1b720534036859507560ff465d46c58422477a2a5c6c507f206c410a85dd06fe0534671915524ca45fc0c6854aa2ff37646e58d9f0b8a0fac918454b80da) (q (ReplayFast.packedGroup 6 0x1b4c35684d307d2191c16c924f042a00a45ea815b02ae0e9c10885a70cb2165c05880af02d20c0c1dc91a319ae1dfa188c6d30d5a134c00a8cf519f633540d782d9040600a40ad925d02ad0b4e00a8cf7043b04ec03441cd8a0241720acc03f00c5017602e823d0476363202ec6971b3d00a60fe8013035e056c6c984d31b310056014915b00ba0054203802880bb00a400a9155039a01748b6915302b215a43a18d1282b30054014805d0012191c18f83f5054605646a581931b81073601480150c8e0c7c151915502b241fc1fa83ac802b00a41d28015039a0fac1888d66839b073402e8159011e025c014801500aa191c6af8d63043a44fc107821106360c7c0d49168843b005416983ac82b300a40ac821d076e0174203c3ef0011087610e8028876f07340ac805d07d600a400a80550bfa17d46af8d671ac608d41f7800b0aee153492287c922c105660148159043b152c8ad8d1482b300a40ac821d00ba00241f486650466101c1db46658d8249f210ec1590c8e01543328167014e19a404c806f00e20872334c0290c8e0c7c14680550d1e1a4c3cb87890cfe1a8c8be80290c8e0c7c151801500aa459c8f7466580520564323831f05460a348aa8015230e350c02e88371ac5056601486010bea05642a59131055e45aa2a5c0a1005200548ba4159805218042fa864702b20c7c2a59131055d152e01480151abe08d48ba43a5a26246da0acc159039b44c48db802882b3017400a8d631abe00546b4807100520154323809922c21a4c6b087890d9246bc18f405da2b600a600a80550c8e05640148d651a5644c40b38d150042029c05a805d1b9a0fac6e583ef07c60fb40e6820f24ca374c03781930cca026202ec015005234ac6b2864702ce02d469b8123014e00840ac8d15024e01c402e8d8d22aa367c69085951bb20e940c983f51ba50e9602a854a80bb01c400a80291a5635943238167016a34dc091914d02d2056468a907323721a043cc868b00ba064c6e9867122da34741dc807880bb05640148db3002a34ac6b2864702ce02d469b81231a2a46e433f87970d1e08d40388055013100a60ac801500ba19a48aa8d2107de19b41cf83a514a20fb401443a580aa191c34483a502ce345405380b507c60fb4332809900de01ac671466580aa1a4c3c486a306fe35543328df08d830dfc6de4689a2620e92334c05d002a19a4336c3ed029919a60ac8d7f00ba0fac1cf80150c8e19b43348d671b2202848988167016a346a336c05d07de0dfc1f183ed24e10e9600a831187c61b0202ec015024e0e941889155075a44c439583a5062245541d6864702ce02d4053802102b23454898922100aa01746a98d3b1b0236922a5c09900aa343a02ec3a5062245541d6864702ce02d4053802102b23454898922100aa01c404c8015024e4554388805500ba1a4c3c486a30a96165427b91ce8a971a3c3cb867f00aa3504016866c86230c441d280150a9644c43448191029a0fc46a84689874a490c0ac83110d12152a336c12300bd152e00a8d731ace00541f8866c86230e940ac8015024e0c448aa83ad2262345439592210a960eb43238167016a029c8988015024e0154692807101321a4c3c486a30e221b442ca927924be3502368c0551a661b446d547118e22356a692c0551b4a354c69d8de900de048c22e81089a3f36e46ce85951b8d0c4600a83110a960532188c159074a490c18886898c8e059c05a80a7004244c468a8647041e1a22188c3630bea17f42bb80151ae635a46af854d1a3e05341f385dd062237f268fc54d00e200546b180a100aa0a4c371454b86fe152a68dcd511a3634e2268c4d10efd346e14d8123000934568b68d1a8d830dfc6b543a582b2005402a864707d20fd41f983a5029a347c89881670042029c05a820f1a421b046ef8d511a7201c409180990d1e1a4c3cb87890cfe1a8c8dc810709ee3642360c6471a3e059c010913107d23454360855b24a5348691192471b39345632381591a3e059c010820f016a029c898801507ea05341f483a500aa35fc68a806f01321a3c3cb867f06fe0e946ca8d551a7a048c8dc4d1f802a0b4e1f483f31ad60dfc6b34159802a049c16981591bb2347c2ca8dcd07d6372c1f192869a3f05640e64ce3a2da345a66dc50f090519b632d8d6e875b005492c4159875a056416991550cda1f0e898864702ce008430085f519b519b600a81271ad635cc1f187c282b300541d6854b029a0b4c0938647248605646ee866d2262059c01080a7016a083c698859519c60fac1f18de099c71a241d283e51bbd19b66b583e51acd152e00a81270c8e0f9c6ba83ed1ad6379c0b385950042083c6d3415985a60eb40ac83e324e1056600a814d05a6490c093864702b244c40b38021014e02d41078689013649842a5859522da34820acc015024e191c6b98d5f1ad21f0c0389213041e34440d4809b02b10eb6169801500aa191c051837f075a053468f91552442338c89881670042029c05a86c11a4a0e7c1f5866d1aa234e46c0c06f02460264687c1ed0d260a346874d25a2aa00541fc812707ee157c6d68d250b2a00a632d80289a4b0e5c7004d1f802a0dfc1d6814d05a6490c68f43ad802a049c10083f107da0eb42ca8dde9a3f028c02a864719c644c40b38021014e02d41078689073e0fac3368d911aa2) (ReplayFast.packedGroup 6 0xaac19282cf0c8e2ebc1868b58859f16cc8f34201865a0f9c2ee86010bea191c6c48cdf05560a4c167870906120eaa057c309015d07f632382d90401055e6bf818d00da191c6e38d9b1bea016405280990d221a4c3cc87890d5a1b4c36481fd02ae0c9489286c503c507f600a8d0b031a01b46d79215035e07f410882171a52468c8c18169062235021d6c4d50efd0cd600a864719ee340c16c859523d10b5e1f8857685a700a493a83ad0052017430085f5066a0b4c16b8d9919ce0aac1928293059d073600a81cc875b017419643ab8b662d1a167c1b109aa191c16791e6874b191c68f920917590b3e2c9858f059e2cda19ac2d71bfd0c3e02c925a85ab191c896820a805301746bf818d00da191c014820b04220c3c1f483f31b72379c8c682d4861f01740148647041608446bf818d00da0fd41f9918d05a6072c2698ce905ab029419291248053017430085f50c8e00a46dc8da505b20aac196928905330c9459b42158afa42da014c05d05320f9c16a83a5061e0eac0e5803f074a0b641f38d7f031a134c01487990dfe0c941f3818d245244f410a402980da1ab4369833500510eae1f3805d002a1f040e5430f85b201746bf818d00da191c116830f042e027452987cf09a6366404c81af24310e961f382d285ab0f9c16a43a18d2a0262169c2d71b810a6602e829907ea0b5c6cc429980ba0a641fa80591afe063416982d505b206bc16b8df100da370405280990d221e6435686d303fa0cd610891a3230605a469f83118156054a16ac2d71b550b4e3288647045a0f7416982d9061e0b546de8df1042e134c529430f9a4e0b5e26981ca85ab191c1dc8a4f176a085c2698dc085a718042fa86471a2e36ac6d384d307722ed418682ab16c10a666bf818d00da005467a8d0319ee33e402c80a505b206bc04c86910f321ab436981fd0422085c1098ceb19e601248c18ced010a02ac0b48152840316545d6415980b2486a057c647168a2cfc1d18b3880bb0054323805d041e0074057806519e102be323805d041e007400a80af00ca33ea057c06d0c8e0174107820b0422484c903818d015e0f9414c80151a02005467a805902b102be323805d041e481c909820b042202bc036818d05320802167c2d705a2195c3bf4201a31a0054680815907ce005468581cd8cb6341a057c64700ba083c90980150ca218042fa85ff07d20f741fa83f3015e35bc6b38d651ad233c46af8d6b1a2207341dc82b31a86121c14d845d16bd02be02e83f307ea194490983e907ba191c10781f7002a17d42ff80af19f637346e792691ba6372c0e683b909a6353c243845d187d02be03680af07d20174323820b0422484c903918d0402191c1078299803a0192100c01502b234020e6c0210c0217d42ff82ab022e047c09f847c82b3005467a8d0319e633ac12080350772027c03dd21100f501762fe85f50c8e01740579259031a462c6e68d8d1b3e37641f885950aee372c1d0854d02a22f8a057c0af1aca0fd40a640af87ea462a02ec6010bea017415980af24b207340ac82011b9a36346ec8d4f0b2a0a5c00a8cfb0c8e2d145c5814f121e466c0324201840237ac32d83f11bd1080630085f505660d8c100829305a50856269926f05363662100c2d90c8e2cfc5a284d30b2a08046ff4159839a02bc30085f500ba0acc2fe857702b237346c68dcb1bb2353c2a68595237505662fa80af0bfa15dc0e692590c020174159864705b205646c98d531bd646d414d8b4282b3073405792590c0217d402e82b302b20f9c16c82150c8e0a641678b3e853317d42fe857705320b4e14a8d468533191c14d8d511ab61c4414c42cf8ca2191c5a283a31672453c1ee4215802a191c67a8cef1afa342a0acd11b02b1073605792590c0217d402e82b31b3e36946c38d491b5e0a6c0e683f124a907366d78cdd0bfa17d43238da30aee0c3c5a18b8917320b5c16884d50cae3392057c6010bea017415980af1aca35a46b083f31abe350c14d81270b2e164466c85f50c8e17fc1fa8d67090e35bc22e8b3d16f6196416782d509a102be02e80af07e618042fa82b30bfe0fd42438159039a37346c68dcb1ba6353c22e84d3052e2dea0e6c5ff0bea0fd424383e90c8e0b640e6926f042a364c6ef8de90536117459e41cd8c8e06c459f8bc9039a067443381050526351a10ac5ff0bea121c328864724de134c6cc8de305362d1459e83a308b62ce46fb83dd007e42020e6c647167e0cd46cc829b1ab1056630085f5056600543238cf519de33ec3e083aa815f18042fa82b31b3e36946c38d4905360fcc6a485f50bfe0fd46d184871b5611742698b7a80bb0b4c02e9259223602ba0abc2931b3502be00a85fd0bea191c67a8cfb1a02342c16c859517aa1f041f88577053233fa02ec0150c0217d402e815719e101761fa82d300ba005430085f50c8e05640578dd31b32341c16c813b01620c8415581170526029c05988510d6634fc14380cb1569056600a86010bea34040abc13b0556045c00d913c8163467484740af87e64634169805d230e134c05787990d221d3404c80b102ae11540e684fa82af04ec92040b189a60fd41f480150ca218042fa864719f6340c16c840317a213ec28d84551be502be26983f307ea0fa438e8311027602bc6e78dcb06660e9c1dc81591a3902be1fa83110e3a))) (q (ReplayFast.packedGroup 6 0x17ec158403f80b200fa03dc06b00f51c6e02c92388dc701643714711809e42120fec23d03f91c3e02d91d68e1b15e4850470989ce428a383d02f20551c1600a87c08e030e5484d405f80aa017a0a9c06d02a5078e02c81e283ff01bc0ff415580da05520adc06d02b501de0358076875301c41d4436780b60d9a0f4c05903d1079602c81e483cf01640f3410d80ae0432085c0570215041e02b8106874f01c41d3407980d601e237fc3ff20690a0630782808867183421944378c1a10da21ac60d086910c63068430840701bc101442f8c1a10ba37ec7910f051bc63c887608ddf1e4439e468b8f3e1a2a376c79f0e491ae63cf86b88cd71e2433546e98f121bb234ec7890d391b6e387870c8dab1c3c37e46d38e1e1ba2368c70f0db51afe38786be8d9b1d6c3ac46c98eb61d22362c75b0e7d1b0e3ad87348d831d6c39446bd8eb61af2358c77b0edd1ab63bd87628d471dec393469f8ef61c6a34dc7ab0ed11a5e3d5875c8d2b1d3c37846938ee61bba333c7990ccd1a463cc86c28c9f1e9c327468f8f4a193a345c79d0c9d1a263d1864e8be71e1c2f9466f8f0a17ca00cc66f003119ae33580188ccf199c00c431385b2063411e83128d0f01646eb4681815a015c8b846738c524402175c64705d50bb632382ec85d3191c1744671873e034a0a6c18d029919b600a91c88c7b189c31e4669808a4202332c0151a15196600a8d068caf00546824597802a340a2c8c0151a01152e00a8cfe89f7005467e44d5802a33e2268c01519ed101e00a8cf48807005467943b7802a33ba1d5c01519d90e9600a8cea866b00546784311802a33ea169c0151a110b3e2938348853304dc8a5421d830a194a0fec06f031a0b640a982030daa1ac20e6c74f0e09072e05092368363090402c818d245206c489741b38252062c002c297000906c636487890e01055e14982951e0d02c6058812682a313cc54640d3a2b600a2058c0b101a6053c933896881a7191c88e40b19b2e16d465a40af8e0e1c8a01fd12f03f2427201cc0190ce61b32014c0390f8600a201cc0290c8e059c01080390c8e083a01cc02922da052c89886010bea0acc0938651007234ac6e68d8d1a3a367c2ca8dd907d20a5c6e783dd246900e63238167003645340ba916d0296049c8988065002a194467a8d0119de33b467b8039053616540cb81251a1621641f483a307ba214a01cc1b1002a194467a8d0119de33dc14d83a30b2a00e468583e907b900e60578b4a805300e40148d63002a33c46b286010bea0cb405883251a860ab414a89a2805300e4014915524b2005467886010bea072c6b882d30622357401f8061028e05046b68641050a34b431c809984fe267a020ca2f153e0b0c5314039807200a400a80d319f500e602082d9007200a48aa86010bea191c04c815101620ab40ab83a5039a07f40d98d52839b191c6ad8325052a2cda0abc6010bea0ab40d883f502ad06ce8a2829882af191c1d589a082a300e4196409980820b6401c802922aa00543238cf901320cb40a88325174d054600a81568133005467c8d011a1607341f385dd0669010600a802922aa33dc01c8d9d0c0217d41968325008200fc89e8d49055a1a1c4d140418052455401c8d9d064a0cb46d286511a2e02740208daf0cb636ac1f385dd1b4e0f742e283b917f5010601c802922aa0cb400a8cf71a4206348c386010bea0fcc6d1805b01321a4c3c486a3008200748cd81ed211e0ab2020c01522aa33dc89e80611a9204849354039805205440c680390082034e30085f500ca00740f6821d0559010616c80151a0200540d98d0a807300a48aa80150c0217d43238cf705a635dc020803f227a01846a481210282015c056868724060a141568d330d3e00e413f8797156a2afc34d814f01a5010601491551a2e005467b8da50ca218041698d77050a0194020919b008a34cc6d083df02d609fc1dd88f282a300a40a882cf229e0c421d5c29524dd0c460e5915505a608bc12b8065003a47fc0f742d38c0217d40218a8f227a0ab2167c2d9002a191c1fa87c1137d072e2ad921682af0fd43e041518052455400a8cf7223200548aa8cf707e6368c30085f50bfe44f40308d49028e1a1c6d4864109060ab422d81f3170a156c8cb405d821e0312014c05d005235a40ab8d6307ce35ac00a8cf11abe01640388d651afe0cb40a891c5032202c46a14157805235a4038805d1ade00546788d631abe359430085f50bfe055c19682ab03960c9414984f509e22d3c5a98519016212020abcd65029a357c02c8d7f1ac635ac8e281518d261e243648d5f1aca0a4c8f2402980ba0054036802919f637346c68db300b208d416782d307ce19c42ee8151238a1a4c19687890d46055c090813b1a9e0a5c90141519bb236342fe85f507e215dc6e592510a9a05446fe42d3802a33ec6c686010bea374c26982ab065a36fc8ca8d7b050a34dc13f8abf15c60a5c15d8d4f02762112167c3f51b6636346e984d3065a0fa48c5801519f608d402c806d1b9e471434886930f321e2435686a30162353c056829702aa041c0b48121033d08060228062805301b402e8015031a35fc16983e7005234046c98db91bce016405280990d261e24351832d02ae048409d8d532512480a0abc19f2336018a014c02900ba0b4c1f385dd0c0217d419681570402) (q (ReplayFast.packedGroup 6 0x46ee7fd83991ffd07f60d781fca3730ddc72851b58a4a14e28d7c6030bee120a8d4c58b0aeb149429e45718aea17dc2b851a5883e139468751a38c2619728cfc08307c1467686e8436a337105487951978a96194a73bc37f06fa39da8c8c6290c7d1a96067843683d31054217410d83d21a94086518b9ad61d428c3c6610e4b1c943d9517f8c5618fa85ed16d217945f61118254a2f707648bacd25050945c62928572a2db1ce43a84005825200128b5c20f04da0baa8b4c1ab048607928b3c4e70895459600f8025208e113a8b0c55f222d452609e81a482ab02ac0b58154a28b43fc0f65143864a094289ec4d302b502b60c580ad021944c602b81931aad44be05b801d04d203d2896c1370231449611d81e8a23b0b044cf511b86be013429e47478d621d1a88cc6150c75444e2d683bea20f107c880c6310c1143ae2d184f11aea17b42f48599214744dc32e50a18b7a002a6bac4f10b4635d4839509f8c2618ea84ec303213934ae29c853700a234aa84ec5ad00ea426e34486a307854216318847ca0ff09ac0708288a0e713c426b46ff8e461bfa82ec1330a1140d6041822ca057012c0464fb5865a3ec612385cc9eef07641174f1b89821902785cf1b05263c2a7acc0cd1bbd188e3118f238a3e1dfa789c60d1d4f098c7534f0987fa172a74dc25706593a5e7848e9b076a3a5a784c3b907763c82755cf19052e3df274ece9d052e3aaa783c3ff0e4d3c066c285049d6b12dc68f4ea7861a372a700c5f30d8610ba6fec4e907b937d62d7865e9be7181414246bf89be12c467d41718c9e1afc0b84df18432084c75a4deb9d4e085c7ac4de983f2166a6f3c3a309ad378620b84309bbf105424884309bbb1b4c39b45078f661b342834ddb8b12190a6ebc6890cf2172a6e9c6b10df1373e3bc86889b9b46a432f4dcb85ea1d6a6e3c4f109b119ee33d84309b831bf43d74dbd8cf21a22672cce50f4136e6690842e9b6f06f40f74db5a22e06d40f6862f04aa095c0ef85830a4a14dc19582650ca6182414382ad087e060c83d4db3809602226d7c5e70bda117a6d6c113083e36ae24083f1090536a62d385b70d161eb46d0475b8b4e07e43ad41c3838607143044da7a072125427787cf82561f3a6d2c06f0466355a6d1c3330a9a0d9a6d0c61b0cbd367e1118d9d836e081a6cdc0231b02411c07b4d978f521e2a6cac3b9076a3a1a6c9c5cd1b2319e43c94d8d8e8213626c4c4d3074d361e1ca838b1e451a3602680fa80ef1a3403b4d858d9a1a3a084c0570211360e02880269b0314ac6bfc62f0c1135f62e282509af702ec08f4d778b360c140fb82e89aeb1b243d987470d6216cc2cc8d718bce19726b7c31504da0ba26b6c7ad0a3e1e026b5d04d0cb935962fa87909ac7100485b4d5d898619126adc3ff216d35662fa86529aab245c17e8ba29aa70a547844d51882a122c2184d43882a350a6a7c415091613cc87584309a97122c6a4c4f323c2351e2828d458d9a1eca6a1c48b23c210c439887ae9a8317ec1434d3f89be194a5f1c4df0895057e3158be281ff02d40af40f981fe006c07c4d3d8b66197a69dc1d9050934e629b8d37869610ba699c6030a6d34c634486790ba134b602583cd1a570cec1b04d298c8617dc29c4d278b121912692c6050a793486361868e9a3f18a43204d1d89e2141268dc4151a2f1cbc217459d8b46167268ac1d90511344e133828899b3020c66c4d1183b20a2a687c35908a1342e0898d098c62121a683c26519ed341631882ac9a07107c2274d018a7217f43294cff8d121ac42cf4cfd8c0614e429b8051067a0d8267dc41f089933e61ac853c99ef18c408982ac99eb191c329459d8b661672679c6bd0d1d33c639784f319df1d4c2814ced8a52009a675c4f109b533a620b8ce78e8a3396398843099c7076484b47c18a521f0266fc69b0f353376250842f069633661f083f90a11335e2fb853c99ab03440b84be38b1218fa35bd1c30d6d2eb63cd826123860b8a5a2cd450c752cfe3518746967b094c2ee4b3984c20b8a55ac78f0ed91f3e3a9850482af1f3c0ab82971eed294e31d842f0af229461a5853690cf105c26e471580b21c548cc91390792003c0f2485380e24482428c01b03bd19be356866e832306440c588508323064477f81931e8506460c8818d032a3c02428c18f031a3c62389c05708ba35e4389810c908b21147da838f1f5921161bc83831f611f3e0ab8f128f8702ec0af47c18a4e009a3d5c4e70ca50d0e1a183410c111e9e0c186528f4b13841ec47a3867e0d823cfc41f08951e762fb863e8f3309941424797834a067c3c8c4e30ca51d3611d81af00de01641e48d5723a21b5c3a647898baa095a3c3c09b0056017a0c3c1870ca51e1627286528f070c7413682ee8ef703dc07f80b705091dce059811e8edf01441b0475b8eb60b723b4c2a5053e18223b1c2970d021a940f346cb8d961a1a3b0c26105b901e61de80788ebb139422643d5830e0f54043475ba3861e6a3acc33906c11d3e22e810c8e9b078c101828d059a0c5a36dc6db0c9d1b2e365869305910936119824d03fd1d268bd86808e870f4c044473f825e017a39ec4e103450cfe19f833d0c111cd602f91430d011cae1ea86528e5346a432e47278d1e1c9636685028e471b04347471d882e0d3c21742b1823218c415542a98552) (ReplayFast.packedGroup 6 0x32ec9698cd325ef4aec20b84a119cd05b6433816d08614bd68488b20a5e70c14978c14b05d54bb62c2852525ad4b1e2c291e6a1a710046c244338c8e194c1e584e107de0f8c95f83eb03ee0e7c97290d30866183c97692c71277183c851909124ae0c0449d50a3a596321c63c861b0b4213c485152eda5ca07dc976857925dd4bb630792ed259a4bc42ce92570eda1dc435883010d921ec44ad895110ce368428f861b082e052c18286fd04ba0baa978d2cd1962330c4af84170a3e186c2d080d10de31db439886f1086a10c41ba854ea5db4bc42d1859d0b664bb2978d2f112ca4b6c4ab52f181a2283496ed2bb082e1d1439892dca5c3147c67f443383ee4bbc2bc843325c14bbe3ce85368867183496292c316462c9c47c8b190a3e16842d19257082e1db43b8876b0e621bc43648777227a13742e5837b02da0dcc21952c3a58a4b0c2d1859d25db1dac3bb92eb8802172a961cb1f25b62cb2869d2e91dee322c63f8c772586321277bcef71425402e27a900a9def3bdc27892bb082e1d1436487310f66434c971896301a24b72869d2d325b93bde65d8955196a034420085b521a63bdc64990e701f14ba65928b31160e2c7459584f125764b9e3a092e2a5cb161486652e38c3616d432e52e196024b7e584909116054b7624f8430a5b74aec3a385a0a5ab4b5464552d985fa2b8a96bc6270ad924ce18082f91265402e1b2900aa5ab16d464252d392d2034464545c793b20ad44d945c38b8e170c77b52d184820012967c93b2122250a963cc81258e24f2966c5b30b6e330a965c5b30b6e321a964c4f109e6319a963c30124ad4b162d985b716594b0e2da92c189e2100481052bfa5221cf639e8cf4a57b4a746118c31180e431460d52bb882e41ca862c41720e61284862909ea57310bc22f83730a054ade24f848d161d4ad601382750e1b109c30447018e1a1c02959c41725574aac43352b1a09a4782957cb1d164a2ccc20b84a1255b41cc955d0c9085d434664490d118e14aa627a8c98a54f02cc15752a5884e045468452a38b6e4452950c2b513614a7e2fd82eaa53b0b0c510529b844614f294cc2c3180d4a5e86290faa52b431c3a8529184a64a42949c3cf0ca54a46205928f87de1772946c4a1086d4a2e1798b38a5130b1441046db8db60ca2934d2690b414a1e1b2854e8b43147c2db85a0a50b13cc28252838b1a1972940c1b70a7949fe0688d50a4fb1b0c3ca909ea4f70c243b0527986122f7293bc5b3222949d615a8b92a4e323fc17e8aeaa4df1ec432f526d86ba49ae0ed853ca3eb47d493252698dfa1db2933c60b0c1a2c2a932c5b51b41498e66482c3184524761798301123949862bd85b5209d497e2448642a4bb0bcc1808920a4b71a2c3c6909ea4b323fc17b8ad8a4af16742d18cde92630c0417c8930a37346e456582f711e1495615c9253858a203a928d25106020be4494525191ea0bf456f524f91fa0bf4574524b892631b2923c25306592f6e2db8bdaa1a316dc868523185e60c0448b4ac595ae34bc5624bad85e62eb255acab5213d477e179830105f224520b8c60d060203440b851d38b3a23fa8dcc2fd05e223ba8cfcad705ee23f28a1cb351666337c2ce513d8c36477a6f8c237228537ae6f88dea9afb02946be4dad896a36b2389c1930e25072e11a81caa23b0fe491850f985ee43e206ac0ab01a9199e02c8666a1d70e148dc5005a3a64012848c5b321d53e860c7913c9af30b1c88e4079813e01e2387c23f0e1d35ce02d8d789ad3051c0344d6789d2467a6b0c30b21c9005600a90909abf01b40388d6907d6359c0378d6122aa357c1f78d730bfa17d49234f9f85e6492a363c5570d8d0f5602383d49c6b3e847cf83791c6949362f684dca49701b40378b38a48f15342bb87c8a48b0ffc2815141891610ba6efc26d05551cfe0678dde8d4f185c31d41f1a10a0a62083c6c10ef902460da81f0811f0a5c09480a9005a02440838097011e079c8a0805e812300b4353909922721a140f380910e7d490630382aea47f099c175523d8356078a892c1af224948ee02680fc9aab355417882f7125148e654385ab191548de1808303147148d626f844c9c1f04c4707523186fe3f9a915c62f237714942b6470da3761c328e7c2ef0446429a380d1bb1cda1c0473951bba39e46ea914c0d11a8501de015807680f7027c03d52258c120cfc911c52d004d413e309904f0cb90e9e19883b5074d43fe177831e813706f41044077813601dc02f46c78bee17f43018691a1fe07ba0e7c1ab03c6073c34886c6a277012c0424ed19c2a04a476846dfa2761b7c125521f8922125c24e8c82a4370be412f877ea4331394228521786e639aa90ac417085d484e39787530a11345e20b8d1683cb1b1c0f24d859b0a1422908c1df0a79482621486089fcf3f9c1c583911ffd3f9e7f083971fcd199e03781af0ccd481e31882b2a407139c67d40d5806605ac06a469d8d3a1aba8f8c53723df180c22851e986e6387a8dcc37d2371479e2928536a3cb07e481e51df8b6a153a8ebc5b5061636828eac381071a3932802d0051fc60e647f35005871e0e4480251d386f20e141c18ff4a39f0e0c1bf8385203547360d7871a9b5b18c46d646df8d221b7a8e4ce6106ea395a8e2d28509a1399633885909c1339941dd8e08a37746ec1ca83972009))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc48d864b0a3a147c48f92ed0aee24942fa926120a62472325c41705e60c04326864b0b3e1db43b886c909ae4aec27a891d123241543a389250c261bf413e825f0912421448146f78cee0fbc0fb839f0dee071492c88fd0af21be447a88ef23a616cc848877111f21b24829886705a2376237cc64d03ee0e7c17b8acf0b3a16cc848876b02da2b4c3bb848909c2146c1fc85ca8def2b4417b88f68cef49748cf4127807a0fbc8b983eb03ee0e7c093860f038a1f9c40288fd09ba495c46744dd8c1e495c2bc89410cee053c59c86f70df21bec3c786b10d92219c26e8c8f0826107484f85a118de1224643862d08f919de5f68bc501a24bdc5ef86770a4a15dc4a6c5f520a519de2bc8676928315e49768677029e2ce437c86fb0d621b2443385a1190d19de5e28be5082e034433b480583ee0e7c506860f24ad1f9e01e8127038a0fbc8b983eb073e282c67f896911fa20144b587e720a617d42fe85770b151f9e30987e6900b250497689630b6a402c4a690e701f244cc40292dd094e257425b8efa99ff071430783eb03ee0e7c47e8579138a053c59c86f70df61e3c364886709ba136c64584130bd210742788c6d18fe1d1c8b5863b0572122497d4747896e18a423e46f18a3e186c93446778a3e186c2db86f10b4117961f783e30bb1178e16192911835049e01e81f7073e07140938acf160223d45838b09029e168c170c2e10bc617942cf874709b90b863cd8cff218e4932093c03d038a07dc1cf860d05c24c640938ac52376477429286770a79049e306931922862b5c58e9309029e13840938652a3bb105c306834b23ba23fc95f8900a3bb105c30691dd25564afe2d187a10e62129421752ab882e2b640a784a5255547763068adb166a053c2d1905f10cd07168b983eb07660844107801d004207140db80fd0a7a102c1f783cb079a01942ee82530ca60c6c1d58597231a490c18883a5029a00cc03d4ab5964215e42c18b1b094a2ad42d042e18c1a45cc1f581f7073e0b8449e9319158a46ec313858522e146ee3069257165a2b642d0814f0ee21b244334ac5a4ae2c7a49ec58911fb083c372c1c5036e14e2170cad7163a23f4372814f0e961b5456282e105c618ac182825d05551b9656b8b1d11fa053c4334433a3f6194a01ec3eb03ee0e7c32392bf08660fbc01e86e520a61f3c180893d12811f3e58092df160d1b9632387cf23ba1b949699053060216742d986130eda1ac43c787b10cba46ec20b84a504f946ee4a884a109e6446484f894712a615e431691baa5a70c044aa926120a62572930c41709424aec13e87448dcb191c8ee931320a61b9291ec8fb05fa2b9a8f1d2d911ed1b96325859d0c261db43c7873123c6149491e84170dc948f658c84a10835478e2ce876d0f1e478c848926f1645478e58c8b1b094244628eed1dd060225ac97e905312c1477659992f520a62ca23e7c6470f9e47741808957082e129413e87452576414c4af51dda0a64c5a3e7cb35060225b201ed2bf0866081432381f7073e4c54307803d0f9e45ac92b8c7723c6414c63f516ba4ae32323e7c3ef07d60e7c64787cf20a63202529c4b908f91f3e3098c79191607dc85184f109561f3c3c6878b02564134675866102960c148b582b916ed1f3e84f8579057248ac5bb403da62a183c95f843307de08140fb839f263a1f3c01e85a30d161e8467f878d0e6214742f385ed0dcb1294529403d8c8e0fac1cf9053007910661618c1a807b184c01e84a50832105c372843101a21f9e8ee895c8dcb129436187950837160484f4419894a1494309864712aa32bc06885812166427c279878d19261cbc31684310aee104c304826d03d900f601e84170832106c21880d112ba258c278926088371cb436190c70f2a4aec88c8cc08833122425092f8807b184c3f38955195e32d406884a10b6a15ec98791190f1a1e4c372872f0d5a10c421b85ed0be2106420d85510502090414981ab247a00f401c51198af644623e7c3ef0c8e0fac1cf92d320a64c14068895f0f9e255a98fc3890a054c16307931f260a105c25284310e5a1b0c86387952576427c2bc82b924562e52982c52519621284990878d0dca1cbc21884370be24c12990d09f0af20ae49158b8ca63f283420b926f1986128467392baa5a7191c9699053198d4c76307864703ee0e7c98e9257197a25ac20b80d1264210c439690c725764c7a990c49f263f414c664531d8c8e0e7c65f896d01a24b748298ccaa4df186c2db85a125e21ac4182926ea5e3105c28f861b0b421db43b886fd0d9209749788866a62b4afc21981f7073e499c98a8b0724ae2c2298cc8ff24ae23f298ac39f03ee4afc21992672286191c98a905326314c6e2c0863a8aeb129415e9041158e4c6c3c6872f0ed610bc2d0834b0aea2cb298dd09f0af248ac87d8b2ca633495c98bcb27163e1f3e25084f10f9e4aea98ac39f03ee499c8a186472627414c98453118f1e15e484f530f8b6a15ec88a530d855a4c2e05d8160a613184c58e8b3123ba2c928a1cb351666168c8a150c38a3e430a983c2c318094c1614081c922dd05b620b876d0ee21cc4364816ca6070af456053018d9a142297fc30105f224d2967c90105fa2bb249ed2cf127909f6398827d08614bf68488958a5f742145ba52f9891e12a464d88ab057212140898b92a5a7) (q (ReplayFast.packedGroup 6 0x16dc6d0403d807a05c439e46b7856a2de233bc2b5171d13760b08782838b0c2c5b741718c8e094c949822c807b00f40b881270cea059c6af906482e300f40b881631abe414c0b888fd038a0fbc1f5803d0cee45cc0fb839f0fa21d8c35b84dd10091ade307806d0f7e1edc2d18bac8cef01b403586770faa1ef43f187d919aa1adc7cf476386020bcc3db417182e21d862708cf482e305c41e38cf482e305c41f5803d0ec633d20b8c1a3073e00f43b882e719ea1f441f783cb079e0fac0fb87b50ec21f4c17381f7073e05c43e485250a7a088c19641718c1e01b403581708f6b1f44307806d00d64b943e487d70fd205c63da85a30b6205c476587bb09e21ee23ebc7d11dee1f8a3e9c7e50fc242443ef47d18fa21f543e990910fad1fa649d87e08f6b4bc43f54771a522068a3b1c06d00d60f3c1e58ea11d460dcc74f47618fda1fa43de87e30fe6034497b41f183e212123a5c5ff0ca51bee2728cf48def0ae44d9464b857226c22f2c4f509ad178e30e84f523590f861f183e08b3b1414857863a883724c492744198956126464d403d87d607dc1cf803d09d2020c5e283ef0bc619d40b381890bca065c0cc8143026e121420c841b0b3a1bdc37d8cff0c951bee30786fb0e960bcc92b474b8c1e33745d146fb991e320497690a28def44cc63c464b98de369c640459d873e1f3a20dc1f7073e2c1c5e18c0718fe31dc8fb8c6d0dee40e220cc3eb010613a433a81670312179409b8143090a05040cc819702420fbc8b9841b08321674329833522be195c3328407076e490c82485b10ec51676306808309d219d40b38189018e0fbc1f581f7073e167420b864b24ae35d417c82f31751192e20b860d0c96098437892dd19964bb4661464ba5ba2f7a2cec60d0c96167492b464b983a32c45eb864b19291be61798bae8c970c246a145e581f600741074419810617943258419033221c220cc39f21961062325c19b010633622f2c3ef22e60fac0fb85e50c961be437d8747a53a30c237dc4e90ca6066497685ff0bfa1d1c93680670cb21994203854b0a9a13d465046f983ee0fac1f7864b082e0e7c37c876125da1bec3a5476195ae30c23a5d1f717ba308c660927923ea1d8237dc41720e613c40958753093e141237cd1f7185e331c5f490730def0c2437b464ba3ee2f5465d8cbd18360c243b086d50f6a49949768cb48bcb066c1f7917307d60e7c32584170bca1be49768cc9093e41cc2788401025633ba37cc4170df23324667907309e24b9a37cc4e90ca642ec93686f9198216d480586651936439c03346f980ca13c432c464b89d232ec65e92ed0ca632d485d85b524da019433245e589d2331c32984f1217617d46f18d991bfe15dc8de459d85f20bcc5d3457585f20bcc5d8441b8c1a0fbc1f581f7073e106c2f2899b0c96066c4b4859d0ae9192e37c819b15c517961f7841b0c1a45cc27483eb03ee0e7c325819b0df62b6c2f291428df713a432992ed033217f4962926d00ce1992325cb31163a2ccc32985ff0bea17f43a3857716262cac2da900a883707dc1cf864b08364c2237ccad105e22b1220dc60d0106106c59c909115a6184c2d992570b3a1dc435886c90f62219c168865e88372c7c58c859d09421db43c7841a8c970fbc1f581f7073e23f42bc86fb157e4bb496292c325da2c8c2748653217649b46f2866506ca019c8738b0e8bcb0bc457645e3978a0fbc01e8083252217942f189910c9623f42c1906525322ad41618c03180a13c42db8dfe8c974a441f788fd127a160c8328c8d178e302c64483090b6e37622f1c03d01062f142f2929103ee0e7c30685e30c961d2c47e8583156a105c37c82c31752474c6104ab5858627423a5c64b010617942f1860d25220fbc8b983eb03ee0e7c55a841723ba23f449e858320ca1d2c5f091d319891d2e17c84f12576378c6cc8dff0e96153436a927b17cd477694881f7073e23f449e8583176230b48e9c2610de12ad60fb839f156a0be447e893d0b062f6465c83090b42374c3b04ab5927a307a325c0830bca178c1cf864b0c6a2ad437c8996956b07dc1cf8ab511f9192e04185e50bc607dc1cf864b11fa24f42c18b2925b62cba325c93d164117962748199041e0074010816701f606222f1c64b2522020c1cf85e50bc6432e16186f91845179694884e903ee0e7c50585e5127a2b5e17c8beb19920c2495d86f7a1961d822f2c3ef22e60fac6188c230ca613c42f28dff23a6161c614464ba5220e7c56b8ae90612477432586f71665477658e83ef22e613a41f5865320ce17946ec85871656474c27a84f116261d1c59251d39bc615346cc51bb8d1a467e0b38188a2d70b0c162886ca267183c66e8c009df70b0c15c8b4c90e70b14161887296a30ae45a84cffa12227c266ec2f924ad21c616282c310e133661cf8a0b0df2284a5f2c425004d2f16093803c96731be45934abf966a4bd45944969882e020c274839f0eda1dc439886c910ce052c0c480c7086a0d2c1f18d669283187c185865e92372b7c15e8aba92334c0c57247e7857a2afa2bac4170aea2baa37dc64b25da4ba2325cb1d0c962c1a37cc41709d24aec3a2812b0e621d4c66e46f783320b1c425464b966613a459292af09424aec1a5812b0ea63362093c4e919e900f61f581f7073e00f48b983ef024e19dc37b92310602) (ReplayFast.packedGroup 6 0x2f7e5ef82089d3f2c045158b03160a2cc62d38b3097470ae45b98b6f16e22cc62788cd4807b05b41cf8f9f1746300460184f1166200f48588a61180a169c66a4b3187d60e7c5f783ef0b4a2cc466a8c0497473e7c0b68e9f17460e7c85882c318f6320c64484f1007a33542d38a8aa1630fac1f78b3097470fac1cf83b107de246c5988ba3058631ec6418c3d191213c4824c5a519a93fe6858909e9d3f3a7c7cfcba315ad3a7e0b68b0116060fac1cf84f11f3e00f451585a707de3a7a7cfc3eb073e2bbc1f785a51d3f2cc45828cd595a244dc7f84ab5856a2e2a4aac41711e3105464b476d956a234c17d88f08b430be418082ff11b105b66958cd50b4205b41cf876d12360ec420583ef024e17644ae895512d615e48624bdf8a524a023f2c65d17be140a3b6c5a1073e0f8c1f785d9167a15e495e899a878f105c306851f0b6e186c56883c70eda1eb437e87e50cbd16862d08d2b87c63e7a591d0c70d362c8a2d0c5a119ab2e8c48d876107612e8e1f18cf509c6138482445a182da18341cf8cd512360ec420583ef19ea176427485790b4234ac475896105fe127c5d14d2b8c1a34ac13d88e305fe12945d14d2b8c1a254447084a105fe2e8a2d0c8f71202431447c43c78a3e105c306812b0ed61e0443383c70b410106306827b00820bfc2d3868905861ac485d4d218f663fc266accd504a61efa66ac60d07d60e7c66a8d2b1d3e309c17c803d18b20fbc2d28b310f3634846624e9f8c1a0fac1cf803d07620f8c1f7833b16623a7c20b92bb09e21b243d98ff1185a317c17c90629fe316dc30d865c9d3f32e462885b7069e0fec7f84d2b9ff20fac1cf803d07620fbc1a38b311a5615e48a185a5094a427c161878d1d3e30828a1c2c317e93fe61f5839f094209ec01e83b107de0d1c5988d2b0af2427c3c6876b1ff2169416190bb95a230627fcc2c317e533561f5839f007a0ec41f7834706762cc4695857921762c845948afd19aa13c41a78ff8a177265c25090c5213e2bcc58d878d0b4a3a7a857c4171ae900f6093803ca1470d3c6ba505f85722912595c2b9148509ee20b86130c1a4aec27892f716561b2413d87b3250617ca595c60d2576498482f47e5860a0974174416d87d60e7c0b687e512360ec420583ef16622ce43b08b2b01a2428c50992f714152cae58e8b33164a2cac24f92972575428e65e92dd19911f960b4803d215d0f1e0fb90a282db05b418080d102d218341f5839f217600f43b087e519ea0f1c1f78b311672450c2d3879b0d362b4465c92dd1989450e55392dd153d44ce0a582ec8fcb1d8418080d1073e1f944bf92f712f91f962d384a50fc942ee1d8891b02d242be1f1904987de1f4e59e83b10046137419d834725361efa3dbc6290c1105b6323816d0f6e05a401e87d30ca648dc1e38f9f87de2ce23e9c64702da1edc0b4803d1f3e18341f5839f0f361a6c67a83c707de2ce43e94f9f8b4e28e42c48653078e2cbe1f785d88fa72cc45688b2e8f6f0ec41f183ef217605a41d8802307de18341f5839f1f3e0fbc1f187b716724b3a3dbc3b112360fbc1f5839f0f361edc34d90488f6f0ec4011802507de0f8c1cf84dd03ee1edc59c87d3165d33762708cdca147052c12e82ee82db05a40b690cb007a0e7c8518303215d428e0b690cb02d200f4899860d0f421e3c67a83c707de428c2ec5133873e169c857ccf509c20f1c1f790af146217643a284a12621432e1d883e307de42ee59e891aa15f28bc95d8a3089bb058426e416d82d205b401e8ad696472b4458d92bb164505b61cf83eb02d20fbc1d880231f3e42bc8f18b31247a2b44252816ca15f0ec419d83470c1a1e843c78537214715e4252909ea0932b445988af69f3f058430685a515e62cc457b926f03ee137626e82ec927b1cc449e84369df709b46b783150c56026c1554ef789e61972765c62b05553a8e28f85b7250d33b629f853906ba33b2750c2b916e13a7e3b58ad09747169c3448ba30af2160c92d89669bff1b3436286c30c3a105427992b89beb18148534de38c5e0aba6ecc4bb1b7318a43214da78b1246426ccc6291bb51f96306864f0d1e496c36986c30af210c421b85f106961f941404d758c1a36e239fc60d0e7e1a3a690c69b15a1323e6b78315191d33fe318811309011cfe361873e99bb103c28d4cd9894a496a66ac5b7165d328620785d8991f026c6ef4be98b6e2c8a5efc3f90b5e17625e2ca6f150a16945d34bc385722d72520c2b914812ebe2fd863e975b10542184ba78d122e8e3588ad0967316242ec4b318b061f242b8922b151d2c4e15c8a3e9237009400f891a95af09543df4ad18a3e16dc2cc4ac58b4e16945144abf8af237d42ec4ab586060bf4513496985f20bfc530493d8912191249dc26d062a0baa498c0750d1e1b041e0491b868e0cec908487186c214f2402c049010d1ade3f98b0b0d6e302a3f9cefb12351fb616189cc8fd70ad45cb47e98586285a3f2c1c90a7d1f8e2db8ae68fbf11f43ef84868fc3342484287df8226133a3ecd213086d1f5e16189d68fab17dc29b47d38a4a160c29c853703b61f4619d80268f9314942c185388f7f0f8c94747bd862a0cb23ddc07304611ee6182832c8b0f161c96b47b78b4a4b823dacd21086d1e0e1fd8d848ee318b42b647638c8e09b46c0473d89e63c020b8c9991336))) (q (ReplayFast.packedGroup 6 0x24ec98a932107464aea562d26704f61cc490a9361069e4c8213dca3504da191c347868b0d921e34562827b16412b1651a8dc7215e052c1a5934924f109ee579834f21f635d413d8b1a946b2b149848a348e472bd458c8b25253a0e8c1a790af2566498457244db92362bbc5808b0716060e8c27883fb0f9e3a7c9b284da8083049c02087229f3f0fec24f8502997331649a28cb320a23322391d36112364d8c96e860f04da47dc3918cb901363e7c970d1d3003a00941b08bdea40f02240c44f9f8d1e1b24361826d02960b9c6e38c5107f60d3c97090ad114e325c089920699734b74307868f0d9209b432382ef05d2052c1828dc718a232e41a7849f184a104c6ba4723a5ba183c3cd869b0d1e1b2448d8c59268a32cc66483a3069e41447cf872326cb052c2c19358a6c74b743078c7b190632345458c3d05fe4c4a020c04126c335bc04d893b02ba0c546ef82a90c62065c08c50c9882e41426bfc5b30b95345e00e802506c13366239860884f7104c61240418c1e09b4093891b0c8e01041a58d7f04f60b0c66c85790c7233f49ac8c250296345c9b092c1242a43246e353618d1642bc3c690fb1831345e94e90af182d336666c84a1213e496c3c68d172581336694e8cd8a6bf17a46ba5359a692429c29c4d7f8c1e049c48d89690586300c6038c0114c22fbc1d185a70b3d30962928d7e808309b4093935904f60b0c9af8a7b184a4d842bc85370a4a1f5c02089d0a6c34d7c161827b14f63094250860f24b54d7e16190bb0fae27444e980418082272a13dc2ff05f21f4c9268a5f14c60e8c13d52c1a5824d762d285a714e5371e20b8dc6a53b4a742d285a714e94a7662a85ad1545498e2bf89f2984b183c9318c2517ea4a7460b53038a52149c9814041874601029adc34f18994d6648d87eca6af4d2429b853906aa42a4981535586aa14f29a9d1f715da0bec51c5351894e4cca91cd2390b46169c544534f93120af44c6407f89d201fc1ae83e0a69b127c5cb4cb98c1e32f454f8cb905fe36a2642cc8519154cf615c84a126794d2e15c89aca0db0a6483653498c0a14a48e953478956300a9a2ccb3082e320a9a1c43519054d0699f8b29093e2c2a99fc4ab094a2c0a99ec4a516e14cee99b9339936a0ad44ed533785860ae44d153358586204a999c8af093e224a868c4c519064344646532d882a35d2995d32d093e12ac99553318b02208a997d2fb05d1487e996849f0956224c90f8c70a65b4cbc252932ca65f31a424c8c82a65b123464f532b892631c2994c11905514c9e27380e5264b130422685f91e354c8e2788b1ca64328a417d8adca63b28bc17d8ae289b7140c94a84da908712b42498842a6330e8c963531789e613c45865315946a0bec57453138746167a988c98d05f625ba987c58113394c262d68af8a60b4bec1755303a5f6009c0ae91d2a5fb12bc24c88968e471c8c65952fb84e609d401352f98a52071a97bc813056e268a81fc401207d0f861f083dea5eb185c30c8b7c8fa70be43e952f3970e2d8c3cd90c720a14b9e2d9861f25cd4bc62d991a2a52f0ae494b51138c8e09cc29486088e47183c6658c59154e0e8c17f83fd0e46444a974c3a321213186260864494f731842d285a70b4629ea973c7250cb94b862568d849b43147c2db8d771b414b7e96f8cbb0b4e2a7296fc5a30b562a6a940d2810b4e168c55952dda5ba16942d38a7ca5bb2ac42d68c62a5b71614843513383ee44ca96cc5850c854b5e2d385a314914b4e27984950e4a468a963c3fb201d4b0e2da90b6a5832a6c2d68c4ca57f29a42d68bf8981b13cc60652bd856e065c44f52b9856a2e1a957c3fd0b9d416e18a8dde8bcf16cc1d1905b0bce16640fb83050bda0bb40a59050a5572fd44a08b629beb14dc6fa853ea53b0e8c92b86890f3607dc358904d05d20c142f3529b883e12cc225457b8b6a15ec2e55137a09a3fc25a9c7eb05720b0c5a9507383d641262b983f30add33ae278909114f64124555459f8f36431c34486b109e233ac839814b0bda17a42cf91ad03ee44da94cd09303bd4a5e162885a8bcb10742f2529386b24b1a2f3c5b30b32179c32f52918956160492d528f983634d496052838492173a451cc9321ce228a940ccd30b562ac2642cc7724de321293cd0a70a79318693c8c610b5a2aba93dc33b076135ae3cd861b0b6a13cc6b552798b5216ac53c526f89e24b8a934c45f0dde1d12930c14b12752ad655a8c1aa4bb0bfc92d4fed9fda3ff41bc8e6aa49f13c48d6524d85f20bfc5344835858a20d2455cb93056e22aa921c2ff11cd450e3239142a18b0bfc53347d385fe299201ec03d0fa6246e2738cf48fa743141f783e30fa6246a918c2ff11d548962788ff0a4272e3c1858c1ea42313c46b051f785f20bfc53651f58c5e14b430447eb8fd6309a8f1c4f509e2327a33bc677183d246e862891b07612b9e42482c715cd477657382fb14652b9651882fb15c9474e10482eea37b0fec281514384da441a5a2c60b168944de18282eca18b1bec01e50bb8a4a160c29b50b18c5a18227cfcad1198934ae1f183ef0bbd05b63179224807b00f40b689f497474bcc87b4b31861636a201ecd2b00790f2e323826d0c56182201ec16d073e00f467a90cb25220f2c27090b11d3e2f7c6b78ba318f62a2c6418b3119112e8e4bc85a71745) (q (ReplayFast.packedGroup 6 0x1eb42cc8867056a306a433c4f110cd1d0648d865502962b4491c92df09e2371c3a088669733290448d860f173229ec5fa814b15a12e661369359029601fc315891b15a248e496f8dc70e8a4c0c39885370696497c90a4ad18d161a3c3bb87ad0d9232146e38cbb196a306c54d8ab58afa40fa520c91b0c8e194c274815f14824afc15a80c894832ac40a5860f0d1e1b2434587ad1482371c55a4a4198ee301c9088b748b0f0f1c00c85790b1216142c3864d05fe0be49268a6b14ce16cc200861b216e13c453145878032162409385870af20f1c520860f14f61a2c3bb85c7154316cc9754a419236049c2c380190b0a16242bc83c70c1e09b4550814b14812a8653d868f0d922a845688b1295432a845e28a6f07462a025c5c31d05d52aae91c92df0b46169c6e384f115562cae3648d209627371c4be4ad18f361a6c34786c904fa371c5044aa18f361a6c345877704fa4b2c6438c050bdb09242e6458780321624093841114f616142bc83c70c1e246c34587ad190a161c0a58a410f5a17b42de88670b3213b4278830b251e32ea520c91b04da1fc2433c8670c3e358469a865c90cf2e749718b988bdb1eb42f68a9b14d2484452345ed8f5a1ddc2cc861f21ca197c2788d35207e32ea2cccb8b173a49bc5cc45878d1e1b246e38a0a878f00642c385ed1562049c94e8efb12362b44589859905fe29d45418a4504be2a5c30783a3078e433455045998032161c2f6812715622b44589929d1df6183c345868f0f361eb4364869b10ce16cc2cc85e70c1e1a2c3d68b870c3e197c31f8305253d166648d80190b0e17b40938ab115a22c4c43385b30c1e4a7434587ad1df630d45b1861f1482197c18282ed189207dc2cc84d324ad219e3078019024e4a743cd869b0b0e2ac45688b13219a219a589d29d0c1e2a8c66382ff0d161eb431f85fb0c4e0bac660830524c92b4656882ff12fd1a5e34b877495a300642c285790b0e2ac4093929d0c1e1a2c3cd87770d36284c96688670b962b161fe89e290cf4a7456845ed824e4a743e985870c1e00644338ab10bda1a2c3d0868f0f361eb439886c90d364a74558891b16562c4c2d98bf52556179c5624bf5a69209b45e1d0a723a6345c29d4b13a53a2ac46588c5715a2189c5894b2b986a32042f38c728bdb4a7400c85790b0a1a2c347879b0eee1eb4364869b259a2b442e685ed14ea179c54b4ad19962315c66183a315a12ac62c48baf26b1219e093929d0fa6161c3078aa318aa308c3d0873110ce331c1248ab11546308c663824918aa1f4c9a4860f165607dc82c81c90a712cae61182ef04da49d2558c57911570ff46984867923631fc62a80190b1232bc6fa8b2b069642b464d46559bea0d749ab45ed8492274a2c3c60f0032246c0a585ed1df6049c94e86550b0e219c17f8a75152e29141d1825f078e4b9455048678296166495e8b868b33183c34786c90f421cc420b905125e6136412f84f50c463104629862921ce161492f85988b0f183c54182ff0d161a3c3cd87ad0d921a6c2c346558c1e31fc6578aa3082e0bfc34786c909b213d464d90e7115517b60a5860f0032246c3e98127253a1a2c347879b0eee1eb4364869b1786161c2f6815f0caa2a5c60b8cb1189209242d992ae8cab18ac136860f082e414453a827d23e6314a2f6c7d30bda4ae460b45ed8c1e1a3c364868b0f5a105c433905109b24bcc5fa92ab0caa2ac22ccc41720a210c4067887c8b0f31cc61a90510746179c2f6841d15a232042cc8c6918fa16bc292858721761f241b6876e97871f4c307929d0d1e1b2463f8caf1846105c26c927518462a8c30787d3253a1e843988caf18aa13d464d8b2b198e092434587770c8e09b49578cc7195e13d464d85af0b6a33042c28c2525da119c8434b2b8c521624589c64309121c72562cc1712822e1a558c593243529062d9861f0cb9198e34587ad0cc51fc697082ee8fdf0d3c856457b8af6364488c477f94c609f460c46c194e609f462546a38a4a14ea1e3c417078e07dc378427d9b5216dc28f8d7680330064093891b132e4d0413e8995146a263c26dc417069e0fec019921507461cbc9918cee84fb0064093891b2682246c5808aef160e0e8c3e784db1d3e1f2413990bb008301440ef40198082049c00c427b882e0e8c24f8033869e0fec21783bf0d461cca00cc91b04f6006401982ff04fa2a7c5588a7d075b105c1d1849f069e4ab213ec2ff16560eb420b84a109e209f43aa91bc875b0bfc58940338c1e00cc96e83ad18a2148e24f8782875b183c3cd904d0d1e1b246e383ad093e14861a790ae875b183c6318b6b0b3e187c278825f075a054e2c9865c806700cc15c80c9819216b42d28a4681932d9c2d38a3e80670ae44d5860f0d1e1b3425090af24b613c498f4019923609ec0b4929d00320bfc82f8aa68033183c166868f0d821b0c3648a41172e31643f887ef268a32cc6648cb904be0d3c30f90630efe0e8c1e09343031e148c29080330192054c8bc801894834cf4307868f0d860ae45b1871d170d09ee13d8a4116de0ae463d4a418e462b1417f8a4115152b163078ac5191a4c4c61e4ac58c1e2f0c15c931316e91c8e39185ad0b4a2a1a391cc390b4e29ba13dcea11905010648d8041268209b409384db0e46499c13d8ac526c24c72562d26704f62b143a28dc70296) (ReplayFast.packedGroup 6 0x3d5c7b585951ee1301619c837098030e8c6234abf8c261e343d68abf0c752fd6317856e97d316cc6c9909e978b16c494346558caa1e6a5e1c61d0be219725d7c61d0c3e2e125d1c4c30c812e6620b841d18e12d76273844c8d6702ac3594b518c5a182459fc52b24452cae8fa8026964f207415f89ac964b12645874b2386a611422f8d1ed08c113662f884d8963b105c3c6878b025641345d184d8962704041544b07846e449a57cc9d1057a26aa57ac9cd057a269a577c63121f92b96212852b21611fae3f58b288fcf2b9416187e695cb2d445714ad1814a171411c91b0956b1ce43c54ab186c615b21dfcb3f077d2abe25986429557187420e84f51b1a19822f2c3a30bc91f4e3e98ae495532dec15b88949543351c330415182a20bfc98b4a9d9ae2166a546c5e909b12a16273929a94f30d2c1ef4a77860a44ca523d18b0a09290e27884f319290546278815094830394260844c92d313c42798894927b13c460648a3a5ee0b0415a880e90cf009421447f187460efa3f2c2b513a5010602085368f9f1894230477f8532120a3bac42520d11d1605f811a8e83166428146c9a17a140a1e5d16d0a0905f63a987ad079500ce21286088033049c019801904ce246c32386530fe205f414341c58a06100463240338066246c0e285790b0a16240938a7b0d821bf43648af5164a2c6459383a317d20ff459187750b951bf65778b01160e0e8c3e746c98d924c8c57c815316391b2653d8995258a13c426d8af715f6186c6b146c18c8e099c1428287214e05f43294655a18e13622f3c48d094e225a2c3c493095a221a291c0ed03ba0a221e3c49f19e242b20e2c0331236049c0e28a35078e2bd45818b19069e148c2448db9256d148e59283a3242a4acc399872d02961ac482690c71562179c59343c7a2fe0f1c55c8af315de2be4278849f0a462bec20092e68a4713c457c8aef156243340a58af71656371a1e3ca35078e136c58383a3219a3a7a26dc49f09b50f1e580834f07f6127c8c88b0d262e437c85641c5a1c6032631f86450c52131a019c0c9123609e41e381c505fe00cc54d8a8704f713c40a9c34f07f6127c03fd0df242900ce0e280c9123609e400c807f078e0bfc3268033150213c41d18cd5219a2a12019c64d04f60bfc326917f0c1e290c30f825f006646445464033893e0d3c20a8dff09e6380401987b302a50716064891b04f2006403f83c7038a049c2c3860f0a461c8c63b879b0d1613c41fd90c70ea648042818c6d091236e2291c5231b8e0d3c24f87450e624852291c60f25824d6c24f87a10d1e24f46ff80cf11450f2e30e84f30fc9071648d82790032049c03f83cb0c1e246c13c8019024e03242d2879b218e413403f83c70296433429181c513dd148e30785a50d161d4c3cd90c721923e7c30785a50f361a6c82684f30c7e17ec3148da11921032648d8279003201fc1e3812722fe032461c8b67189a29e430f82ff0caa29ec558814b0a451956278860f235a1e6c18290c71b8e052c94f88668b3f13cc97140c9a19a049c064858782960f2e5d7859e819345fc30780c907960bfc5378a3f0b0e29ca064c60f25821c8c06485a70b0f371c20b861f04be430c53b43cb8c1e1e6c34d83cb175e1b021e5c60f0795148e3078c4d18722d9c6e38417093e097c30f87450dfa1cc428e8d3880ff006403f83c70b12049c2c28efb1236148c17f858712ed1666366877c8b0f29ec2bc85870b3209ec4be459995020e8c675458787f62a6c5578a47155213c430f92c28a47246c09385890b0a15e453d860f0d161ddc3d685870a4616641ff8d7e8b33183c32a849f0b3119569898c788b330fec307868b0ea6140c2cc834f215e28322ccc4f118f1148e307868b0f5a148c642458793ce2a84627922518b909f6903804b031101fe1e38019123601fc32682ff05f225a49268a6309e2049c52f83a32576424466a874514d6299c398863d217612241a5921480ff161c3a08a410b32161c1e3807f04f9167e9a48bc284fb183c13e8a7b0d161eb43bb859f0d92104432a46c9996e2e2460c85b3128119562de85b70caa30745f983ff0afa408a32ac94114862ad45c6459f8b3e13c41d18ff117ee35845b2427d923609b45fa814b14f61e6c34d868b0eee16f420886550d821dfc1fd827d196e2a642d9928284fb16dc13e90230afa2a7232aca7b07971a3c364868b0f5a07162cf84f11b8e0e8c7f88c3680ff29042cc8587078e0f2c48d807f0caa052c5558ad116ba0d5430781c525f6183c3cd869b0d1e1b243bf8b13056a09f45c44b5d8c1e1a2c34787ad0d9213c46e38ff125962dcc4a08c04879729042cc8587078e006448d826d26b2052c55583ca95a301fc9818536879709b49ac814b00fe183c48d8ad10f361a6c5ae93030c5614dc1e5834b0826497c6ba4b5d950209f463a4ad189e21a3c364930309b2104c1e54a418b0e006486686470032194c27485990b0e0f1c48d815f1482183c9608723019216942d384f1082e097c30f8a5f14ee35b46b04a418c1e1a2c347879b15621eb4364869b0296183c520860f15a20ad45d7877e95a3290c5c48baf04f907165408c75180207146d44a418b3e371c27883a317de35845ae45998b0e0f1c00c87410b31219e30784f10c8612247804741a19a00622ccca410c1e2e643a08a7b0d16)))) (q (q (ReplayFast.packedGroup 6 0x2bbc3048be7899e195a478c7e9098a13fc478893d0fc63e9c53692df0e8d23c643a87e9254a27e447892e7060a0c24154929f179e2f9c0808bc2a1fb21d42fc842921fa0aac6bc8305254a32e43f18d2d22294b9e95289f90e8e18346a48bcf152a4a0c58b46b385b21aca96fc1f91761493630582bd12e226844d789b122030bec9264fb384ca4402574c0252592007c0bb85270a7a077c29b90bb229e0834574932b198210940448fb3063243d413286310fbe44644478609058e13440fc88109f6733047d9928725c236e2943c2bd240f12944d34fb3a656453c87a826521e218c488c817b0c120b1c2688311066a0b644084ae9804a007c0ef914f01122ba47d983189aef0b1c88a881f0b6e2082574c025003e15e404481df1aee4b7c4b4928714d925a684f878b209a25a482790f7240e2ba2970d1eb0c0241926bbc579229e4b7c89b8d770622419289bd09f057a1e2c4d7905f226e26c296fd14f1f6743d42678faf8cae4192158c2b1055138f671e8faf06f23eca0fec0ab03f94b2604192c925be138c1d890eea5bf05dc8bd808302ee42ec3f490df257e0b0c9a092a497330ddc72e48f1973223c2966cb9911e231ea964c1770a4e14f411492c909c61efc87752c98a4e05dc29e81d90a6e42ec7cf857901061ea23f1d09f209e1e2c3f1904d0fae3fc44ea52a585864a94961c99b0b6e26623d4c7e90f52437e3f48c1f0fda27444e5896902a51ea695f92a5213e0b0c86f878b1a5a0c243d452bf93f21d1c95eca0f075a27aa696d32309e216dc58d417782ee191c3d58d2ca577009c82c80df02ba452406252b98bc20fa42ed4d2d9a5a061487752b793f2127c50b52b3942e0fec4f5496992d2274a955c0dd20d148b62fd82652422451419c85728e8741a4908922c82ef4aac3a181770b0609542dd85dea55705dc3e481d3045216ec95552af8c5e4ab69008608a557160c2ef83e50ae248ac0f6518b9aee462a943d28718154a9681190df0612445294fcbe109e62f3a94dc339004d4a3e19c9210a467481c91989a2a50f2d6c5d88f1318614a0e1308dcaa4f312ac97e5275a13e1e3439787ed24df10bc20a91f5a3ea273a3f6c7ed13212f1e6058309178d498631d878b209a478433091f51279497e1579257817e1822926c3091b5148b606e8286a1a343444c35009a01239dc80f52258c621c3290dc96f058625d2868c57f130137ce6f985389b6714e430285270a520a2406e802682ef05dc86883cd1b654846134826b004d47b61ab91eca1a3434427490eea40309bc90d50efa3ee194a868c1771b6534ae95290ef220d1d0e0258742994b2a9c24f8a8a95cf11a430441cf805e073a3efcca5223112a655384f1153d05de2548535045234ac2548533045214d40e981d90106012c8a7920110ea1f7c573835721a203940138177021e09c482380c4a1a3133482c4ae78fd20d2c1b084c526560ce427f8ae70bbe0fe418d922324220f1c93190d0a447409c7ed865b20492b9e1f487008fbf1f7c20f8cfc8fbf21d4318804b229e488c3ef8357212a35e465c802715ce09c42bf82d30c111f7e318836106721f7a911c3e70bc1486e1388026a42328142bf89fea40f0c2c18689b6a4031e448fbd105005112a6041927b095147d61618992a3db03c45ab51b18cae194a8c5cbb1061a2d6a8b6c3fb0a1144ce7328652a24f13cc64b489fa592227a88cd351266612b464150fb841e08aa254c4a90456453c732821c8953012c04184a9041d437e161898a96af41fc1448269004d2ba65ab85b716a91f8e3f18ae897b72f6c5ee4be797d616dc5f347e98fd2265a254c025063600a43d58360893b127425450c38c62109c1388608a17b107427a90f2a0bf26ac27889aca0b3139c823802701be1132613d3410586330260fcc1f184d41462bf89d4a0470b0c80bc57f13313e7e660934105864d044fc849f0fd13dc60418dfc9ed7044c1544f2181c60a2a78ed0850c623bee30382aa9d43133c68584c49d3f0c249164e1ba69a2de2660cc731816127c6134c73894a4d1a60fcc1f198125a627889d0913f31a427a8c72912f25a444f84f5112d161e24f85869c0313cc27889fa9beb013c1b080fb04ca0cfa6bcc9db1af220926ddcd79101936e64ed89b5057620926c9c2c71b1b0af44074d7786160c245a44d71978e2f645de815317c1307e60f84f1184d35b65c78b6b16f2054c5cb4d63914626244c682bb1019356e3158d5a816f02dc05c8608975f184c5d74d5b84e20aaa69cc271184a02fc69ac31b055933c60c48cf10d193486161858113b133c60a1818899df27e42468a0499d713a41ef4cc3a62e265a660cbfd183e054c6054cb9858a4cd23f4c7e913a532be1fe8cae98ab0fec62a4cb59b7634c2571cae309ea2b82657c5a91a6131de27a90b690eb21bc43a4c55869e127c7f54875a672267a437d337269d21b62d48d5a895321d4605449d893a123c24e84a910dd12765ff849d10d9226e44d8c7698a731542538c5290eb30542488874994b1294257882c911f1294257888e910f12942578886990b1264257882e98fb12645ff489b894e123444d4c7798da126c4474c5598e2126c4494c53891a227261ccf211c360dfc78e4c35856e2092611c1170905306e1d190169833493498a4b338c3632923a3c747166530362fd8640980f) (q (ReplayFast.packedGroup 6 0x456c0148311073e0fbc1f192210cda0fb42cb85d900b6053404f8535241613ec8d9803700f105c62fe840319f205dc014832b238a13520a9c13103fa054c67a865302e20764129822d0cea065c8dd4171832e133c0b891d90cae13541d287df042e367426841718bea17fc6df915b0052195c1f5932b07da11f20a9c1fd026205c40a9825305a3074c0acc20f0459054e0b8818309d2056495c85790b06054c1968179a1e20c7a0acc171032e133c0fe91d902f2060c274865102d2367c19586f105a2077414390f11b6a181c2fd826b022e12a46d584ff112e3f647988f911e9e05647d342d18de2432c16846f18fbe4464252888f14e90b4659984cf05a23cdc50b44a9822e2a02168c6f110760b44254483b90a233f426d82b1184a445a26dc60503720102168c5790b0617542eb82d109b51bc6428811724aa2a04420883b1096209c789883c82e3065c0bc818309d204c449d90e10032094c11692b9065a07dc2bc8583060a05c49a09255223105c60b88f370de12a06768812f024a3882447c2f50c160724123888f0e4607e482b4a7589562efa254c5790b0614d42ea85d7213e44543c5904d21ee12a494e8a7517b512a630584f1258212a454082f524b5214601088508de32ccc5948cc9172e097c3784a99992e30046544a819502315453941fd82621d6c0fe8cf50ca6065c26780690cae0e9420187df0432082c26841fd83060a2c0fe44dba53a29d426d41fd82f2060c0cb84e9026205a459081fd08ff4464255847e83fb1d6c03484cf0f9207f454c83e9164f0fcc3804a998af217540a9c7b902a507f686584cf0f922c9c29c853f19fa176c2ec86050bee14a41a590ab06560fe41f383e508fa081c0f782b1244607f454c8d0f0a12498c3a9872f251a10bc90a827f082a2c32593cb330af2054c182832d0bae2c9c79b82d1a13e1e54366850509e2196c96084a91ea20b4492d4b27a53a136c53a8a16964304c43ad801895332c9c50b4a97895612945df4a758c16427c92d878d0e5e0bd45418a750e3a2a5a26dcbb717a22f6c60d8bdc89532ed45ea8bd307f616dc80e41778762149c19d853c82a72ccc0a9934102ee2c8423fc4a513e105de255847f093e31ea0a9cb3302a64a742548cc917c22a9c0bb8b288953445492d8bdb14aa12a20a9cb3315324b740a9847f1ada136a54cd09f222a1e2c82690f709e234b4960925d15312c866528cc917c205de9a28c59198a32cc0fc826102ed295617f82f314a9136e5858afd09b62c82438c01d004a21c2687cb3302a6343c23f8b211adb2f649418cbc9a1f343c2788d71061a35b2687cbd9061a2e3a3adc253046104c60988181030a435432946f1a68a31646628cb302ef0e8c378413182ee04c427386530bfa1d6c67c90cb00520c1429c8579229e100c3e485ff032e06041d5844d04fe12240b8899e8eb705dc09884e70ca617fc3ad832b0302114429a92b88eb7139c32985ff0052060468790ca82630614098447fa5ba054c2788d7105ea46b42f5861b0eb6333a0b8d115213e1e2c826817125120b142db881e826304c40bb914f0ca6100c0cd914f1ec6195c9a0827f03020eaa098c18502ee066c0bb86530092453c23f808904a64ae40cb81810a6a133c1d584fb0cae04c4216881688ff05dc3298049229e020c0ef8021036a3d8c32b932b08fe0cac2fa85ff1ea6483e20585dc88ff18042fa85ff055600a40cb811707da11fa7b1c197099d3d4e1fa83f308f912a617a8a3082a729f454f8a8b0952054a79bc9f9257a2882603c613168907f67ab8f53180e3b4c79b81fd1ec5471610591c482ff16540ff417b8042059a0bbc17702fe139c0bd80f115d311443bac607050d05ee0bf81770eea191c574879100fa21d4136817b0a7a180c2938529257505ee136807d09ce483c0e982ef02f63ece82384508eeb05fc273817721761dd443a926108a2180c29e80491f65498627380e50f2217fc225848925bd3ece22886bf08a617e43038423208e12fc0da88f182320aba3bac17f09ce05dc85d87e90eea14f4301845101ca23c23bac7e902fe139c0bb90bb11e2039422886070ee923c66bc84ab25bd1dd6024887502fe139c0bb845108a617e420f9047099a06d40c3c13d055d05fe478864702fe099c0c382868a432a9c17d8520844f089c7d9452198b2320c65985ad0a41089e912877482ff23c4323879102ee42ec574808300fa4aac2bc88751f3e09b4113853d02fe17dc29385291b6e377c1578305004e043c86f8d771af1089e43a826d1f3e1fa42bc8083044e0ba418290df222e4afc6bb861315de4982955c07d0a6e14fc30285270a52089c177815d004d05fe177817f19e92ba63238791003123c60bb914f259223c495587910c02148c574859709f6138c04483d9073e4bb61b9866ca55723c495592eb833235e425287eca55705dc85d88f124cf066496f4cd5930e169c66a8a1c8fc74a943f14a99953616dc54c4b338c1e499a359c61d166508f611e86b295d3103c04448f182ee2ba447892ab1f3d23c6574817711e24aae8ba80490e8543f695590f091e321d49648177217643f429e853f0c0a14a42bc820d25be4b9c0f788f0a5cf07bc57752df9af24a9494fccb9131943f643a87e915d24b240bb90bb229e01240ef920f2402008429481b50a6e15e487e88f10c62) (ReplayFast.packedGroup 6 0xcb26bbd1ef0a7935c697f92ce99d708e46be41cb852e072a66fc62919bd29060418cea8edb139c52045a18b421db26b6c0b3225905ee323817a9a7318ac5d14d359bca002c1f580288e3f00946cd41fb80ae1c7a01fc1fb007d34b62a68da32326079a687c04f215603da66fc4b70c8533560ec8230998b16a43454cb9809e0d82659c26b050d31f625f92348d77105c06684310d7643e2618c4a5095631fa616cc2d19a616a46314c2d8b4616946324c1f9b2e427a60ac817058a2642605c4f121c92e668028e53173239ca5f0c3eb07ca0f625eec1151b552f6e08a82ae976f409480183851ce12ed6900922496a7043c157477186de1dc2594c5f90bf6031248cc52706ae14da438cb5312311c1e29f85390a4e0d82359c6130d65159e2b3860882a7105c21a4131a5f621c2035d2071c3500de098806b006e076484b828504d247e201bc03702a6139c59483590f5617fc3834b2982a6139c035803702622ed485d87c906ae0d7c0e9887502da18bc5949059240204f469a4bb582a6139c01b8131176a21d40b680e5176e0624228842302cd2ede01b806b02a604c42738357176e1b941af8bb5004e037c0c480bb17ab0c6c5e9c1ef05512ede29a82310ca629fc1d88e64976b246c0a94871a08e4aea372c52903a614e20a9c06b006e04c443a81530dca1f240ed81d30b0618bc85d835509d22ca443887d123fe34e2594c64704da309401380c301720622372c1530b0600dc43a806b0f92076c85d836102b30ce42dd922a82a700dc0b68199006e21d40a981591f3e2ca4098806b09d223f411781d31b7e1b944384b29826201ac8a884e90bae194c8338f711ace0fac1f68a7f1d42195a0acc12702a701ac0988153045a08c40db8bb502b1054e01b816d00d604c45da8b2902a606640e98dbf22661b967cf816d10ea0fac1f686e5098a46c2594c03709c62ca25dac03710762ca63f490df176e0b0c3f6899513360eb44c7487189d2194c3c1d15f005103ee02780fa8dcb1f8430392e68867478c8938cb282a708bc0a984330dca47e2219c52f10e210ca3a1c52910e10866212834882a708bc04fc53d0a52083a019c631006501ae01b806b013e42ec3e485830a4a0d5c1af874317a5027e035878300d6027c098821902a51c1e22880e502db05b46bc421986b20f820a9c03700d6054c6bc8199006e01ac0a98d79212a4d4c3f48219130e27ac2d68019133e272430783090f364ac45024219a6a62bb45368bfd182a1c1c30785ad07f607f6279872682a7054c3f4819902db4a7c65c8dba82a705b494f909502a505b6255860b1769054e25590511396427c1fd87950d9a24f4281406b813e00dc098815321762f7403581fd02da0d545f08bd51b7105b63e490bb00a214942c190ab19fa2f6c14391eb04321a846dc91190cae05b20fec03702a62f7485d809f03fa2ca41aa8be117aa364a594c1fd058e04c401b815317ba01ac3e490bb00a214942c18cfd00322f6c14391eb018e204440e881716520c246a1881897b7180491641fd826200dc0a98bdd00d642ec5ed835500322f840fe4bdb806e04c40a98bdd00d633043e490bb00a2160c8558cfd17b643d4132816d099e3006033865697bb1f2485d80510a4a160c5e9c87503be1f8e317907282a7027c01b81310fc601ac5ee8bd302a62f542678db9180243c20a9c15321ea44625e9cbdd006e04c43f1806b181629b4306801918622ec42d38bd305ea337a60dc1dd0e852f7609880370fc601ac5ee8c1b19812f765ee8c1b858e182c01b81310fc601ac00c924d21ea207c410880b220220425eec131006e1f8c5ee806b8f22180429191eb00ce0e940358ad700512f763f1809f17ba43d487884cf18031a848d84be1a1fa1e625eec03717b700640fec1fd12e92f568f58a798c02194a3f1c0370fc64bac7cf47e38fc620ec01b92668fc700dc04f81310fd21f8c5ea8a0f0e8e27e49a984f1130e33542d3839f14f242ba5eac0370fc62eda5e9cc2d14da2ec42db851f1bd12ede95f87e88fc700dc59987ed176e4a944e892a50fd2184c20b84f10fc643444c689b705ea1f5c13089d50b4e3c8a5e8c1df177f06d45774bb7813e33d25dad02305864c444b7898f0b5a496a594c7c921760144292858306c20db43b8c5bb0ee12c861328d8080d7095403584d4843f07e410f4aad85e2289253ac4a518f925a62558996911f01340ef484b89aa01ac1d2483b8c8e1e423efc991069e263a3d4c34f15b91e0e04f80f115d21c341af874323d91c361ab842108a11bc62d685a717f115a6316870c8a4316b43c144a99bd63e5c756821b1ea908668f584ce8427084c7cc8eb704323d6a109c4a90426086c75944a99d52085c7ab42d186120b7a0fec9d7139a26dc78989a28307135401491c5080505c62939176813f00dc27384e30306027c6608f9f21e2054e94392b6813f00dc27184e909ce05c40c184e909c6139c01b82d10032027c87881fd09c64ae42bc815312d10b4601b825483fb160c95c409f83fa42ec04f87c883fb4ae42bc87a882e3307c79b852082a70b1c89b90f51aee0c24408414d80a214da04fc051155a0d8201bc19b0262054c2738cf5006e094c168875a80f3074c107403789ce194c67a8169032e01a41d28171006e135403587bf005101ae89f8569042e134201bc06b1b3e))) (q (ReplayFast.packedGroup 6 0x182031c0bb1cf601b404980951cfe01641d09179014e006c0108e8b041e0b347d08e9107e20f9c7448e8d06fe380c031810f00c1005e05d8e7b017a029c0108305002e0c3c8bc83f507de3a447458fa105b206aa23bc3ef1d150c3e00b82a7017639ec0c680951cfe0164036809307410a9e98e83e91d19005e74a8017263a073674683e719b506ae0e68e80802f3a5405d8e7b031a025473f805900da024c1538d57079244e48cc81ab08aa11dc744854d06ce005c18741ab812a39fc01181ab0a9a0dc474442a78a8206ae05d8e7b060a025473f80bd012600840e68e81052606aa0e6c2eb041d06ae0c6805900da44d48924095817639ec03680bf017a024c6868245051a043c1518e85031a0a9c744805b047e025474a81ab22e63a0416c85631aae073418983210f2d158e8b98e81263a3a341f18e8b0b2a2712153c245017a02fc68682a70c1200842b181ee8acf158c2b58608848b00840f6423f804207ba049c093004207b404985671d2a08fc7409173048a3a141738e7b059a029c14682a31cf216e474483f107d63a447458fa10d5e463c97f86808b73008c00d80930ace3a5411f8e8122e64bec1228e85062a08e4741809b04460a242dc8e8b239a09622dcc0230036024c2b38e95047e3a048b992fb048a3a1417382a3018a109c01090471cf20a3473d80a7073e16e474884ff07ce422c746837321563a1a2dcc4d308ba1c4c2dc8c928acf0fa41f985619d1a0e9e3348e88835709c405d82a305d502562b08566812739fc11a8e8304823a148ac82431d2a0fbc74583f31d120ccc1fa8e9126663a3411d8e81046a3a0c1208e85012a024c053802300360b3497d82e71cf6134c7d086af0d6a02bc1d38e87239e39f40d5866b005e29fc701533384864b7e1f48e9483834ccc68681bf0382119c747801d072a4b7a999c02506e14c8e1ca8e8ea64304f48e0417f847e05fa98fc4711cf14c760519304a62b007c03053138386083a984c0a1260b003c70153038abe07ba97fc00f25fb04a470152f78cb63a52979c3e31d154b7e0328e0288530a84304833f017e411c214410d852a39e2007c00f021948b61f28e8c821b48b4744400f87ca3a3453f92de801b0034007810ca5d739e41518e84a4af02f492b52c188aa117496040ad851a0a8c0568e78a5bf35a474383871d1d4b3e1c58e86a5930e0c7474d83867e360a09fc13f1d1d4b0608f8e78a45b01a40a392c08cd30dfc1bd83731c063a3c3348e86a39b0fb401e4ef180de4732000c1e70dc6458c000922c8397072c73c40639de2047408b846d00363a3c1c180631c053bc67788e03027e4b06747837514fe3a1a778c37f07ce3a3223bc47719b7196c7484bfd99b6121a5a1cb431ca60dfc7f54b4386e60de47344acb850a43c402680f6907f20fc56582c505822ff2565cadd058e2bf2546c86b05ea0bec565446f951a0c2c1848b4288cf11bc2338608904f480468247f78fee209c46e80cf11a5209e06580cd14551fde41687f701a2209a435c2f905fe0bcc526483f910a20fc161886a9b2b365477343bba5823bc41dd8e8ca5830ef41da8e8aa57f013c07e52bd93aa0b0c4cc52bb9b6e445c11752b185fa3612955c803127e033c47d4ce7882e339c26b52a5861a461a94fc41d08bd4a66307909ca51b0dfc1b98e569ffb130c25d84fe9cd739ac1c28ffca50f107c858528387fe142293ec415091e10c2935c63502d91b6e17886da99e733cc87c526789be33d27f3c579070a3f9a8f7c4e506b247bc67c52618b4a1a2a92ec35f24d5496e043822ea4ab14a40e98cf8a49b0c0c3454d7b833a1312085c13d055902a6054810a8f8735ec82d87c2928b0c044a2522d8cfe017a912c3d324e5488e4a280cf120148861fa85d8a3db03444644ceb814a33aa8ddc577228a0a7430451b383da06fc1424f65855e497c8838118843f0bd410f4e299c520e0c7b24c2983b246d25e2c4e506b2112a5dacbb5004d2eae2be8bc494cf299c61481f91755464e1158182a2a3107c89fc6310226120a89bc4f1234517c630e85f10cc144b62718160a24f1afc26f84b12247013c225511983d2430620a90c09bcf10746f3510d82260522880c4e708a143f62da861b216d1e9620787a49df717e477d4a8d97560c345aa465d89e241348638a8d0cb9437e306868aa1ab12f432150d180864a62839c2170466092a833d14d0669415e05f811ea0470eac3294fb580a23e061ab802699d708e48918cea83cb08ec0f24f739ee616547c04f9f8a4a161429c41bd837a07b27ccc0bb02311c6e132804d050d004600880170e35199e363910c83cb199c0f24f978166046a5a5cf9716960b0c55c4f97857a0ae456e4f6381d60a2a7adc4ef0a093d5e7a8920115dd3d560f581de9ea7484401380d9050d3d46295836d0ae53cde20a848f24fa10c25dfc265177e4b9a791c0f121e137066e086609da3181c2fd84809d6f0c143bb8fb49d6735e469e466f8cde153a583c195160d3ab635687b09d532fa46bcc3051af13a864cc8e1b857226ba6f5c0510fa137a698280bb004d37966da8a1f1b7716a44f34db58b4616944f4474f83261d3a38cc72f0e311bfe2d486fe9b5715e42ce4da3882a117a6cfc3791fdd366e0688436963b13c458e4d978c0a17dc1574d7d882a19ee33d863a8bb7094c2ed4d79848e) (q (ReplayFast.packedGroup 6 0x3e6204ac5a507460efc6f34093883e2f12038c4b519f501b61ab835f08922d5a031c3030b5a24c2030c1f904c60c3417a82dc80af0bd4569405583ae03cc144402f8c0a17dc1554017950204b40998e0e802706548904011879a49ea007ca8f036a445c12b90bb00a243c40ef4007836a360a002c49509422ffa000c00f1c0600140008e89000e3a3400883f11d22064c73c801324924c8a009c011000e3a340008e89001e380c0098e7903260432009c0071d1a0004744800f1c0611c4991401180023a2400b802f1cfe08d40078e032612015400883c900e20fac7454011a3a2003c7018055002e4c240178e7f046a000474483eb1d1601c4905915710a61b740038e8d07e63a542e282510642004474080571d0a0c7418d828d059a0b9c0f18e7b0026018c0ad4057802e00bc73f82352612003c701805500023a241f58e8b10a61b740038e8d07e63a542e28df08023001c74680011d12005c0178e7f046a003c701930900aa01bc0d78da50dae0fac1f98e8b1d2a1654675820306420c243a68e84800f00041f28e888003003c701800507063a3c000828d00da000401781aa800300043348e8d002e00bc73f823507d23a5400380111a5a4bca008c121000a11540818056800f00bc73f86691d1a02540078e03002e08d40f391630cfe1b3c38b800126120e0c747800500be001c1b38455249239e40c98092800300bc73f86691d1a025400b8235001e380c984800500c2004422a811f02320a340908000812b153496f40118cd23a3400b802f1cfe08d4984801125bd018600b802f1cfe003c0304057823239e2017c02f1d1a0f8c745809500ae3a2204ac02f2459015e0178e8d00ae024e1f38e9080af00bc7468017001e380c002838307d23a3c74a8057014e064c036ce79027a045a02bc239066601c4984800f1c06015400283c9233201b46b983671cf2015c960406d84724c24038800f1c06015434c80af10a61b7433f8541222e39f49138121047214648e0832104a216fc2d8841107660ea2017c00f1c0602541d380172612003c7018055000a157c8b083f11cfa3a4401783f31d2a070411c81f5072a0a340538e8f07d63a2c038883702fe44a200bc00f1c063a0c0848e9300da04fc74680171cfe157c0494017802e39f409f8e8d02123a4c0078e030a6a4b3a00bc13f1d1a3a0c0368017015a19fc8b19169033d02b60078e03263a00149138395024204a40568e8e827f3a0c1f2806d9d120424749806d245e04fa036c32b1d0a01b474a8669039906f60de8a8f045d062e2c1911682ff0484056c0ad1cf1005e0c58e7f02123a4c00b81cb1d2a1534744922d02123a4c00b81cb1d2a062c73f854d1d120fac74580710486003c70180551a1a4c740bf825507e2088c7488e7d0ca600bc1ca8e8f03f644a4090879683f7064c73c8515229105fe98e81091d26005c0e58e95031639fc2a68e890a820fac74580710486003c7018e81035e0e2c743833906e20fc412a8e91042205fc1ca86d71d1e44c498f41cb8baa096200bc18b1cfe042474981cb0baa3a542a68e8907e2005a0e5c18b1cfe15040e58e890a9a16f474a41cb87e2005c0cfc3f31d29005e748832b002d062e2a081091d26445c6db818b1d1a175c1178256831715041d3800f1c06024c9164109801e380c1c28e8907ca0e5c74640ad88e20462053c193032a4baa049c093012b0e5c749409383824c0a030c1cb1c05015e15180178cb63a12006c32b04a900160308e89000a3a4400783e71c060dfc74640058042001473f84f7000a39fc00680171cf2064c0308e8908ba015c73d8093014e02548e3806f1d020b9c8b94095804202b2006c0051cfe00847428095001a02b6056854103dd003674280611d12029c00b8e79012a064c22e8093238e062c97b4005848a018474480051d2a153400b8e790326117404980a7015a00348e34005800a3a0c00b8e7903260184744845d00ae39ec04980a7054e062c08491c702420a3414d8e8506560c5c0ae819e831701c423b4005800a4c12008c54d0021001698480171cf2024c0c9800480231c54008836680af015c74a80611d1201b61f4813e80af018474480571cfe153400b8e7900da0a5c056406d802e39e402b8e7f052e018474480171cf2062c049806d00ae39fc2a686e2815b018474480171cf2029c98e8e8d07ce0f8c74887131d15015e11f802100ae3a0c0f6828d002e39e40c5806d012620dc9824057804207b403680171cf2062c04982d9061e015c0308e8907424264053828d015a07ec3a7845b02423a44747832b0a1e0692187c54100c23a2400b8e79014e008498e8e8d07ce0f8c0f68e911d160a3438942d9802e052c594802103da09c41564245802e0a5c73c406180c2005c73c81ab00c20a3412241ab852e39fa030c3f11d22005c73c819307ca3a3498e80a701260fac745807103f6048400d806125f90436748846b2645025600b810c80c70fc41f58e9109a63a2a00bc01700c63a0405d8e7b012a3a241f883eb07e63a4474591891d29025609f801700c63a0404a8e7f017639ec04983e507d20f9c7448e951d2215340c78ef0802f005c742931d1d1a0f94744800f1c060284741832b26424b22031c0bb1cf6018c0c78e9107e20f9c2b0413f8cd23a32031c01b00c60fac1f18e891d1a0dfc1bd8e03027e) (ReplayFast.packedGroup 6 0x183c179859a8bbf177c2778a048bbf4c645104593898212fc50b41c596fa0ae4587400f992e12fc25a84c119e604840e2800f0912177c12e8363083a185c30584f508be1cec362812b0f021ecc8d18593206d003e24485df06e20fcc1f283eb1532184c85c800f188232742c083fd1a592a6630983f106e20fcc1f283eb09e242cc98c800f217231122efc37107e60f941f585df1532326a2efc3eb06e20fcc1f283630c2e10742ef84f508be1b143ca931b001e331a2efc41d0c2e13bc2ef466b8dde1d547ad41c5891210ac1b181c50cd6332420e84ef0c3a177e22f86ef0eaa34720e2c3eb07e20f9424483630bbe0714219861d037a42e462c41c587d60f941f885df083a0dc41f9848906c613bc30e81bd08be1bbc3aa90b9001e07122efcc9f2172177a54cc61309e242cc0078ca68bbf2a646238433258d06f620e92691bcd025627783fb0129003e30285fb217242ec3e480370b060d7c043856f0bbe48040de800e992f12fc50384b507d60fc424484c107ca0fcc6798d571976325c30984891b56176206acee31e86035475f4c978c0e32f464b861d1ae634340f18c5107f6461c80785951f4a083c104826d167a484a686ccbd25f64804686820f17b22e3c1868fd50b2a3e6a6b9c60720420fec62881e325f648046868bd9171e0c347ef4cbb87e20fcc1f28cbb197a32fc20085b3204132ee1f583f107e60f9430990b90c0a0a9c8079021197616547d2820f0412497497d4cbba16632ea6abc4b5097e281c27989fa9a5b168c244931b0f2619e46bf4c4988020ff46244d0da5f6480418f4cf381b603a401345ed8b5617b22a8c61b0aa133ae2468dfe817709c405d4ce58c3a3bda66dc37d2519334604e9072843f169c10f4ccf8c8e464a656c4bb2219250e26f8942839718b40e54a8d84222a32591c4e51645212e8a9884a9927094c1154c53896a454261fc62d1ea130360c083a682eb05d41d44bff883e449a34ec5f50bfa16f41f985728bcf42ac6fa456784e2497a0c1c64703050b4617882d08773191c8e243778bce314a0aac2b91869030619c834108a1023e18884e509ce110c0478e3f018239041b983771c8a39242088cd1034503061f58e4307ca39141da80c0811f110c60684e509ce110c5ff842b0d3a324c22184e5011e0e2c1bf8eb91f8a0fac7e383b9018330fc2798c48811f10ac27284e7088610e46678155011e3f2479d8f5d082205840d1924710a1023e1bc8cad02c2008c0608cdb1e2a3f3c1b885410ace023c7bc4cdb87220de420883e503463f4c668d247243a0cb2667ceb91d7a0de41f28eba992713b4870828704d605940c88c9306f20e2c65680d51d760f9475e4cad9e7a0f9479f4c939e76035475c469d83920a2c34e4bff900a0a2c5ff869d181b3b741bc838b1dbe0f947704bff9eba0de41c58f5f07ca3d8234ec27f262e2c620aac18f01ab055434e80d497d342540b04be5809a43a25a1c5f9248102b60568b4307060dec1ba8e50815b02b45f2838f070e396a5f2cfe1072a3932056c0ad1fc52f4626f84bd0a350e862fb86050bfa0e825a7c0eb00e11f2e3e5909e96574d7c11f4b2989e6461a557c629155d2c860a78dc695cf13c48c34a9f8b6a42d211cc5a904712a0629283f50ad9071e0f581c6948f18346724943897a1132498c4df097a43b448ad0570ee6113232ac14f0ca923662928cf88ef30c943bc41958c1a065245ac4f50cb11c76252871c9117129c7744887a17e118a438c4b90909214e31a803690930d6485d4837869642ea056c0ad1ff51fae2c2917e8faf168c5f447478e8e1f5c4cd47b58f6a33442db8cd28f6b16cc2da8cce8e9f18b424146d99ea6039c87845518a3e16dc2a84221860601d436c82208e9b02f413b471b8b5a49322f3c499110d161e2c385e71116126c634471590a248ea389d06d0a351bd629290b08de7120c0598c228dc7162429c46dd84c20bcc14040a78c8e09b418a80a712751b3e34882ae83cb06bc0f246c7981a0a1235ac4bd0c89089e13282268d5f0c541368cf68d330c3452e404382264444021920117a119fe5df87988cd722d465484b5191919a60fc928a8b73105430b867a8b37124c27787268aa718846d7855289b343dc16fc7ad0dea04ac26c82de8ad715ac46c82f111ad15ae17d82f51229158e18182fd14c9158618182f714b9155630687b48a5739441dc8e4e89ef3a5c78f44d7803a008407b4495a556125406680d11091125644680cb160911de05c8be485bb166c6e982dc88d709945908b2a88bb1f040ec853c87930bdc67943bf83b22d5a1d4c0b502c10e9e023808687430d0c1b8438583b201b60368d2505110d1e74f8b4e862f21c43f5430f89e2291a173cc510b5a2a7a16cc505252a135a153c40107f6313a122c307207a1bcc194423f89422d1211cc3ff0b95080e1a383b081770c5449d80bb055907ee12985e083cf484414441e386b648620ebc71b0f310736212836d0905072e295836d0ad9010e0268043029107063058dce835716a4851419f87fa375a0cac0cd19c9064e011801f01e905fe0bf80cd019e23fa0bfc94301962c220adc0cd019e23da09fc13f1d9e04bc70f413f824a04a4709410d992213cc6564109948632c2081c5f90c0e0ab2057c3650aa902b65a1838b1cb9029e315917f21da3b2c15686c715ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fd634e8bf49dd309b418a930d127508862d682209dc703840134195882a06522f8c4f5083a0aac1578305020217c25a9c27116a53b8608780269dbf159c4784edd89e62a8248ec41501a224742184edb884a2d4205ac0b501ed302e2d9823885bf0bdc1868c0b09e2053c16f4713883e137c3894c978962325a389c6bf09621c4a26cc2f709b13b5e0a7879b238634ba767c1c304190ace98582b29c13107c5a84e0781d643c2295c305005d0ef627b8129076b14ac70483b5077a381a75fce7302523cca75ec25904553aee07887749d7348441434eab89ae0a2274ecf9905593a661f683dc9d2f020c11748678042219a33dc0d10cf53a561a991028f2f0cac3cb403d810608bc274818908163dc41f68e9523f2344c01e4e95804208140b34bf583d62fd2749d31b0b0236447454e05a4ae0462295c52b1c093a3e28a86529bd70de47c24bab8a3e2eaa6cfc415148d336e0ec8df29247181c4914cbb8b1614da489c91305112e3e30f830d15412a6617b90de929313ac32949138c0e1142474c0f11d1d177e041823086c7169c31142d98616352a0dec0f10eea44020c8c4df0a3505e62d185b10b95035624781e8818323a41808a36811f0bd417b88ea801f435c13586071d2603ac145800f08a201443868026801f003c2ef90d70c0a110c29b408d99b639b46cf8ffe801f436407581790af239842ef84b5091203ac86b860718fa02342fd8f1b04d618148788e9305164364090832d03da36fc007839f07d637ac22891012432472c0b2813d0f1215dc5d7808f061a06f465d80c109e20b642ce841d170903065d78b8f16f613cc2ce408f89fe122406081bd1976023c27883631e85023e0c8842b011e03521b1c4f1029e307c48940c19d562a6404784f509e2053c4a4400f81d60a2c86b86070af209ac302800f0a6a0d24834400f8bbe12d424480eb21ae181c63e808d0bf63c6c13590f11d260a2c86c812106c6003c59180c1032e059427f81ed1b7e04f40de8157061a2a6475584d3011d2a6679c82971dfd06f65d78a9908662e145b58b8f037a2e7a54cd09f0f2a1b3474a8b7b15322e1a74ac7950d9a1e2c39c8d1d08be2df2730c0eb1a212f6630285fb0c02181c8a285728bbf03ac14590d70c0e113c0288e96811b067486b860701d63a6422784b5091248648808e9521b243c42fd8f1b04d61814749828b03ba45ec29b808d004e15e45ec89bf137a185c31d878d0256181430385df20720d8c1cf834897b32d245de8925179e2f6452e856107f613bc03a85ad1cc2348c2cd4e618822160c08f809107ce3a7266dd11d19b6398274cc0eb0516014486b8e9784d63a4c7c04e95a1b22702749c26921ad3a461ac84e523e139f61808e7c9d1f139c2294e8d828e29fc2294e8b8b523c22744c64722264ad2743c529036a14e24a8c95109ea252249ec43319860b0c49e4e8584fe330a32dc65b1fad3a0e66584a519013a0603a80009cff00240144e7d9b36034448e4e7b822610a273cc14f155539763188483235e17fc303803380662ed222cc45b08b23eda727c9a9139e0af45024e438c5e390a724ccf3089d390e13282ac9c270bf417b89b69c2322ec46882bd117d13de74b84f71d320ef47954e0f9446261c12489da9c0702cc08c4dff896e146a6fac441211937c691d92bf0a79379e3158f1a95bb0f5c93948f391e60be4180892691e72b7417e88f29bbb0bdc179890083ff06bc11d81fe824b04a40928e10825f3b340978e1899772e441b28b7c91af32ec844484d85e6235a403c17f100e03444264dd389c2103c1eec3dd22760f626e7c08307c1371e24690ad0e320e6a6d7c7510a0536ae5e2860319f13696138805c9ae716bc6724847908e12b42538b02908f211c24f88409ac312cc0494c4198821e326abc5a50aa934b620f8071096a314c67983390895136627884d89a1b168c2d28afa99cf16cc2d18dd68b87008c00f80fc8b83170c76b85c11db5031608a80c499770fc48d744d9829e1362567c0d119cd20f685592be8ff72b3c3fd883c959f032c0668ace992f107c5f14c418e5e37825e6cbcd244603340658b0a979b224c40480d1109d2f2686f875307f6127c2844bb38c1a183c56f4b818c1a183c4c84b1993b2208c160899c961f272c569c2c3131d245e20785e090cb351c6b047fb90ca245c06787fa90cb03440658864956b2da415a8afa924717ec24146dd886e377436e491d9bba0a02330c3eb0909164e2fd86010c0e4c4a139d25905e60c0449141c589562b0205ec0bd023d06fe48e88f9123a0bdc569400f8c0a17ec1b18489097e12d41b8800f04d206e40df826f04e641242bc85930cc24bd40e28b0f170e117c55a909e961f122425f84b5001e09a413782730c0a17ec1b881bf209215e42c981b90cc2071497a8363213e1e2c39c845f05722c6222fc41d09ea117a330c6050bf60dc4824857907d60fc41f2848906c642e43e48b0f0c2618ec3c5904d0cc22dec5c08b5f09e24c62330c661061a2f245e684f126322eca330c6611816197c08485b3066d2c3e30b85df0c760a9c3c58795209a1ce43668a9909e64784232829b1f1d2a665b084f323791e0618690e48bbf185c20e84ef0c762ad422f4593896a0fac1f8800f04e60dc40dc826907ca13042c990b90f92283c61685df188e319457e8bbd0802) (ReplayFast.packedGroup 6 0x3cf40b6452b812a15e421485d9001a11ac0ac9263206e1b940f78cfd0a7e14e4383834b07e6181402783f51a2a294c6e9852b157e1cbc9374a538bee18d448bca5302d910a6206809482b315e429284290af2056485d446b9942245c1f7825323ee414a006c579001a149c29b834b14c618d401b809508d641cc85885e0a0e715e40068025003e298c38381df012a18d401b802320e60952858c3f92113182c2bf8981119642744f25073833a03dc878400d8af24ae42bc8a630852025431a803708d614a40f7800d005d415e06888ca9ba715fc24c89fe94c7025431a80370af2374a235d0bb0f920144531802306aa0cf419d9111205611ac6df900f9e7600a2531c5250af210a42dd8ca0908321041638ade9257298c181892a9f6f04543674af195e216b45164f3d8af23f8c607c10f0f8100160028c0f091e300a73dc10f1b7e2f7632b876f816e052226cc63117b910a629b876f0a7106ee402822c812b18d404a8037034502562bc81bb1232025414ec79921e2038483440958c6a00dc14e80951fc210a40dd8e7b206e15e479e86050bee136279ec5370a720d7c26d885101ea0464318841f1e7939ee2bc8919207a005c7f1911b0a6e480485841bb8af218d401b81bb012a10a481e863508fe34ae32b8948885315e404a903d053a06ec31a8037099e13343188579123240dc73d811508da11c4845906909b63edc0288533205610a4695927b1e760aaa7dbc5791232422c834903709b614dc26cc52921120c1418a84d89cf7403c82b826509b5025673d85790c6a00dc14e81bb20e642cc85f90371f6e0d2c04a50bf8af2246429b86030a523922859d0b3026e43c2859c579206e42fc88884db21661dbc29b50b38af217dc29490b2a17f14e43a186050bee42ce844832b257141ce81b857920e6003c7f185370a7240e426d90b1889235648074fe38c0a3f8a839c579206e41cc132900f0bea2522839d0730a7e1c1c41e8045029141ce38a90389cf715e414e90371f6e18d4262813d20e502562bf8e7b143227fc504809513c913662bf8e7b1386232c26c8a08a11715e429f853906be1f02839c00f20ae136c80785f50bee41b629b84430ca5415e29f8539087617f430285f70d9d3ede33f8fb720a3181482b47978af241b20ddc1bb053a1e5c7f082c720a140f68ec82010a7d3f862bf881e965f031c2aa4797853a06ec5978fe10f2e15e481b9073040240f2844c1ef055541ce29f8119016643c44284d3386b234cc5e24797853a06ec59792791fc215e483981d70f320994033900f222e195c2fb82a90ca614dc1e88796a0e740dc2bc907306aa0d7410092010cae403c2fb853903be3a1c84482a8a0e714fc29b84db1fc717dc8074b2f9fc206ec14e8b2f1fc541b601387c122ed3f8e31a809308fe3f8c08a907323b2195c93590690a4e089a7f1c6310af2235c29b835506ba48048074b2f837618d47f0829d006e024c2bc8fe30c6a11fc318903720da045483991d909b6195c59780070562422620587978f2e1782597d0730af214dc3e0804908162cbc1ed50738af233b629f835519d941b631888d7201e415e26d85389fc718c41328acb022a403a7f0c1bb0c6a15e426783590a6e17f43c241bb9fc20d541ae9201053a06ec2bc853919da180c2fe85f71fc506ee6df86351fc206ec7ef84c50af20a7481ecc0508161c0281ccdbf02911b660ea86d8a06f15e42edc5db07d207ea807c429055d3f8e08786ce9fc30a7431a8037034615e429f8537222e00bc195840b0bc13f7e2bc8fd592320d6474885370a5233ca7e3c4b5012506ee0dd835506ba480414e85791f6f4b9c7a8ce8715dd06ee2bc85370c0a14fc0dd829d25cd39ee2bf8a1088533a1c0f7429d8c6a00dc2bc862f21761f2429280511ea210a438884cd24f20a7448c904903d636fc32b8f38853b3d4431a803721761f24214871124f2133414e80510af233f485580670cae11ac0b6471180a2149431785790e222464824920103d63ce4013904719e601768a6805c8e230144292862f0af2345c1b084c526560ce48b88dbf0cae1c4473d8148885318d414e8037034e42ec3e4805106aa18bc2bc85251ea241240f580270c6a0d6499584c51b7e195c05b842902913e96292862f0af2430c233800722e10a7685d87c900a2149431785791ea20a7448c904903d647fc79c429d9f4a42ec3e480510c5e15e41b08cfd21561314995833922e236fc32b8c2508d60a7492384da9f4b42ec3e480510a4a18bc2bc835906aa1314995904903d636fc0138657016e43c40ef81fb1f430f443294f518a4a18bc2bc8f509f3718bc1b08cfd099e072c1b683f508f93e3e1a785ad1ae92e9e2d283a3174d374e65083ef1ba53e0617c91dc9e130c040688a46949b0b0c588456b8ad63c2417b830314993de67cc82a89ec3184c6e64f5f9e863be27aec999058a207a79fcf3f05fe0bcc4b94f5ba3da27c27a8c5bb06de15b27a1c897058a330a79fc98b05ea25ba667c0d3199d3cf6304865108993cee732884a9e73411c9574d1b9a361eb2795c6070542121a38fc01f0e3d3c7e1578265023202cc1434f15893212bc40c4ee381e63b8a1a9c4e51e2a1134225835319e53c562728421208e33cc1ad84529d3b09b474e82ea9e130bf42b54eff85fa0be445c4ef7a2461132778cbe508a1)) (q (ReplayFast.packedGroup 6 0x18626d800f137615e426d8525122e1604003819714f6182c060879b238619a4305879b23860ae44cd8a3700c22b62334cb9d14922b1c4888b470cd2053c5c64d939fce43ac72683891cb536366c68d93057e268a6c6cd8d10252bd657a82b9057e203273dd2111dc60a1a57ad253131126ee2bc87c9000e16ec4dd48ff9b7e195a26dc4db11fe15e46148af491ff23fc26d858113ed23fe26d80070b0223fc597d02d13b123fe47f819b11fe006426d8581000e26144d98a1f1e26271a47fc57909b623fc13c85811cf62cbc743c00713660afc741c19d104539ee82191b4965f160447f84db165e390e467830313092cbe252858109b61494003857913662cbc0ea81dd142a2f2415f89e9104645dc7a94b2f8d460d2c597828a9ba70d2c35148ff89b62bd23f1d215163d030606087e3060623fa690c0d100012bd60038581123b26cc15c930e89b7001c2bc891d09b630a443744db923a136c0038af499430c0c17e897498b7169c4b84bf5858628d24ddca8f0ae317641f28570923b40dc4dd8647123a1f2485d834b0c6a00dc003860b0af2230c5fa89f512f20c0c4f685a70d1612640be89f120a627744f783a300c526ee003891d0c16269c4fa89791d4e26ea48ed03709b51596180891c89b7316c67a86471a421f2485d8635006e001c2bc8dbf09b6075413381ed23a62afc2b29053215605822b2c4c50aca13aa26dc85109b605848534c5b894a34843e490bb00a218d400385791b7e316c0ea81ed157e374c2fa90531941374e26286570ca632842b2c3d10e0215942ec4ca186c20ce42dd857098b7001c85d834b1942316a5fac6470c5a01442928dd303aa2fd419f92b49ba7191c2bc8851241a136c5a8904b05dd360e18182ff11dd35d61308e7c9a4315e4686c5250ee1342617b82f5116d328615c899b12de3c4c4c54c5b936225c44d085a705ea42bc4d54bf58af22f641b69210976b0d5c82c429d8a4a15e448c829c968702dc07b4ae385e626da56acd0d13352afe292904894d322fc4db814f13a1298e2d190428de31bc44bb85a514d1296e30286ce877f0efc66685a518b921c608988709467109c26c484186ae210248bc3590a6d23ee823844a8fc709e417f80c08e6b0c049304711a09a339231cc26d1b4114ae51982f506062b5400c88fa877f168c2d48c5a82b30bfc179830114ae0064472400d85fe0bcc060801914b5001e006802d001a001c1df81590a4a18bc2bc91b5123214dc81e904903d621043888c290c71056626f8579123205643f184dda08e14aa1dfc00d005a18bc1df8579236a075413285250a6e1374614800d0c6a40f43888c25044e0cfc6c1908d099602fc00b93308e23191c6ce84d10b02447c4c244dd8b0215e4292853706960efc3cc90f5185209e40068985119e28344fb8303082e13748218d748cbf34f48d0865e8db313d488c43bf877e003431cd30f058a4cc226ec581094a27da1dfc007001a4c3c0ce8d20800f0034003802c818714dc74885f70c0a17f43018e030d9d01068228984805b16042bf8a1a800f149431a8579000e1b9461485390a6e0104016891906b221046df8647076213fc014865906363d0c0cb8710805b01042bc85250a6e0efc31a84c509ba40f401680a386721c02016c635008213149958579000e137481e86570a4a14e40ed8c290dca0efc317828d004e4abc05b80bf018613fc00b8f5f112e3d3c7988e71203200b4051873489bb18d402084c52656001c2bc85250a72076c29b862f09ba0d5419c871122e236fc32b87a30f4e245a26ec6350082131499585790a4a001c29c81db0dca18bc26e4041800e01042bc85250a72076c48c841f0dca009c08a862f0db20dbc6844041800e15e4292853903b614dc3728635008240f4267847f1f36195c1aa8bb4808318e408980070af2149429c81db0dca18bc0208e5d06da1372020c5790c5e18d402085ff0db20dbc3f046d987e22a02020c5790a4a001c29c81db0a6e1b948618fa5004e181c19c81cb07ea342a003c04104ca1b6400392790c6a1334317879923b2195c6128ae3067e37d4878429da09207ac420853680831494317857914c641240f58040800f1b6431a8579000e2afc48c829c957f1494267847f0f32476432b8226800f1494006857914c621448888007083e2afc0288fb5255e3a1c5fa40078db2298c8ec83bf0c6a15e426787010db2298c8ec8635099e11fc32b911110a21494317857915c6014426d92af000e11d45a14ae38a4a2afe2bc853694c714942bc853894a735b4721491785420522420c52506be3ce236cc5250c5e00342bc91b50a6e014412b8dbf0fc6077c13290f50db20cfc042833b109600a23f1c5250fc5137673d8026885312ac74143bf8af20f941f4922a812b45ac420400d812a18d42bc800d09be24640ac84dd0dca411c29583bf085207ec0b643bf9dc60efa295ccf318f9137604a85790852178400682550af217642f084df033a40f41f7913282b3006c1af908b0af2246429b86030bfa17dc778400d8c6a00dc04a8579001a1b942358cfd02b2498c0f79037085217842ec85af0a5607648be8a53069642ac1f983f509ba0c6c48b8dd3162618d4587874723ea169420a8d751786477c77f8ae2922f18d4318891694a700342bc80950a56076c0ec846b02b240dc2bc85370c6a) (q (ReplayFast.packedGroup 6 0x275238ec2e3000a363443788ef075a066449484a512550eb615e82e31b1a0eb40ec81990e3a1fcc2d289ca8fe7182c32786d5212e247c5348d2e875b1c741d68619005a18d435b8b4b094a3a4a38ec86f03b21c7431a8e11212e384a38ecd8d03320b8a2b1cc0917f61c7460e43ad85c6001464b83570762137c69f8cf5063200a2171c2bd075a18d466087f3100e31cc6c683ad0ac612ac4968a650c6a182c32783170daa43641714563857a15ac2d08563094243644944c73857a0eb46c68005212a31ca3f9c2bd0fe60eb431a8cc11cc236325f7d27304611fce1d6863509560c5a1d6c2bd0c32363401683ad100e2fbc3f98eb9168a24ae30c802d1d5215ac494863b0f1a1cbc0958d130ad6099c853814b219224aa75cc7f3000a363425a80eb1aab340c1ab835f1d712fbe1d68807000a18646c6802d003242544db47f3875a201c30c802d15b22d121d6cd8d10de39841d68619005a182c31d8d550f190eb66c68d1107591f9e5f7921517e50eb66c680050fe618d418b8b4b075a1f9a3f9d0950fe53a4e2d28b44800b0af40024d139a26031c07380d9086e1f048b74b57850a244e302826b04d214f41aa835d004d1c36386891306be2d5a68ac4a509322bfa54cd25506a51dd62d98e8a800b1dd46c68d1510de29d40028619005a18d4305863b0f1a1cbc72789cd0fde272c6aa876112ea169c54c47758eea21ba726c4df1d1a39323bacd150eea3632726c4bf246a0524211811e9a2b001430c8d8d005a21bc68a902f0c1618ec3c690371aab1cbc0ec917b212e0a14145834b04d609a406380e7004e10dc1aa8d5524c22fba68ac86f000a18646c6802d01d643641c28d150ad6393268ac38503c6201a1c2c38503b23cc468a870d06be4842002cd8d03320012570c17120d233b256fc5b31d25001630c8d8d005a18d4846800513a618ec3c6872f15c22b7c4e6823f0b4e21d414581d912e92b8630c908d1b1a18d457088751a23038c6884ae18c9a00b400c89b695bf031c07182b915be3544570508d8c6a06f443a5089893221e283fc4990ffd41ce1f6802883c7078c143504ba4220a12824d1a90a7d41161b68c23899e308a4dbc9d3139a25d44db82f5047d177e12c85dea0870fec57d41bd837a0d5c0764a99917e26dc54c89cc816b1604133909721c202d48e950378c1622fc79e8974816b077405a503386ae484280bc5a512ed3f9e07780df0f813f864e6927d139d2c1e17e82f911d9297e2d185b30fae49dc9788b070b9522462d385a314d5201e2d385a514bd05fe403817f11213ed62d3823e982f10040bc4ba98b4a2fea171cc1705c62ea27d2c5b10471148e29c86050a453e6e2d28b689f03169c2d28a3e9b670bf417d88dc8a47148c6d94f5f85fa0bc44814f5785fa0bec46a4f3d8b4e4932798d07f08ba14f4302805486830dc41a0844a95b32b642d047358c1e1cd2795c5fb1e55117e30e845e9b070bd46c14df5881e41da172c33d1be90a7e1728592817b0a7c05e4b2b89422caa77fc6311ead3bc632392b4959709945654ca5a17646a260dc60b25210916178824495072a0c6524bab8c422eaa076cc1b01d92a0e25284ab15053aee027877a92433e5c659811a91cf239c18182f51241239e52c82f711cd3ace07892029d5714949434b3781e23aec5ae4a3d920a0c0c51e45638ac624b2530cb3705ee2412494ca61060624a2754cea9124e0c0c52f4ea985f60bf446d4e9187d60f62743c6050bf6181c1a48e5b87de15da220c609067e110465c4e4da0662d12214c6350851390e754927698fb0fac591c3ed090d1dd6075877518f9078e3038b2304d23b8c0f192109c3716cc3bb87ad1d6617326f9c4211dc536ee4ce82f3138d342668488bd060625ca62bd31105fe0be44ba4aeb9f0243148ee4ad9803221aa558c5af1561003600c800d15b20bd451b46f998ae1be45754c5785e20be456c4b478b6633922c0c1d50b0123be07586be91a726cc15f88228cab107427a86548aff15fc46982f511dd2ab62d18dba954b16cc969492fa47a0c0417c892e94af477c8dc49a1919a260c03a89e6923f26ec4d047978c2a1e5a086c10d09e24aa2472c91f11ca0bdc52b491f86060bd448f4a27944e2a3618082ff116d28ee46085a51199289e45c830312dd03b6142828b01da4842512ca2505f60bc451d4a25966e0bd451e486b90d62a345568a2693770af44db458184d23aaa2bfc30305ee2892030c5a713cd00b62bf8061005915fe2c089bb10a615fa4ddc57919b51e5e30b861916fd15fe3cb857f0b02018400389af057a0afc4ea800f1fc11e5e3cb857f00c2498c4c089e5154a26ec1a785ad215e28224ddc9810606232a3cbc9bb0b0201842bc82bf1fc237cc0ee81d50f2e008c7a949bb8afe01844dd4aa587260e3484449bb800e26ba4afc11111ad06ee0dd822a923b177c118807d0e0d1606030901700c2001c2bf8e1a85c7098c0fc814f05c5136e26d82fb05f228da26dca6b05fe2baa030c5811376136c4dd80610b023a1a334c525122d01864dd8581000e15e40308c291239018603089bb0b02136e0038b2e80c315e426d8525122e26ec2c0860b00c20064334838d072612ac5528c57213a257a334c061003215e426d8525122e26ec2c0860b142a27a44c28e430a41018603089bb0b02001c4d982bf2661) (ReplayFast.packedGroup 6 0xb246b686e90d2a3ccc3708003012e092a046c789011a0a14145860514c21dec027853a811b1e240468a6109960ddc7268cdb03ba02d49408b4f0cae209400b828301ee008c05c8e3b20a642ac7308371173139866128c9b84ae326a71dc3771c753936490826515c529860ce808d265629843c48cdb1c77288c4fc88d1130e285c306830321a537ae52990f090d339cc3c38ec88f131e244348bc9a32a0a2a434cdbf0f1321a41458deb011a21a414282690bf61804303828b212e29840738e3b033a4cac3c490491c9a3b3c7a983552056084c4758a8b154e29f452e82f71791393614580e708ba021c66a478990d21e6414580e7011a162c14282690bf6180484b852503da41243298add23f21e2494785769c7721a471cc1430515224e82483551ea521a604681d9112602d42c584cb06ee195c2928b3b1242364c0ee81d90a6a21a26c9d0750341224e6a1808d0a6a162c2bc819d2656131444981dd03aa14d46c98e131c6f0a1c0a4826b023d384e32b828301b202b42aec55d0685364e32b90f10c5e0364056826506870d0c013489383ba07540ec889316970f947a981ed214a3a1c196802311b7058487f4893811a0fe40ec928121e20ea449d8a2313f234242d9860d1bad21a6265858b0a4a236c00b889310d220e4789886291b7132c1bb865701ee02dc2ae80ac828b076490e408d828a236c86686450c7e17d42fd8285050e01345a580c901ee008c1b8851920a60d840464b4b91b618fc2fd8287028619120a2cb4f1b7e051246dcb4b1b251aee5278a7311b629bc35d882a9b270a2c6c98deb8ef6013c8ba4d938516050c3634cc1998238c21e4c60d07912d2e2c28b4a998338b41b98e2e969707646608257016a0cb45a5831e9aaf131c28a80851aab212c3294cc19982350e0ec82569a27344c1c5837f1f05344e6f58f88998307540f78d13198134be870831e9a2743b4132862b030d330619681d9214a328414183a921fd329e71b8e750b2a399a650d0e11935327671c83731c75326e18f832c811b364c0464c8b825230e4639c38b06f23c9a62dc84b065930760278051051505163638145051500c60188ec0982340148e44c09904a126c5024bf78b2e13ec1b9854a915f16cc85a489d915e12b4249889c915f22bc24d8c9e970f104481485b320392dc63da85bd0b162cbc8134b4f8d4247641454b4d801e0682521ca8f03da0a14897828a8213290c0844b4b8f32099431591171e3d2d063028348967743c4565862f016d2cbe2be8a1c965745ec0ec845d0ca62b7468b909723f12c1e1fd8c648213327427a8108817b02f414347418e821742571c285050e013483c4ab7801e291c6464a69869e4272532ca65093e123464d4a65a49631fa530d28108ba30b251eccc7194e350c6454a25828643c24ddc3791e8d26de4b58c8d0c1a24b494080b511ce2fac76b8cbc925b45ec0ec891f9d760a2a482c7c12402441a41bc83723dd23be7518bf6906f0d6427283e100923ecc92a8084875b360459f92ae870b185430b8c1083c72b8c4c64005800a078c4d842e1864a17320f1c00505c23634016886f11de0e1422e883725ae078a1c2c8ef000a0b840168807070a20dc0f1cc0703c600149034385800a0b8440388ef10de078c30581d922f6425c145828506962244063825d0f36470c1c284a50aa90b8631a8d8d05c2247c01b81e3000a00b448283ad106e3e044d3892b894a301a482cd8d10de18d401b81e31209247e002892d18b623bc41b892b005a18d448f492d90de23bc0f18d8d120b076422e917b0516425c68b80e7010e47e2477c2e1033236320f1c2e1000a363401686350332241443781e31cc223bc7c08613123f2d1424c8e4e900f168c7cd4385969a241c59d8b6f029e0b4218bd1ef19f2036c07487c085c30b840028d8d0c6a21bc0f1806b1b1a0b84437845d000a0e140168c5b180d018e0318d7685c3001431a82e100d6201c1708005005a182c18b8f810d1e2d1436185e9123e2dc45b1892d085d247e00282e1100e0c5c7c0891f134a24b6002834f134d0c5e016800505c2201c18b81d922f60a2c1a580c7125a2dc46ab8b62925b45ec1a58005123e16944d2491f800a00b459589a6862f18d418b8b4b0d6e16941a78b2a900f00146c6886f070b0e1441b8ce311210e16688880685c300146c6802d070a247c73081bd21b23e0449684ab12162d8c5228b8716820e8c0a781f905c124b60028d8d005a0e1448f8e611f0203ac5a2892b096a3552495c6170c6a393a48fc635062e2d2c2d284ab180d0e160028d8d0c6a24140728807070a21d2482c8371cc22c1c55b8301120922467af8a60906f3d5c51e4807803228920f1c0eb03c51fce29e8603089d1c7635f8e4c800b0af400289d680c7076c7d94005857a182c3f9800512ea3a9c4dd40059b1a21bc40387f3000a018c38e8619005a18d43b08e1113a627344ba8ca11f69201e6c681990fe618d46c6806310de00dc448800521c61c7430c802d136d1fce6c6806310de11760ec81e701ce036422e83552095079e0ec828903ce18149aa41e783b20a240f3860524d91c762728b4e875b12e4270840f05c73a6466e4063857a272c0168063075a29ec38e860b0d1219e43ba8b2e80c70af46c682e3075a066438e86350c162744708897513960e8c5d38063106e)))) (q (q (ReplayFast.packedGroup 6 0xa3a5c589006d1a4e13386718752474a32fc5290a790dce32f91a10b6a286210bce4106e63912001c003001e2d3c10b455d983a0cec73d426989fe092c44b90188497092c45683fd10f9055e1ed867104d2055c14b855c84d30f6c5b583bd10c5085e10b826900060a143008d3e8ce313dc49c8bbd14fa31440fc814f1df909a60018693042e000c26f82690e962f8a134c21704d2000c26f8ae92306137c3388d5506591d2614b86a3987231cc35146718a32137c32984fb0b2e19c497646cb8d96203a374d11711e10b2664582c88d970ef44d246a3a3d23872349c05103aa1a0e1ab8e7a84d3000c0ec82688b73207440a882325d2206a134c28504d2425c8fc8285051603cc3028cf9010d094678a8c0884970fec2008882842f2d3400141eda4f222720e7c1cf1c620e3c7c241cf872a0e1c716418b9caa485c72f402b9fea3fac1cb8e52800700ac001891e812f38ac7b6837f1ecd000e01591d9039e025c0c58003164e17620e7c02b012e062c32283770cae364a0c5c02b0996131c07bc63f0a2a356204bc0030056025c2c483770cae03dc6c985dd0a6a0fcc05640978056025c00140f78af200ac00182530656062c72682a9012e16241bb8657047603dc00b804d0b0614c43198b4281ef218c42f87f910520c0c2d38c06812f1624265402b849600ac04b82870bf618fc3654097805603640ce81430c8a4cac32b865315c213aa015c24b0055017e3498e32805715e4001868300560a1414580c701ce017c0ce832d2656131414f8c93010a084c4c3897b0b7225e202fc02b212e000c3cc828b01ce0a14134826b0d060484190827904a617542eb81ed0416021414c805f033a0cac0b2932b012e4a3c8ba40978476051407b8217039e025a02fce3900571a0c0ce84c5005643c471b402b8d061a8c0ce84c52656000c0908321031607648c190a50a6a017c2df85d307c60f9420582510056329c4d08e0a80bf02b41f985dc80630a5c10b402b908a08d402f802b00611a8e34186a30d9743c40ce84c51c6d1a9e304852717c91a8e00185d70a6a1a8c1f58e650ca6472c1ed819d09d51a4e7c3838b1f190b2636582c90d261a143c38eaf07163ac2351c0030a6a175c0a180ac8d07162400145818b0238c41bd8e2e8b030e0c1ca8f888abb3dcc14a8f0b0b2a3c0a128c7491c6508ee11d8241852e0a4c78b423b9aa63dea0a2ce331f160dfc7c6405f81420944341805e81ef08ec12182411f3902f66df8bc88007000c5e48dbf000502366898cc08007000c3cc808d212e24b464d40038006023444d855d017a19143518145104102f605e855d0006023444d857901ee162c0ec85310cae414c53d8b3b016a16044db8b9e81ef02f42ae8003011a226c32b86410bf6189c143804d01ee14d4011907506e202b2351c02d144105167268ebe817b0684046c0030dd2236c0ce8a65011a1e64142828b018e1dec001909711ce0a2c06385790d2a29ec6038ca9191a105455b408d8aba023405e8e37009a03640ea86e10e0205141a1c3a1180a14da0a2c5250e024a6c29b40bd811a000c53288db0aba43c406c80bd0dc205140168893180a1c020a2cb7119a502f687880d9000609940eb808d0aba299432b862f03aa1b841a18700811b157446d86e90b161a8c71b88db0b1607542ae800314ca195c0ee808d017a14d41968145015902f62ae86e911b6162c351853503ba0754001832b16961a9c05e81488d4f299470946a38af2000c532865721e2099461284130752429c4738deb21e2031c1828a3d0d4e323491c86a28d4f10c452386c30b564a043ca86a71521236e2ae86c711b6350c19648db8aba1b1c32085fb050e036437490ed214a236a374c1d90dd115762ae89e7123f247c8ba49e793ce077474d855d0656355a4f3c55d1259234e41083bd13cd1dee2fd863f144227d44d88a01005a18646be455d8aba38e2374c28504d2181430090970ef5195617b86548d470c542c0c8e7180d15766a18a2502863282046c28301b21572001c003169e0232051c3610822028a046c003011a18d41bb84cb0dd2160448f853b0d460e845cc45818006160404686e903b218d41bb84cb005a08247d488d30e020fac80a859507e6409a469c3e307d240542ca902691273fd47398b9907160f9480d48698046007c07b477b8a7a1dec329478983d22a4a3bdcadd23f11d267c383791f151ba60468003125a18d42c5852509960ddc32b8b3b005a06848298a7b1c86234a125cdbf0dd1000e001824b0dd30504145424b9b7e000e0ce808d0c6a000c34a932b050a180484b802d165629ec12546958516039c14282691125085e16486cb0dd6385c3a48e22812f0b2436586931d4a1a143c34003824202340168635064209e40ec81d503ba025c34a819d010a4cac7398003042e3f6c43481ed0d0a3e4c34982930591085e7648321065642947df8fa919a21a0c4344003811a00b40ee81d9010a18d40ce932b1d9204848788d6d000637ac88b82a880070cac8528fbf1f52085c00146e195c2104234ac09703ba07540ec808d0c6a14d42c5819d0d2a350c5a5808d0c6a4cac32b81dd03b2021429a8653015a0fac3704695811a18d40ce932b0b1637ac18a86948dc30f6c275469583b209e40168a63049734246034097811a18d46bd400381420c8413c828d21e2) (q (ReplayFast.packedGroup 6 0x1d264aa84348e27091c3dd46e189ea1ca2365c2fd05e22492363c5ad0b56319235ed21518751a9e1ab8ee28d470cfc9044695810a37d22ddc60b0d1e2d1435e86c30bd218542dd46939ef20baa341c13d055116ee218893f18ea43e45e0457787fe4ac21dec5ad0f4104b60968a6d025a0ef21dac31d05d1048e1dd83b5024613da1efc4890f3e07b2079c0f311f5055e2bb83df02ad15de7e28e3f07063f2a2b0c35f20650f7e1c783751c8104be1f183de811302248cf4125824a04ba2a2c4250f6d150e08492650219121696592d488ef15142a18f7487b7181c5a04347868e0c3474f8ba4872f39ac1cb8e771cbd0ef617e88ea87331d24046424189861b1a099cdb3125104b618182fb126904a60968f170252391a096c12d026638620e7cfd71c8e0dfc7e841579c8e0de47e8413f952a2a9c52586251651038630d8a9e816b0ffc6984031875e0d22001c0bd0062066c05a8799000600c487a8f23027e03848bf90f102ae18c41328585222e0cac15541578302316a09fc031016a1e9c87840b58062066c0188003016a18048f58287050a03c407091910b12076401880b50c020a1c0c0825718b503862678758816b00c400180b51b4e00da05ac031000602d48739065082220a407080ff8722156409f40e18f4e00c205ac03101da007c011800320d606f40cb80b5099e162c3708ae1005502d6011862d208900c605a8601050a076405a8601050a0a1c02680310006460c62d81d501fe03841f58e6481c317d42ff907b17f902d6018819d000602d4318826503ae43c43cc80e1055e06d40f78525250e2d0a070c003033a1e641328ae3192e14cc88340b58062000c07080b5033a20a432985170a2a14342ee83f3090902d601880e120a6000c75a8253011606741958a43105213f420687130732194c0ea85151da2121414383eb07e6343c0ba8209016a017c46986cb02ae09040e7877a873300c400184fd033a20a41428e8f1da10b2640a82838b5a301a0e7c3bd057e27aa070c0e103b2095c1968d2f04ae0cb407081d50d260c7a07fc683192d038614286050bf6181c145803100060a641418bfc806303840188601050a0a1c00181d923060684683915b1095038600181a121ce003c0188601050a0a1c0ec85f50bfe460c80783eb0efd00c6018800321ce0682018c0030062075c878879901fe18c41328bbf01c2226a07fc03104ca075c3cc887d000500c6164803101fe073c1f9920e811f023c2b08924839f00c416483eb07320a2c14391cb039e0f941ed439981fe094c1648031221e11dc1f283eb07b614d41cc447780620a143028283839e14f207fc031059203fc1f28283050e18140e78cba85070a0c02683eb08ee0ce40ea8f53034111de1ed81d923050a0e2c582850c0a073c29b40ff8062000c1b688970062236c00180ff0c5a1a9a07fc285039e4122018c8db0592000c2bb80310b760cb2018c2c911b615dc0018695239600c414386070bf609ac611840b0f9a0fb4910853507b500c646d8577059211dc34a828301b200c42eb8ae08063094c34a804d239607cc190827903aa3d4c1aa8bdf0d2603fc01842838506000c83886a28d4f0a0c83586a70c12036405984cf11ad1a56001828b050a181c2fd877e8b7734bc44983f5241d15de23b858b059216ec2bb82868b7711dc2c582c915c203640d0457784d62b8223bc00311b61a542bb8287050a01345478477004216ec4414577800618b4303860504d6308c3bf87cd05162a3c1fa85768d2b000c46d82c90d2a239c143804d03aa11da473c2c911b61a54001860504d62f6429a9069075e086234ac0030c5a0a14303826b0d2a308a23bc62d050611dc5a880d9099e1bca46dc785059122b61f8914b090111f623e848680630484056813900611dfe83e877e88fb04e423e489d923241a244dc4cf15c6235c5a140e1883e0384353489785160a1c13590688f9b224c14386070bf61f32449c29920fa1212441c62d167e15da351c4cf15c61212164cb4d129100c604686a3052e0b2401841cf983a4a3a02fc1cf00bd20a614c8cb3022d1d66759847f0cad0e661f985d904ad00ae3808759105200ac1cc838d072639422b9cb99200a475460842178ae6085c1bc838b1f9d15ce7e48e3f06fe3f12233c4670ae521f60ea852510bf15a476d8026908b0e2c1bf8fac87770eec6ca8ee4905300ac414838f070e39b2414ce57072a3fba3bdc4a5102d1c361c589ba8b730dbc1fb406d80da1c322acc55907f610044f44559958a2852051c0a3104a12ac40e43918b722082051c4af095a285a001c3910146000c145819723b10e46051800301c61a82051c0030336000c0cb80a3037a131a051c003014619042fa85fb0f4e0a1a134cf2d1b0e3882051c00304d2028c1aa80ec814709a40018b3707221dec0cd8c1d01450e4600182690a6a0a2c0cb819b03da195c3d3426984d2000c474819706ee1dec0cd80ed00461b840154269800623a40cb837704d243c432b87a7000509a600188e903364cac32b9065000645ec0768391015a23a40cd932b003e24843bd858b0ab202b41f5819b011209a41de882918ca2e1c6314829857e26921c8c0030336000c474932b0cae1dec8328410805700ac1c88389071639ca1c8ce690722406a3bdc003032e1dec2c481bd0c7e3594064477b806e) (ReplayFast.packedGroup 6 0x1ac126809f8f7a08ac5f7809e849b093413981a0849b093401f82730f7e01a40c18d3e84e70a940ce8a7b00d621f401687bd04e50a963df806b054a00fa21cc60b00c10a9619692b9054a10e435d8a7f02821fca35dc1830ca6110c29e865f0c06149c7244443887e14bc2248769029110e609e81470306194c21c84431a4a1b3a152c5f50bee0a94329853d089229fc22181488277107c67d8ef70275084e35f8bff083e12c409dc4d901e900fe31a803f027621bc48e413b8c6a00fc01b8a7b0d76015e43e802d0c16427c3c687930cf21a2c00c8057001900fe0358635007e08ac118813b041b162c824804b0e0d04ee3a19247013b0c54107403f849a18d403587bd0d760274262803f00d61d0c04e808b0276083495c413b8a7a180c2fe86050bee149c367810f027635b40298026841b18d403587bd0e86083435d809d098a40ac109852f10fa20f41a5802d0c2629fc31d81490f1a1cbc19686570ed2104c2178978813b1aec0358713013a15ec11547f78b161b94107457b8e86083a139c273180e06fc47284010af509ce1398c06808b044c0a4913f008a4a6a04ec09d049b29ec43e802d0182301a0d6cfe30a71027631a806b0d761c4c47084cf007f21f407c8743041a16fc190806b051a00b40458213213e1fdc3c980011da63b5476c86ad013a06b41268973130200fc2a848e18e8613ac53c92e68e2709b418a8cf703411aee0cd86ba8183238c06046bb8e2601ac29e85290f7a43ec03587130f7a067404581770a7a14a410685fd10fa03e432985150a2e084c3fb83bb0d751ede08984b911ad1c4e0cd8bef10fa42ac1a5806b005a0714309909f0f1a1cbc3db87130afd23763058f6090df00dc2c54829887e194a403c19708fd1f16244847f265620f488646bd9ade24ec6db8619a6160aa2257c4af20fd14ae2579088894321f40ce8283894a30520adc63119b2341206acc15213e1e343979215086e056c06a41c599ea44b449d406b90fa21bc03584a1050621f429581c50c3101ae43e886f094218d4295806b0c3321f431a8283006e14ac25089ad11f226c44d2802d0c261f12295c19b05051286141887d005a18d430c82b90942266c01b8ad50a56246c47c8997131e262c1ff830d115d14ae25082b910fa18d49a0887d09420ae431a8283006e1864016863b0f2a1b3447c89972506263a0e2c1c520624254255929689430a0c0cd80048853237441443c3900e23845ce43c18c9a266c15382f317750a9e1fe83c282b310a435e83c1078605641d182a7196105661fd8cc680af015c17982ff14aa056452c8fa5149d015e4cd805709423e9429549b7a4ba2ed24d0c46f0f412556273853d1fce35da35ec6bd189d24b629487c1125701f48fc47e3950e2a8c52c82f3047d1f1e3f18b08894328a417a8acc80af015c518446f92aa28dc2d68afa85070a0c23784a1134d1f1631d8d9118151286237887d005a22ec4d889a513120c042d2892a88df0a0c237887d005a186415f82b9101a22e44c8892d11f22ab44db87c5094226823e2c99b0f8e1f14190863b0f261e2c33c904d14bd26de15c82bf101a1864181823f134306744b4492d850621f415c89911172263c15f880d08de00b43e4899913362684181896f248e0674182892d2545268615c84a510fa266c2d2802d180d24fe24c89ec925b21f499f490391820d3c49648e18b4616a45b348dd8b5616a451f471391ba0c0417f871291ab0c0417989028f2f0c0417f88d48e2748544704283927e11bc43e802d0506253c4b487130f921d6c9398c0d0342226c3cb859d262e13cc15c89a88e2724fc141887d129e25a438989b31312269445d85a90602306a389c63520920d2c43e802d0c320ae431d898f133a15643c687930b521bb433c83c30e2617424b4d34b132d0a0e49f887d0506253e4b482b9129d0a0e01689a105722a344d2828312e1268643e896f10fa00b451a88b90606301a4aac5a90b5628a238dc97b13be1c6c46240619476018480b898280c31c6c030494f895626b249fc46f10fa067457a40e989be01a453f8065097e03a247cc9b305722672074c0e908a5238e49f832d060a49da46ec8e306020bfc46e48e394560c0c47a48df8956237c47182ff11f1237e18188de927f266c18092431335237e1808a30908b12ac5924789908a237c0f4878888df21f4437434794ea0b0c68a4243868e0d94237407b848601ea49ad2151b362652496c8c7242a230a494c11f02911e263c48c4491bf16ac21b81e911be03445164789908a16b43c449219b6e3af2220c58b0d420b4c220491f83d60c6c77d48fb84aa17723dbcb450f6e1c8c90a8a730b4a2a6a474c5a713e921f63cc887c91cf205c93e881891b7253c5e782df170902268cf8049011115ce2b985d30159234e0f58ede913712d4681489791a227ac03a8986912b36346dc423992ee261411c897e912703640738026910725ec93e897890fb000c0024845908a30ec2d68a88908b16ac2d48a6e905329242d68b688f9b2a2c54a848b154d1eee4b989c51e7a22f2247c9c7138227144e18fa513710746247881880ab015414281d11cf5123e247881681ab225406a88888f6f1c8c2d685a7242a3132363c6c714fa16a4559477f89d2373a365c6cb126a0bdc5d8477b897a43b23acce3d108a3272351c6a30a79))) (q (ReplayFast.packedGroup 6 0x18ec3c987470d5a169456982828783499c0174347893247d2158cbf50de10a0e2d288ef0505083620f84b51c9101166d68212805f21f400687ed005e47d420a86350e8e0d1c035802d0c16427c3c6878b0e5e1dac82681c3041a4984569402f808a003403582b1005d0a962528094805f1d0c8fc802f05490ac643e806b001a18d413682b0870b2b541618385175230ba1c2c5a90b462fe2159c60b0d161e349af863a85631d0c973816c8507304c2d28bf0849b24cc938402f83de0c6c017420d8c9a106c52b8639125d0116022800d10fa16840168635012a20fc2528613168a28d42d285ad1069071630b8615149a0e120e1c42f08621ea4068834f124d0116016887d001a01140e181c18c6a309a029c1810a7901160228305001a21f42d0802d00a629ec60381c10c6e29ec3058dcc838312942424053801a21f42d0806b005a18d43a180530c260d1c0e0853d03de18142fb91f50e8e2d142f8935c838321f4035800d00a600b41a5820c80a7071427e8870808b0114006806b10fa00b431a853d00a6070499581c38c2618ec3c685a10c6a1fa43f68439047d07063028cf680a7011429e85f700d6014c006908f0301014e03580450a7a022c0e08053018e1edc006887d005a1fb479b91f4838301ac022853d035317dc6078180808b01141a5800d10fa00b431a81c11a2e01ac0f78f6a808b42ac68b887d107a0d2c006806b005a070c0d481130972040c02241c390fa0d2c006806b005a2b5c01481c5038608361a39274838b0f941f988fa838741bc43841c1a65649d20d4c3470c2618ec3c6872f0b421e245a241838c063f9c88041818c0617f452d417794f6071c345409ba512266a01fc53d03de00ba00cd1730b26083c01082b0801b0034244806b0c6a00fc04d803703360064824880712360d7c1ab820d044a416401083c080330034244809b0c6a00dc0cd806b005a0064105817709ce065c93c83df0c6233ec1af835701be480482c87c100ae11020bbc635100d026e01f800d00d621f431a809b04a641249398a7f02ee1f140e1820d2576162c18a81a882ef00fc04d863504a64124939806b02ee34fc323820c82ef01ac01f809b04a618d482492731a2e42ac0e291f881d3107c26c80ba8137026c07481a081770d7c1ab8904813f301493d83f681370034074809b10fa237c01f8247005a02ec159809f09562852060d0cb01a502ee00680e900d602ec3e48dad10fa026c46f803f005a110c27f90cb01820784182802f0a7214f42eb85d5180a0fda074c0bb01d221f4035819d09be022c0068489027612bc642852b02b701d41d286528177003443e828310fa0034244806b0c6a0674995811311ae02ea04fc5b3038100fe0068489007e027c273815b0462065c0cd9279030233ea0adc4e7001a12240358635032e066c93c83df19f60d7c1ab80df120a05dc1008182813f01ac04f815b0342056c01f84df00d20932221c60b0d161d7c159855109562842159c4ab1425056e035800d091200fc31a87bd02b60acc824841994fe1aea159c63500d6162c29f835f0b1614e460781ac82b71efc6d6832d2572056c53f81830886194a0adc7c90cbe14f40f786031b2e35b422740c1a356237408685b70831026e255929c807f00fc115806b0f7a15ea01fc00d0c6a00fc0cd8806807f18d4035800d007e21f4305809b18624d045418a9704c21ee46e540bb8a7a29fc3e2409b8942003201fc26d062a35bc49d809b007e11fc67b932a807f06741bb86310565003605d803f00d618d401b800d0182056c48d904906be0d5c0bb8197041a089490083c10042416426681150afe034c755457f8b1606b21e0c92d004e14e402b858a841b412453f822f0386162c47e415b8c6a02ec0ad803e8413139c00d80ef233d056e01b825682b3015c420400d8c6a02ec01b803f048e21f4016800d20920d2c68b819b02b647e4039820902b2301a104c635017600dc6f24159a13e1e34376872f02b21f5c1e0415b8c6a02ec01b806b209242ac0cd84110c8e09b418a927b0412149431791b50d46377c0ad855b0b7108268248d1703de162c0d4c02f0a71003631a80bb006e29ec01f824710fa00b40608c07003200343eb861313360bfc3f140c1833602ee01f806b017614940d4853d24e629fc06081c3845e149429e862f24ba0d5c13991f902ee399441481c2818306a405d85250a7a49cc117806b1a2e42ac10791fb038a252205dc03f00d618d406081a904a641242c5927306be14e4372822f0bee083c05d87c0835321f4035802d03520c546b7893b01361862060c03f00d618d40608253041a162c11792bb0a7223f42fb905a8353184c31d878d038e10e45a240c1818221f40e3802d0c2618ec3c68439180d03060358d6f0e86082201fc32100d600fc29287c90c5e03042bf8211045608c429e807d229e1b3c48d835722e648040cd8411032e30347b2820f09aa100c20383ab0352461411a86de8d9f345c1b0833d0ec6083a35dc52524f6060c420820b00ad15fe01f87c914f6030443e802d0336006479f8c06818300fc29280c104620a96939853c84e7191c1028f38849b194c0bb8182838f15fc6c1830110990306016887d007e1f240608a7b180d015e13781c6807f18d401f824d006e015c115891b0fed015e31a824d006e066c53d8056849b) (q (ReplayFast.packedGroup 6 0x10442de84c70c5603fc029846d08e211a410183f681ff43b48bf84111ad209f4263862b0a5e179c23480fe84fb0ee4201409f82ee029c87685bd096618ac27f827d030233e4208809f0a7909f670191ef04f905de12b817686e70c140e3804117021e6c82687f706e637320bbc1a1065a18ac78d90e70b7a05dc004869082ef0684873862b1e3643b4085813d03021224157853d038e0d2c46e8176816303e41d590a102fe16cc05845438a86183c4cc89951326158c80546838d0643b2348c1ef10ce1a422a1c7f70f3646b482685428d2f18343078aff13362c0c5848697160910e630686fc82ef2e0453d81770d1e1d4c3618439126a240a020c0410b56168c4c146fd8c1e1bf246ec35506ba480245ec9f713ba05644f9443b8c560d7c21d8357255922de0ca89f8910732346548d4f199121ce5538a951a9e2a2a438ca1713f2353c502486b8b7a21aa2f8c62f0be121ae3da8fc290a725ac0688c8c909b322406889668d7b0c5435e862f1dd1211691b9230901703444fc46939516034447544d984da13646b783150c5e36dc34942c1901625bc160897490871ce485e484193962054160898e907f206c4e882c1132920d63fa88b9058222fa33ec807132114ae33e872c8273190409c82650a551b5e17c86d68fcf1f9c4ea4807939a0b0440b47fb9326206416089ce8fef186c30e89fe83c7078c17882f913151fce27f86588033020c3298e9722be00623f3c81f0582266236fca1113fe1b7c4f947e390861f8c160849310311f8e25688128faf20744cb82c113a51f1e26b87c583de4a9c478412f825e10422b3c62b004207bc2b347bd8432009a229c62b08a607bc3bc4453804209bc229446988d21da23dcc2f105e62bb23d4d237033648c448044f784e22f6a1ddc4331df106de1168231036e0272091c6010f5502a627b83bb024602a48a382ca8f1313fc21984110c7207b4266901884fb139c89581191c06108c13e91008ef3356c9944453a4920ab2109c19b04250b863bb87ad05c10d6e2da872881df0e1482c835b01de114a3bac48d26591dae4a28b0a821709b418a810a8e27377456d830112491c463888a3905ea2b6a388c2ff05e6297237cc965194648a459646f1990e31bc64085cb8c423b722ccc5990b951bb668d8ce48d2f1a5c60b46df89161cf236bc61b0b6a1a243bc8dcc8d9f16d46eb42e18b6a0b8235dc7110e591a5e34b8baa8cbf0fec1e3464b893e105427990f285c30b849324639a0522c1c665463792de0b14405441b92f225f420d88b68c33220c4bc80d1116d17c66f180b311e1175e13785d183d62bba2dcc4a5127d0eb648f83ac8b2725ec942897e8af70b0c4ce903f12dd158e962899a8aaf026c2528490818b109c06244658c5e480415582ad03d63b820f0c46503c22c4a2a6ca7f029114b65ff84df1dfe07ac696420980fa082205cc62f04ca2b2c57180b91bc60ab42ad855f0aae46ec12c80088a57445c15745239bc249f44fd44db90460b144ce44d9862a3a7221cc9f113ee27b421c89dc87730ee426a44af87d20fbc7b844a18c96266a248d09f0f1641343098d3d1af21f5a237cfd30a9a3dfa0ffc6d703fd110e2008508888313cc4a3443989e64912217c02302c10e9e1d391f88837034420ccc41213d0f7e2c28ca480af14b402b43c183b2148a1dec1d91e610e162108e9481870d640614327927a1fa2159c5a91e0d0ac62928fe2832b12440ca42a7961e27aa152d1951d190a0e30e8b28847305a43fd41c586020bcc45e41c194023cdc4fa41598b6a3a2a035c985130216d411c402f90fa003401787c9012a2c3c31a816d0a4a14e429e806b005a184c0e0925d06ae05649008747070a070c8fa8499213e1e4c33c87750df22d120e1cc530abe2bba0e0c06b001a00bc43e8b0f0c6a05b4292853d069600b43f684a524ea427c089878d0f2a29fc39786cd086e031c0a484b922da1fa20acc5250a7a0d5c92e864704e6056204ac87d001a01ac01780950f9229ec31a825b005a07040e184ab09321fa48fa8419192d070e4358c06838301ac006802f012a21f431a87c9161e05b4292802d0c16450c8fa8499213e1e4c3c786790e8e07043ba89a105860a0a0e0c5a103322b6204ac00d10fa18d40b6800d005e21f431a8747161e1f2453d8095005a07043098b4515be136a04ac02f0f92003443e802d0b4229ec3f684a50fda182c5a287a10bd21cc40e190a315a500be31a802f07be02540178635006e412204ac00d10fa02541528095005e003443e81c18332070204ac00d10fa18d40b68635001a07140178095006e21f41c2834b005a301c84f878d05621bb43978247064e0f0411887e700e60a9a158c78d0f261cbc33c83c10b9a17442429215189107160cc802e812b21f400682b1069600bc035802d038a025456c81c1168a185415993071609025620d83bd10d60d2c0cc8094877b0ef420dc19905490ef613682b10696066484f83bd01290716429802e812b02540e282b287bf139c01b858b1a010f063e382c30ac50ef63c5904d0f1a1dac60c8da115d50a0e5fd83bd14d500be006887d0c6a00bc0b641c58c6a20fc23785a910e500be43e800d005e01ac6d68283038a00b41a386350fd224f42ce4347a05e0b0c422428380d600bc6d6800d10fa00b41e08a57068e07145a281c50c6a) (ReplayFast.packedGroup 6 0x4a044128a05116e23420cfc99f143a288c4f5860f033d0306060865282b70b2400684df072e01a420d808b130e23440ad89ea8837103c1ac9077221e20da1cbc00d09be33d41648a052502267c4e488d10c1e195450742c9801a066c0068d3921da057c3f5877b1ad20b2474790ec859302c474d42c58962325c20f9085221603a211fc4b10125078626f8d2c833f15f42da819e812b025441c406186ee01841a7855482b315f40ac4177858a0bfc164416f93fa270450386551191026e248809a812b221407c8bcd01163a04404406195fa30f4442873f188d004e2db85a70e510036009816f00c21fa40e0809512fe284c2d3800c812b05bc03081e1012a05dc50a41e1893227f20bbc46d142211b40bb80070c761e2c39c89fd217a281a0e0c997058a20720c1c9d905862672030c1e1038205bc00380130c2601840b680370b421d1c6d687ed047e169c90d406182de001c255909f0f1a07840e086310c16004c6478037038e1a2c03081c102de182c00384ab213e1e343188c8f03c2004c01b81c7090a1a2c24783970c16427c3c681c70d161e2c82685430306266c2d39181226e28ba0c1d09f0f1a182c20d87bb0b4e282c0c188cc8a87427c3c6860b0a86266c5158f3d11e9150e474841a890b18c46478013006e071c0b7860b0d1636b424741e182de12ac0038095213e1e4c33c81e10af627620f0c16f000e12ac04a909f0f1a136c0e0860b0d5e3cfc020868a838305bc2558007090a11b4309863b0f261e2c356904d0e7207048fa92bd23c20d94279830503c2154a0e0c0130a861314242803708da05bc25580070d7a182c309863b0f1a071c345878b209a07040e486150e5e182c30c87bb0b4e09844fa8a010aca23320e0c4ff0c2618ec3c5904d0f1a1cbc0e086159336330c2d391812345070630c8e010b4e3dbc13f81c08a8705bc00384ab090a184c31d878d002600dc30586bd038e2d140308485002600dc2728359106e443c1f0448f8c6e169c04d4485812a05bc2558109000e1f2a0b7c16f0026285a236c62f2176160c3e48abf00a23d5221cc61d1fe23ab475143b9946614f46f8854c872f42ec3e4835d11ba14d47a881de87232f3407c83ba830703446748b2082df004c4cf80950026288c4c38a0f006e23440b7816d072e13c417f860f0a0a14843a989eb0e5e060c4fc80d11bc1060e1ac8fc7217628140c18a1c82df00dc4688a0f09e20bfc0b78391072f127c24983b913f10e46507839713f2105c1c88f08872f0e5c1dccdad14090e5e17f860f0e7a0e462d38a2082df028c412850501961d4c35c816f21f2052c49d89c886e7186c5504351872e40220c1c18321790d366e18d30812b025400987e9142e265c4bf82c50b560bfc40e82e113fa0036089899712fe0bfc0038c070912129402188d713e233e400642e1800e126460341778c2e185464c4095812a315c0bb921b0b56306a13ec5b30e8d02560bb84ab000e100404a85ab1ff213c44be409582ee09f431884010b7e004c1a6841f05c20254208911110a236b48ec859717ca02ec60d9101144d0d36255800718363cfc13686af0c6e305417f909f163a2652170c5bf083e0d648d29049009a44444288c1b0f823a2479f427d82ee001c25584011c023fe212bcf431ff105de009899f130e16ac17f860f080205dc4fc849f0e4e13c45074177930e0bfc2d5860f080204545028dad0c1e028c8694115892607f2035c40100d5004e009811502be285208ac013022a05dc0af87eb21ce280c4fb8a1b02a3127c01cc4f30796192a009c115024200e431a828d02a21fac0bb87d312fe16ac0098a1082a304548738150846f13c410a415182ee100401c87eb04ae05442d5823684af127c24989ec82a3054412b82fb04fa15f45c086de84fb100481f93010ef9095e2008237846e25ea0a8cbb302a108de4c0821f89e60852009c5b50c3615f410f860d0d9e1ca46e686890d16101433c82e10b9a1f6c3ee82cb046e004c375421f9606300c30786d6842b140c6a292e282a310040a8857d15d608520a8c21f15d6054487e421f8d9e0856086872684070c1457341af8b6a08520c1c6ef0eaa4a120bbcde7022b00e408a86730fae014c5c0815f1632100416085ab107e13c462b8726826b13c441f41158072057c56c87d70fc62c6420082c10c5618fc2bc811509e61fea08ac5ab0e821c9c124860f131903fe29781828153006c011809f822a022618d882680d715f43674053908e127c40340398fd6057c029803921da18ac085819721ce3c6c88b83730d0500e68bf80530a6a14c4428911121da476405381c909120c8431a828d222e04d4263868d08aa06840b3806b1b3a00e4208808914f60ec4328818508d23cfc054817713c213c44f1403989d241945f090a109f613448c68407066a357c2a583ab090a1c3c1a8834d035e02ac01c406b814e45fc87684890af20cb476582a9048e18040809065087229ec79f809f07221a2c3d0864f0d561d4c3bb87310da2123c03588bd043e03fc067899a82ef2e040548f0113c504d688b8851222243b405384b30ef20dc492484ff060a46dc3d587850b7a071c53d854280a7057c0bb819704ae014a07fcde1026a281c1c5905c813f10e453d8f3f07221a2c3d087770e6222f490a86a51329014e0bb809f21da35a4196827d20ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9c05f810309fe09441828391000e307a042c9eb144616a4042410b865606ea01fc2e7007d01260df82c9003e149c02484c50b1605c429c8dbf0822162c0154049837e0b2401282c3000245fc8768049082207bc341810b0a6a35a4341801f02560fac27580871e76194a095c4eb17ee194a085c01f004a027492d40498c560b2429383550a7a445c16181bf0b8643b48bf85790d0604f415783050216122419583af07b60f941f98697077205bc1bf85090ea61d5c3a8812b0cf241341419265009232444a58b2117950ee608486f1142a0dcc37c437f880205be0b785a30b8225744cd80d118fd0d36278844085930b0c0df80010592162c1bf839706c21f541a643978b161b940ed90490a7207bc02585f720b647e21bfc58b0dca13141b8836b021e0ac4165853703de2d4c2fa81410ca60f44380436b8dca009c0ed8cec859740e40d642c986e20b0c09081bf000218d431590ed02160b241a6801d03b607bc341836b03de1044190828d23f202748a7855905961bac8b18e350d0e02321b5c01d03b607bc341804b065608c21a6c36106990b2631590ed0216000404081430591020600e81db010247e2164c62b00024804164834d85ce0cde01381ef16a50b2627f917f0a6a29fc16482e3875619647428402859345fc29785350c56159c35142c3837e131c2c382c921da007c2c5806706860b0a06ad21f099213fc1c8800701a90b26263858706e243b42c5903d0587195c876858b1b261c020dfc1bf1b5a0682160c63124023edc013429d8b161b9448c81c7004e07bc08c41c783b60d7c824418b83160dfc1c58fe4837f0004160829d037e2a64208852524ba019404381c705ce0b84724836b0159071e292925d06ae49ec0e38783255d071e2ff882880630dac018405da4023ce402e8026837f0004160852524ba0a740a18837010e06fc1718464837f0a740a182c1106e051c24481c709fe1af41ab89190af20dac0df84331986042430982c2837f0b2430586130c7616743c689e3142a06fc66242c9882218e47f642c1838e000414e82c105910b9e29481d30a790b8e19581b685c3180c92e904685932a6427f858b082224641a185bd07620fda160c1c700020a742c582c0858707145568b4485831b9448c8cf30d7a04f40b181ad03b6411c6d28026853b071c00084ff04a20b0431784cd03da37dc14e90250586236401787888587149492e853503a63ce40c991648583071c12882c109fe162c0f68d33204a001c3c441c18382285a160c1c7099909467a18432844316f427f86590cca0424277810d0b620cda0e3c62b1e36068209dc13b1a3905de5998d84827743746f041198c6213da062c14901ae068a060c7b90aea2b6a024cc6b18d2305c636404386b2255200bc4f3001b100410a4001801a000431a8017009212e408980430f6e00bc0cf8dab1466031429e8037023101260008635027600dc02480010182168490d8b0f0b5a0b848fa40c18276000431a8037009204ec006840f018104ee00b800d033204ea0adc9d10586265209dc0490b4200040c191f50932486c2d58007180d022e26f84bf09ba411c1ab844a8093012400bc00124d600340cd8001011604ec5138637000e056c00b8613168a05dc2d6898e82b7289c003863508da3d7412886130c6e427c5a281770f162bc4421899482770004045800d144e184c00386350276005c2478b448277103c270841b09960b8a045c0010c6e136c2d58613000e1af40e38b451e2a005e2448001001a129460a84df0275000600b8001001a022c75a819902d9022e006808b0332005a045c001001a05b4160862b0c8218fc3bd815f091215e42c2867d16321f9c04587fb012b13d441f408b8b6a4b8c3d787b10dde19e48cd85ed139d005e00085a1001a025469c898711a2005c0ad84b900861f2412d8e0f1446022c0cfc7c9022641248da835d11ba2bbc0f5855f1cb9056e00b846d002e000400680951a7223444c385a104b6383c511815b01170a9c03a85ab07fa022c68c8221115642740e485791ba5056e000800d012a34e44c38a230b56383c12d8a050b4213840ad90491b7e1024748875882b70d2c1ac877513f1005e0068001012a005c31884b90226010c6d681810771046695f854c818b044c2bf40178002003404a8d3911a2261c00b80c507f2103c153807502322ccc53489f88233145c207808b054a0e9483a40c5801a000404a8d39002e030415382551a7223442f085790e8e1acc502899f143a3a8c39a875e8183095427087bf07b9005e4c385a104b6383c51185ab0b16005c1fc8b2f0699005e4c38a230b5616842c5819f11a216847ea801706862ccc4fc9077069629fc34787010d8612248568d9b162d02562d0816d058218ac75a86410c7e1dec0af85850cfa2c642d590df0f5a05b4229830524ca1f9a000c00d03360002042c99f11a23c244fc4049833a0032000c00d033a000200bc085003601246764001802e003410980f905922f344c3809501160304000409589c20252060c8d100ea27aa04ac0692045018613880c4802f0b2400687a902b60e5c07c8bcd140a261c24280950116000400b80c10a1a14541bb8ef909ea0b9c0308c7a802f0ddc2658069002e3b6408c821b10a23b4a242c0f9179a138420783dd06ee132c03483eb1de63bb41bf8e14872f) (q (ReplayFast.packedGroup 6 0x1d1a04fc747064e16dc21c904f1409012e025826f00021b9401d809f015605b42e8858a815718c413786e503a6161449080ab25f1027e000804b04de074c01d809f0c5e07ac02b80ab8556081418d409f80960004372858b0c561904000804b0dca162c1738529003a00ec04f8d171bce10ec3eb806704421fea04fc00100961b94173826f03a614a4010801d24aa03f42c5862b098e29fc7fe82e30d45012e06a862f009600ec00080ab0226027c96c87e9018a10446d682a7067e05de41e854c818b18bc96c81130a4a067c1a990390b8637c40f28a7f0189027e01d80ab009612ec1a382a70fd2060c20084b51666122406a85250c5e00040bb904903b6027c21282b2813f3bc404f802682ef16a45998177236a33f40ed836105670db43b18d0b14ae13b415941778a6a00bc6b88176868f03542928001007602ac02584bb03061fa41a3904903ca10941b68349073e056c8488746868f1494000926d0c5e0d54778831b08c90cfe62a83158fda27e20adc15b141d0b061aa8027021e02dc2a640ab85820354317833f25b200ec16587e90a4a012c1ae82a7082202ac00f83150af246d46df802a862b060c2d48401068e0c541a7925086bb00ec06a862f067e4b6416582c10a4a012c000835d236a05c46df836b06cf043c5ee435d8fd2060c2008b330af21d1c2d185b31bae35c455291f4868f49d450283c713f10cfe16080d50fd61312160c0d50a4a012c01d800105c249746f387e9030610041608a99054e10442d482cb1bde37b479c876314ae434a165c7e9068e124c50242c180020354292804b05c2497416585370af2122401d8de70fd2060c20082c1054e16a418a8d71064e3fe218ac1830802306c50281fd0c1e267a165c52506ae111c02e42c19bce00ec3f48fdf064e1d1c28185a30b661662095d2bd14390356025803b000204ac06a863102264b9c0c086070c0209c41368df114ae0c543f4858b1666060c0d68537059610040ed813509120b0415383390b52342c2768726862b4b9c1368113195a12ec8a7903923f10356000803b009604ac18a932b098a162c1a180d5067d060e0c18a22867f1c041f38327176d0cde3868e24862b18ac18a8640865f40e429e43158076012c315825685930d344a842c384b22fba157c13d17a9062e0c58fec84af04f40f782af055206fe136831a826b0d541ae833682570b846f3858b038e24640138cf31b4a043c8a682b120da0b2a05fc44b06ae33ca025c04b00761fac0b6404b80761f5c025805380a62c6420087e7026a0852030c7d700a6100410f87fa809700ec3f38b190fae10040b686730ff61f8c10f403b800200ec0af85db0b06012c0e9826f05ce324c3ad8a7f1b6e068493983d715de4954329932b098a195a025c0010076491c03085db0b06491c0f7831504a6057c2058081167a01941f987bf013a42e464985350a62012c08c87bc809713142b9403b800206fc09580bf04ae04ac01d81bf00020b0c3f5804b2092044c29287eb059210941b6834907da1f82164c1db00c2209a025c2c903b6012c8fd894885931abc3f5863106c210941b687e1059214d454042c9a4e647e2161c1bf01f2095c29287eb025600ec00084cf054241240ed8033084a0db484283ed06910a86267847f0c62000410090ab0132195c0ed85350f46009c67e836d187e0a8424142a38f6a136c2da8f5c84af04ac0df8001017e04ac01d800103de06847b58061813a042a019d201004e00cc8a68060838b180c2fe8527058100fe0ed8081062a00fa095c03b037e000409581a10bae044c090812b0a4a49b412b8355038a28cc0134257825614943f5904900630794212803083cb149429b811324da48044138aef10be156c328800904520f820e2c52524da15043188455051a0d5446e802710be109c63e90810b22419c1db868106de1aa42a5871706660d9a095c12b0d5e439c040858b0dca05c490092e6825704ac2c5816f899e05c4519836a825718c487680a70102019c024852904de0b9c08192bb1d960abc058846882070f341eb8653016200a2024c08103de046401387c106aa0ebc1b48218807706fc000803b009202fe68b82e6809300ec02487eb0a4a18bc0df932b098a068405585c3017e412481c9083009206fc3f584c500764cac69540bf8c5e0ce419d854d013214d48b882a3054200a419f409988220262055c0ab197237c405b88ff209102ae20880010156076c04cc02f0c723bcc04c8f6c8157009c1b0810f2072412201dc0490a4a18bc3f581bf00024cac26280bf020600ec0e9826f05ce29fc32b86a2807700040248525037e1fac99584c5017e040c6f8926d0c5e1504013832f02e20d542bc83df207204ac82d87c30076088c04e832c807713fc262932b015600ec6618109038a380460385a3142500ee01d8ef8815713fc21983bb00773d3c7f98fa71f2200ec05581e4825706fc02480bf0fd6131400085252656040c6f8926d004e0d540b883df207215e4150855f1b7e195c27f8d81082605bc0958cc30c26227c700867b119105be27f8433025739c47f983792005040e292862f021e2f7406acdbf14fe412205fc7eb098a4cac292800124da18bc033865701aa480446980be81ab07040b8857909fe094406a83911ce20e2c12b40bf8fd613149958525000249b40338657255e) (ReplayFast.packedGroup 6 0x5b42ed8397007601240cd903d22fe0ddc26580538cae364c015404b9c0a0aa2024cd3f054616f4332403ba2fe05b42ed84e10186194c1bb84cb054616f46fd403180020064018816d0b1600dc9238253081a1efc59e81b707ea00ec01fc04b0f4a201201dc52f0a6a49cc66e8cf9099500c600c815f00621e442de819b0ff61f9c58c83650b6a34d2018c0310ff600643bd867d082a1f9c1b28621106a2e040af8b1901f218ac32084890af200042da803906960d3c173884109c233d452b803b039214c401f8bd3060a42840f78dcd1dbe168c12e8565133500fe3fd8101012a2f0a01dc53d0a3a06041d085bd0cde083c7cc8fa31e923bbc16d8238807316d420a83650c4207a488c8dc70e661cb427c84050d3e1ab48268739073a02bc93292d108c500c600c877b0c5619040af8001014e00c417381ef0ef200ec01f91d9007100fe173853d23f21814043801b11e100ee315864102be1dec2708653007e420405840318ef618ac320815f040200c468b81ef0ef200e60588e8e80631dec2708653020602c495d87788033012401c8197007600e4024909500320c54000803102260ac429c81db00ba0a9c0b88127011100c600c80530b06018c8d48019000200e401d8049032e425418a806105ce1494018406380a6160c01d80390092425400c80010a6a065c18a85df00c30a9c02ec7e904f6056a029c039003221ba024c00100921b9400c816d0bb600ec318903d00a6149429b805d082215642cb90c30176179c150405d8cd205ba029c049000240f4372801902da176c01d8397053a133c519802702e20172024c001003200ec01c80370b16149402482e72352076c8ec8099082215640298597099e430c013836d0159014e00080390076006401b80492352076c04c91d905ce162c29284e700c6037c013836d0432014c42f86311cb60fb4795405388222fda024c019007200dc2c58525007614d41008049005e104431c8597218602ec07d8d170541012627488d9099e11fc8d84019807618c431f803b21ce161401d867302be006402987d68033000400c8585007200ec05380610a6200ec00082e703de046401c80a700c2076c01384250ce61a348ec816702be43b402484110c6205a42ac859700ee1da41b484251646086203bc321051a0aa419684710446023410b8e3500ee06c419b40779dce08f47a2406185ce14f48fc807d0389006601c803b0ce6057c000853500321f5c33e85df108209ec41f4019807614d401c86730002029c00c8d171256029c29a80192156345c10087d100c206148fc40618ca6083c6674019814e13a400c403b813a149400080770a6e0d2c8da81db0dca00ec04f80c50fd218bc0308039059636fc06a82a701fe26dc32f831481ff131448c846502620c6a06acfd5098a195c16040778076027c3f4809d00c200e4000858300ee0354153841101de0c542628c5481df0b9c27380e500c50356000809d0b0601dc01c8099810613a40978d6680ef00ec04f87e9013a160c0c18401059601840908001007205a4108834b0a6a29fc06a82a7082216a42cb80ef1bda026473480e5197201dc19e876303c6426a077c7ab0989035629a85830bbd027e3f5809d80c200ec0008039013a1b94055809f01aa04ac062834306ca00dc3f482a707f6060c208857d1ffd03562748d59026902ae29f853703b606a204fd17f013b00e4437862b0c820004030809f013a00ec17381ef0c5606fc0c3409f800200e4030815f0c5600ec29a8921030e180410e82590461027601c886f00c202743158641027a199c154409d82be018401d80010a6a24843414061807605b431591f300761f5c0b6815f163218ac3fd87e700c2190c24484f30b3e1ecc36692451082030c263406180761f9c0b6815f163218ac3fd800100720d9403080ff24ba019c04e8c050a6a0d5c2a5892124023b7a04ec2e70c56139c03181230f89012e173809d045500ee01c8197007200ec00080370096027c0558411098a01a406a91b503b600aa06ac0390076027c00080ab006e15e40e0932b04a21f2c3c440ab89b24cac262808100ce3eba04fc039032e00e401d8001006e07040f684cd04a213fc04f84110f12406420084da813f139c92a80ee809700e401d80010096065c99584c5006e0e5c2c5903d0cae419402ec4110055012e01b858b0dca0e5c48c9059032e133201dc00100721fac0af819721da136426387ab0412019c2de803b0cca04242da810c80771fcc3d54039809600e401d85831a1900ee01d804b02be05b401c81130c6206040008dad00ba0b9c29e92e704e248ec12b903880bb00ec025815f0fd200e40b68dad062a127c095861b0226017400e8025104e056c18284f115410176089863125ce04d413682af02ed00e601d804b02be03143f482cb00ba0c5401c862f2176160c292834b09e618743768ab1223100e6025815f00ba00ec16580c502560c5401c87e880bb00ec025815f02da000404f87c9217614940e981db06ae0b84679805c813f00ec025815f02561fa4000809f0042074c92a908b015503168fa8a04813f000401d804b02be0b2c0b687e90d66027c48c8fd5054e0fec06a81db004e07bc06240d5825605b40d680ab021e422a04fc04b02be00ec09582cb0af2027a062c16d021e0aa4101815a815700bc50284f30872))) (q (ReplayFast.packedGroup 6 0x400c879903ae07540e28226803300cc00c858323fe00cc0008265003242ec61282e5050d006600c8001006600c401d90f507521e64132803f214e0c6c529403b806600040188019007e096c35087eb0076010416984d5000e383a020c0330a4a00041328031007630941728536807700ec000803304ca00c42f881eb0fd61a8400c803f04b6156c02085ff0ca2195c73f83770aba112a020c00104ca00cc01885f103d600fc00c862f184a37cc05c86c1063609946b682ac80770064000803304ca00c42f881eb0fd61a8401f825b0912132c7918ee30d4e10f438f876323ce13542bc8e0f0c260102019c03b000200cc87a879904ca43c406e86e90c563c8c00c8049093a0b1c0e840498f3243d413290f101ba1ba40038611018e3c8c31d878d0e5e239c1638fe08077000401990f50f32099487880dd0dd218ac01b8001006643d43cc826521e20374374862b003200fc0294033800200fc0248031018e000c019803b0c16001c30985b9009618ec3c6872f24fa1c6a025c1330e46301a01dc0330002000c01f8049007604b40224033800200cc01881d504ca03ac3e285f51a7e012a029c58b04b6383c5118b2f10d5012e00180eb034d010631d878f0c16342402087a0809300c4000803303ba075401d803f0096014c06c889315c20d542c58695000200cc0ea8031007e00ec02580490006184c00380c704ca4cac31d878d0f2a1cbc36686710ad616ec29189f50b4e164a029c00304ca1f1c2fa9053034d0126000803b006200cc0ea81dd0096000c063803f00a603644498ae106aa162c024876110e101269668695025a21cc99588830092169c5234053818e09943e385f520a621c2025c26501d613946ac87c4808b33bc02240499912320c6388bc70b9501164f589f9140a261c20a8f8e807f07643cc403b800200c4315803b04ca1f1c09c8798807718ac1328e0721e21f140ea879880671e640004031a1e2000200cc003000300640188199007e00ec0008019006200cc02280530b0600c400c803f097200040198d39007601140898053009205dc18a8579054e056c0c1804b1ae246a42528419018e40e2029c1130972149429681770a6d012e1fe85a9003200c469c80330af20124599827d1bad01260f0826f0385011608984b90a4a18bc69c823f24da067c0e990390b863bc4044403f803200c469c803300760004062803f0f92160c0e981db08d6022c15383150fde1cb43a390c70bca056a01fc019006234e401980c50076060c01f8315082a12342928001008a46d429b81db00920a9c67e836103561d8c52b4049803200c469c80330a4a000429b834b0c3a18bc0b888dd06d6043c0ad82ad09ea4854182852a808b00640188d390066031401d8183007e0c5420a848d0af20114153834f035649d46b84045808a006401d864704da41546124045803200c469c8033018a00ec0c1803f062a10542468a5703560a9c01880191a7200cc062803b007e0c5424685250c5e0004270926d00ca012432b836720ea011474880ac8093143c32988b502b50116292862f11ba0eb4160403f803200c401985250c5e000492e808b004a074c13781eb00ae09cc18d82aa80770064018803b0972044c3db8045146637c42a6832e807700640188d39006604ac00080c506ca188401d8315091a105401f8579000e02ac468899f069603446cd872d0e72118c08081ad03921b744e4804919e900fe00c80311a7200cc062803b007e0c52024c48d09c20a9c0ad834f0db100fe2468019006234e4019812b0c421d1c75187650d8a42f40ad40398afa123401c403b803200c469c803309be0a9409580c506ca056c27a8d3f0a960fc432c403380320674018c01900763ad40b6819b003200ec75a8001006200fc8da81db02da176c81e86e50a4a1af402480f9006610941b681cb00960fd4842404b81f23ad4747805d0756001c5e6403f8076006475a816d033600c400c803b1d6a160c2bc816d0002149435e803f01f2012c02982e72352076c8ec8033084a0db410c805d07da421202ec0f91d6a05b42448e8f075605fc04d8bcc80a72ccc2bc816d069614d40178a2313d62f3438985a90d1e1a2c36189f9086a17a420b8e1b1979012e07c816d09c202043298067075605fc5e68557182900fe11f8c970d7e2ffc29a80f500420e9a01dc019007645fc0b6819b003200ec8bf8031000246d40ed816d09b240f40248377099600fc02940498a4a14dc69f866911fa49ec024403b806200642c2816d033600c42c2816d0002006426c85830a4a18bc01d8377099600fc02e91a903b6476432b806100960cac04381b680c3160c8d491d90cae157c6c980ac80bb14d401792cd010900fe27080811802194a01dc16d09b2160c31784df1a7e071c2ff803b007e496c29a845103260ec4024c10b005100fe3009155041e0084478403b8c0218bc46c8359106e03d42f883e10166156c1148009055900c600c800100623ad40b6803b0dca40f42ed81ef072e04640e280270a6e109419c833b0336084c318803f0162194c3b484870a16120a01fc0290ca641c428a8f1c80773ad42c58037248e094c35e806902c613f420687bf167a06dc1f9803f04a616fc19082110a6a2b7464986531b6e419c6af918d080e135432c818f230a08d4127403180020064018903d22fe) (q (ReplayFast.packedGroup 6 0x1ad401d80030c7e18443228489219a0adc45c899901ba034c4c8403b814a000403e86450d6a18fc31384890c2203ec15d88bf139e27544e6803b1eb20d9420a888681f700044d488bb01df26bc06bc9a71eb20d94396873908be26aa069c4151eb204141b28886814f000457a884f02aa218a052c0a5014d02e60008d62814f066c03e40a59aca18fa050c00111f1020e041831d246637448ca829902521e9c18e8083246602848ca8e4681430c7403c808324663dec05280a11f5502960419233018e0c7403c82470532476c11d8f171e82268c44888bb0d020ca484c870b0d0a1ae43c381728143028411a829923b63c5c0d98f4081070c7491f817521c1016602c91a080f726644ea82b5135d01e603c8a8f236621d203cd2db03e501962d381f904c6029a02cc5b50b662862021cdbf0a7100d683480fc8053356431f4015856a2642008c8c31322032c40b400ba0a600262fe926d007a453432380090a72245c29b81c903b20d2c00591cb00220f4c8a785e109aa165c16985c906fa0e4c2a583f10e0a31e45eb89571aea2c7a005c06505a6403c1cf83c50cda0df42cb40098c8e002403c8647001245cc01e914d1abe17f41d982110a7a29fc8338403080e01640058231074a399401a83c507de00542cb8665031e01ea005c64722e6101c02c83b3042200441e982250b22165c26a80a5046a002c33283f307ea152c32c83331b12063c670400b8b5e171456885dd22ba2832004c5fd001208bc29e822b0022034a004c6510a6a0f8429a803d076608448e5804307c636fc1f3802909f6419c26885910cb20fa400483311b12002c20387210b2a07fa021c6510a6a0f641f5914f17ed00f6021808309d202e407d80ef1ace37f41aa80d7031200f404e815d0cea0fbc81a8259167200da01ec03d0bbd035e05c80fb01de359c1aa80d706d61d2c05c80fb01de359c1aa80d7020503ee07181e681df010c07f80ef01f616242ef40ef81de0dac05c8043010613a406b818902ba0c6c1f1802920c903fe27480370086020c12c80ff206903be05c8043010613a401183550a4e03bc520853d07d60d146df86530332191c2fa9109233e0f9c23e8cf10cb2190419340b98106042c05c804304b240d416a87908217010c0d24103808602742ef40b9808600dc2c4846b0349010e05c804301f714d43bf404389d2020c02181970ca617f430091fb02f60a1429e802101f6062205cc4e91a02065c27491d9020640d41298653095e17d42fe82d30cca034c31f83eb0ada02e2081c08309d2088c07fc2d50ca503b62d485768187187c186924e8083035406e82bb0006273a015c0ed008200ac5e48b270b120fcc142800304ce099418c918b009b073c061804c805701040c88cdd005503b6020819119ba00bc015cdbf03ba00ac29a80ec81eb099c5c5404199ba01040178dbf032203d40288535005503d666e8041005e36fc07640419a4e0102076c3f30ae501064cf81911666146c2718cdd01fe0d2c85d810300822f34426819d1ae203b4068834f127103b661e8ba710a501060c880f519ba064428d80ff02060d2c85d804109c616bc1a7893918be0c0407687370ece37841ba838d18c6147c30d854e820731ec1a78c5081ff010428d84e30322040c07f8c7b12b203440768737086e10d43a484a70826229c67f819d0ced040e6b8876b01620c040ce81fb101203e45e68535111503fe0c880410a36138c07f80f501a2234207fc0ed0e6e054c07ac0010d6e2de40ce815481db072436982810002097c4da4041808233740c8851b09c603b42ea80f524e620f4118899f13f2234444b8d2081eb0fcc056806901e7067404c40ed8a7e29fc59340df89e61c9467240dd93260adc40c40d5800226a2062ca050572264a019c033180a0dc41f28023023609a2061c39507063f3a05dc581028902e601687b481671a4c51c40b1908a48dc48040af832e2322055c5ab1e1102a620f84b30c522d7445686f2814f0c3416e4097812e38a41ca837b1c4d027e4da8c35133d02760ed81d3004d026e0ec8099800221d204acac11576018c55e408d8d32292a045c1b90e9902264c982b51351021618682828103276c18489c880fb000444a407780020012037c3f323f9019e20a848d0355018e245806189e6351c672405d883e0d5c1af8e8880b70fac1f28c0507b1015e23984792125014e22c8f0f08ae3c32026ce4106f63912025c97b139e092450140498c8e0c64014839f0622090c33640418b1234a201fc971057625d201dc9a3020a273a019d31506e100c61ac853e80330c041a6400787ea0b5a000c019006200cc2fe80010b061dc2000c00104ca006431880330f3217f4143804d0062191c01d80670ca207540208049000647cc01f825b09aa383c00382d301720374076836d22120cd429a8219237e152c02d820b09a208cc037828d06360c44192818d0e060c4a024c6a7096203ca020c001003200c4019863104ca0a1c3cc804d0c8e00ec8f98067008211fc5f340418002006401986470076000c79181a68077000c18d8d06806700c400c80010a4a089c3cc40318032000433f8001007e006487880310c8e082c0018799009a019c019815f03aa1944054803715961a9c07984b1034d00ce12d85bd09a213543328033064a0c448c1884a8067191c6158a668063) (ReplayFast.packedGroup 6 0x190c20a848b0bee05f429b872f1a6d039e073881902064b6c40f80a9102e2074076c48b002d039e68f81028153040c40e814701ce20642598d611b322054208824b014216a46f78ded01521fd407688130006203496d830100d6207a073c81d028e040c279814b0c4e207c00b80e71041052e081881d0296028405c8dda8297051c40e840102722082054c4b3015103a6001880c81532a1407480a8828f040c40e84931032358440a84891b3202842d4824b25b6207c30d81af01eb13c440d40e7814220742c480b90c8617dc7f885370f5a1ecc1a5872f0d9a039c6998815092646f2073c81d102e10548a040b98142000400980f501ce130405c40f58026039c26081bd034d039e27980130b1212240be872f01ce07a41a592ee81cf12244d388651399004e2c484890006433c279861d002626641b280d3098218fc4c885f714a24462009c01301a7162406940138c1e187427990cf0b121224260863f0bb617dc0be85370e5e0d2c85689f312f20bfc00989f4814300d44ce80e7119e0c0407a8a150c1e00040c489b314460adc41190e71406028478d85f50f0a051c0a5873c828f00d44ce8189144600044d982b7104603d450a90e70926280a050d0e7140603d450a80a1018e353c4fb40e7806a267400089b3028e00d44ce81970305028600089b301ce058c0508a2309ce05720b3c0a11445058e01a816d119e039c00089b30ce600d44ce825f0602039c3078a03056e208c2608f1b25b617e450d8a0d0eba10740a58623143d05760738035133a0adc992882281cf00d4073816c829736d450f40a1806a02820a3c2b71045039e0738a0313ee03d450a8035133a051c46780d11a9d051e4fb80e71406105407a8035133a183c50a861d031e33ac4f487b3024e339450f8dbb138e1a3c130858d0be5039e87380d9904600040b189b2806b00044d9800313b2051c07a8a150296288c0b389c721b227dc87080d901ce099c323800313b2057400089b30f8200d42a282d91405059e07a8a150006276400089b3060e098c0b780c701d627dc306817513d211740b34175893e45b41a7919c806b00d4825416f8296288c14582870bf63c6c4fb860d000226cc131800313b20c1c13c904102cf26146e58a1e82bb000c4ec80011366052c511815d01e20a1c15d86070eda208a0aec0f5142a000c4ec89f70c1a127c0ae882321c63c844e382f102ce03d44f48a150a4207644c2416782ba4b84411415d8006059a0a5c16f0006276207ac15d000227644d980f5057a288a0a3c2bb104503d600089b302ba27641858147141a271c75a8a031556052c0ba80f51339063e1a7865e831b15f460b418980021bda0c3c0011c9d06160008e10830700042e34181800236e20bfc0a1166905ee17b8ed682ef16943f841738b4622ba0a3ca0d02e6233c0a7800113663ad40a38a0282eb00040ae85c682e70664411815d02cf276415d816682df0004816415d82ba3a0a0b6c0a1144505760ae8167800226ca0aec2b702b9058e15d82b713b20576001899c816b091c2d480b482b725a42ed8589142d055629a8add0eb50246048903b1925054e0008968829b00044d687e5132d051e1868aaa828b16ac65a41398b66037a09bc3f1015904d62c480c8826709e404c40f7829a14e203bc00300ed03ce29a83db013900ae2db899a805304cc07980290a2e1454286802b0bba03dc0ec825481ef04cc07b8098805300a4099c003033a03dc04f4029881a03cc07b809b01e600a407b8037234e36fc29a865317ee0fac8074029826614642ec8515005206741f790ee826704cc28892208267103401585d881ef162407b85190c8903de2c48b3901ee488401540f78b1203da079c0f30dc616243ce40f382060674079887d0002425c8c58319081a04cc0a383111d1d04ce0798103033a000484b8319026a04cc28d413581e6040c0ce887d212e066436584e109be1434142828b0e86181c2fd8137074e12040224133a0e6194a098c5270a7903ce0798102825f000c00092328257186c0094123943a0d9450241198b120262089c63f0131043e00089b482170484081c07d0006027a07fd2651d5a2eaa077c001134d029e0538003013e034e31f85f70bea00a4064906d0c89029e01481a4814b0004451403b8916183439e4029800200ec069802910c6337c32286b50c7e189c42b848910aa17dc308885d06ca294488c84f510b100a601d80a501a600a4404863f0bee14dc1a586271006337c3ff83650c221ad43fe86450912446427a8800805300ec07780a719be1ad431f8627005221fc43c88770c1a105407f882b060622046d4828f06c503fe07f80a68053029c270802881df03bc053c03b00fa000c05340ef81de03fe31f85f70bea189c3228cdf0076336c29c91d901ba194c1a185130a160d4407ec4f5103503be069803b01de20e466f86450d6a18fc313882f091220b4308883306ca0d3c88c84f5106103be07780d30076183441286b5102d03be2d6830301a600ec34786c3104a337c35a88190fde205a069c63500fa000c31a80a7007700ec66f80d3013f000457a809e81a700ec66f800300f900ee07780d3000200ec57a89b48077000c01d40ef81a600ec15b82bf0006267a069c0a50002034c45d86b501a643343228489000203bc4d440fb819a032c55d40d3814a)))) (q (q (ReplayFast.packedGroup 6 0x15e430885f70bf214f40e4809500c6025c05685a307862f145ba40ad9b9a1a2c75b4097803204d432085fb21da0c0404b80ad060a03fc5c9819b121d02b6196822305d1025e17988d50336270204ac5b50e661cb439b86ad0cf24134369913d24ca17bc1828281065a19347d840258046347c87689a8804719042fb80190b6a008c6df853c80474b6c68f90ed004a008a031c48d1759017e15b8092804b0fcc1f480ac8047008c01290071fee0de473a4025804a3fa41c18e58804b0dd41c78e6280470dc41f280250046017c08f82971e4a3cd41c38f2e804b0dc401281f480334b6c00c8a110c8a4b6c2c48a1b1a3e4b6c4ff84010c8a4b6c2c4849300b2037a030cfa10821006632080190bea34fa00cc01925b619142c48a1a80334b6c00c85a913ca253432040198336006400892db1a3e27cc4ff80610602232a030c48d1b3d006600192db1331004632085fb25b6031c14380110032025c04a8b051a4e01840cd89970ac6018a030c0110c8217ec063828725b6025c04a8b050032123424a8d27033a265c2b18060812b025c04a819700224b6c82b89f2812b025c00886410bf6031c14385f525b61254832809700224b6c04a8c37019e21fa04ac097002219042fd80c7050e4b6c24a819b0032025415b888d031e22a204bc6450b12004496d80c70c8217e44a1875d0bf60a1c04b899716362bdc59692e91335025e06386410bf2004496d89431a3e04343ae8b5d0032025404b80af0196228445988a910fe4ba445840af92b624dc4a9896510060ffc20e80fc812f19042fc80c70eba250c5ae801125b6025c4ad893712a625949748962812f0c0430780c70c8217e400892db1286347c086875d0032025c62e8cb7083a418c66640978c8217e4063875d00224b6c1df801125b6031c32085f91286347c086844f0eba025432285790c2243b48d68305061a0cb41238a7f1a6224a40a480210036008c6f48bb907fe270200cc0110c8217ec06382870bf24b6c68f8b110c1e00646358b5d12861d744a58c99188604341808d2719460ffc0b740198c8217ec06382871a3e4b6c0088b1101a2033c4a58197113100466938d1f25b6031c32085f90c8a17ec14380af002227b42278c0512861d74208853514fe264c13f8096802302bc32085fb018e0a1c322801902d20334008819d13e204d42c480a0819b006406386410bf21d744a185fb050e18443228589014216d409a899713c6281c30783010b521b8200cc0cd015e19042fd80c7050e19142bc86110bf2347c46189430eba232445c88c10032349c05040cd815e025432085fb018e0a1c2fc8b5d032e264415b8816815f02bc07d819b0c8217ec06382871172033407640fb815e033c076c19d012502be68f80af01da19042fd80c7050e264a076c0cf01a202bc68f88c5032e024a057c0ed01a2033c0498151015d03b632085fb018e0a1c4cb84f30916105404a86410c224b6c87680ed07961182076c10115420a6c0f98d52812b347c8768d27012a05e40b680fb01a22424488810901da242a084d0ed02da025407d80d1019e06743fc40fb82da042487680fb120d05b60bc81091a4e347c876819b02da2db45bb813513e105b60cd8d27032e05e404a8d1f21da033c42b816d10b505e6084809525b643b45b980d1019e24340cb885c821302543078d27018e19042fc92db1a3e43b45ae89430eba04245bf890d16ca2e6c5c88b89060216a41ff859a821319042fc80c721da1d744a18b5d012a349c30886451a3e26b43078179170624445b48109171a0c0420e9063173905e62bc8019026a2d7a00cc5b50c1e16a41ff86cf003242da04acd270c8217ec06382870c8a15e430885f925b6347c8768ac3158e16d404a89430eba265c55c8cc310d9025606380fb012905d609a819d132d05be2d490da82db033c87680ed032e218204ac6410bf60a1c96d86451a3e43b44768ac30336162456385b5012903ee32085fb018e0a1c96d8d1f21da03ec0b6880d15762af4561819d02a2265a0b6d0ed0c8217ec063828701f6191496d8d1f01a22db45b98855033a058e4f88589026a2dda0aec001135905664bb82491395052e30793271e36318496d890b0bf216245c88301178a2e545b181591b7a16ac2d48a4515322d8a0a3c4f30a0e339209ac493002d03f624b86c881eb13c433140e78e960f02054c3f909da2f42049c0930152203417980e70c8e2042054c0930152000c40982fd05e21fd441d881081cf024c05483010f221fd2049c10301ce205405484e10126206407a8585103e016c1b280a909c201a48cb40f5a5ca206405480290142207c1a183650afa16d42de900c81cf02a401480a1012620640738067102d039e0548029014216a430e83fd01fa06bc40f80e18c4e161486a4093815200a405080e7083e12c40498c9717fe20541ab83fd0b5203d4412862919be15e42c2852f103e3a242da861b01c2204485b830d09da0b1440740f58c6a040a073c103102e183405480290142039c0548cdf0b0a207c01480a101ea0fe41fe881509c237fc276861b06b503d60548cdf0b0a207c2bc80290d9e0282073c5a3104102a609a881d020602a42008585103e039c2bc8489104205e43be86cd01ea140a054c0a90192040a09ac0a9020604d405040e78152205c081881d01ce02846cc85891032) (q (ReplayFast.packedGroup 6 0x2c04586819500ce16ac579800b145d01ce503807321ce034c076801b25ca32540a88cb681db01cc50390e725ca27ec09a8a0881a7439c06e8c6700364b9463c813518e901ce0498055801a010607681d900aa03b4069804100e6018465f40738082006c01a404181da07645ab80ed0002000c03980f3008227ba079c5a913c101ce2bc857d18522822020c60d01921a2c3d680ed01e601040398c4b16c2475c5f940738c1a0ff41a78caf2136091c0398cd481e7034c50740ed8006000407680d30192283c4be8035135627442d5861f06160aec04980df13de18346e685b3141503b6069801b141d034e001800115f1032606489d105fa231a064c003118e0c044ca40a3a3d601f2002c003000200144ed401f8002000c4ed801f0b15026e5f685b317d5024614a87ce810f03b44cb406f840a074c92d40638032336c01740618032336a028c2bb1399007e00283210131001601489b5000a1d2c50788d10616285c27882df00c2272495b90d90145001666d83210036000400289db003e183400d8037000200140968a1d144226d45988986803f000400281f3003606044fc801b0002001450e861b006e04b47ea801f00de4b7418c918b021637346ea8d8b0a8e372200fc00104ce2e2c00d803701d601b444e842300a2429418e80628037006c2c4802909fe0244322401b813616240698c61010e000c31f85f70a6e03dc00f83610816162404d80d30c7e17d42fb80f7010e000c00f8c610a6e0d84832834b0dc607246ec815f219e0dc407e8011091200a4084810100360d4412f8e7d059102e600680928137026c0438254812312ec048409b8b124ae2048c4b30191007e00f9111123205c4383408780321e7400c853903b2002401485bf000205340898645017218a400d89cf056a0422030ca1d06e6285a00dc0290b7e04144cb40198b12002404d8019021a006a017c0090131006e0048118803300bc00c85890012026408789db19aa3ddc84b824703ee09144e4401980321624004809901ce49ca00cc589001245ec04c40098002176c2c4801b0032002407f4019a48e00643a5865300c22cf400d853101220b9c2c185890052000c14f840b219613ac17086090c660f9407d820d0e11006e0308b3d01220b9c1fc874b0b12160c00c80290006056c3ad853d0c0617f430286530e560f5404384eb005e006c2278a1d041e0584244861b05d60c145738a0e81231d2c29a92250eb5018600c85830ba636dc3a58029248e0fd418f8cf507e606840aa80610ae604f40a540619b7e453c3ad40198bb61d2c0308253045a002439585dd07e6094c2ed822d0012194c1e7874b00320584649924701e643fa00cc2530bb608b4004872b0bba00a409883f5192614d43a58091229e0064923831f04ea0bbc985814b83160e6482f41318b06176a07fc253006e20148a94055877a03fc2b08054821b244c69d40fd9b7e03f2085c47708dd042601485bf135202e44d641058172264a080c02913e216fc05c89ec81ff0d5c09840fd94fe14fa07dc421059d02fe17080bf089903e654791b281db100482140e9a1ce03a206fcf1b01d6350206ec4c10021036600089aa81af12f400840cf80020ae44d540cd91120adc5b740cb96c20adc43d40c58c5a45c205dc80b133d02be0008ea0815b031406a40a787fe04e2052c60d0c9d01d657e890100ea28e204fc5f50bfa0b4c34e802d0ade1ed433240978b461a2a020c1d91f3d008e006880c8027439c049400d801a0adc04f810b0242266c00980d900461d5c33c818d0149004e08580970022027c28081210b12004c0648aaf0081027e00682b70216027c052d2e51331027e00682b70216265c75a8993012e004425e8991082a1224312810506ca118c39d872f1eb2066c45c400d801a027c00092e5135d003609080ad013e029c05d8eb5015e0004052800d0912035c4d440bb897a004405240af8002029c04b819b1175029e04f8121014e162404f80ad0242025c00684890c3600044d680d90b6a0c3c4d5409f8242027a056c0011311025e00081211ac50256339810280d719cc84a810280c74cbc21782ec80c3094c0dd405180360144880816080bf30b401e92808073058485440338cae0edc22d854a804b188431289ae804712b4221401987e60f9459e40118c8a1624001800d21da262468f8011001a264a008c0a10032003400881751019004600c801125b6347c876812101ba04840828365093600cc7948f971dd90036322858901420034012805e801b43b468f864100220064011802525b6301400685f51a7e066c13c80f913520d94776849b01250036012801921da003409a89ac801b347c00c90ed10ae2df4256800d09e22dea012c0230696183c00c80110c8217e43228d1f21da00940ce819700c20c0401c8bc5029604d403585a916bd00e601c8b7d16da100424f87d8807300e40b14061921204d44854025804629fc3228023032e347c96d8c050a6a06742df86410bea43b4012865300c207cc56e80bb04620a4c195804c804b191468f80190b6a183c13c85790c82184451380ad0b5625fc09a897a80470064011860f21da009409a8063012e00642da86450af2190430890ed012a02b204bc2ff0f2e066c52240958b7e16ac2148d5909c22912031d0ed0c820044011801906ca16d42df860f0c8a) (ReplayFast.packedGroup 6 0x226c1ab835f0ca219cc25a802b0d7e469400c81b10822107c77a8ef307023bac01c80770a9900e604a84b5005614e44af908a805719cc00f802b00e2040a015c673003e00ac29a8042805719cc00c80390056412201cc673003e4694082402b8a5e015c2bc80390ce6007c02080190d7e0004015810b027a162c16f862d00ba0462015c34b0ce6007c03686bf234a00640d885a90056265c3078301026a34c41238230805719cc00f806d0082139c35f91a5003206c4208802b01ee08c43078301016900ae05880750055015e339801f0082139c2bc86bf234a00640d8817502de41241a580d7019d00e633980192092007c27391a524e500ae08386fe8033007c04a802b003219cc01b91a500ae14d41a586bf1ec600e202bc01f11360252015c01f0ce600ac021c89b020500ae339802b096a040a015c01f12320d7c3398103005614cc0218149003e1afc48c835f0ce64694081802b022200dc48c834b113a027401c402780ae009a015c5390a52257c013401f8ce6040c015801f01b603141ab809d005636fc015801f018a14d4075841f0ce642547e3806520a248146c784b5013e1bd40dd81d9036e3834764839507063b1c1f28ec480cb19cc03280091f8e01aa032c673011d00ae33980650056025425a88d70a72006405b806b8052007c062834b00d603ac01c406580ca02de18b809480cb19cc032807d011f03ac04c4065805619cc08184b500ca3b441f8892280cb19cc0158103096a06740d88411083e023c2cb86f5016e0fd41f881ab00c902de06d84b50ce6107c0f8866107e601045f481ab20263d342699020811f19cc081801f14fe0312032d0011cde0e0c80e40398372076a00fc01f0057000414c401f800219cc22288d7003e112429b853d0ca2107c2c5862d039a02dc5f2401f889214dc29e84e70032007c010888f01d6040a010c0210071007e22490bb0a7a06ec27384e50a6e00640e480c7003e075404780cf033e147c015860f0dce060a00fc01f111d00ae067816301fa05a4015806483070a0412f80ec818303040e781a4826b07740be40e7826a16a408c4035820a16b42d48099006a039c07d407f838e265a02ac127006e191c02a87910082246c06c81e3039e06bc00181b100fe0bfc0ad860d093e13c4393407f83064d0403f899680ab03cc00080ed056a015407b41c7838e05fa0f3c00301ed0796000810c82a70544200815280ff13c41a7807e83c703ec0e7cce301ee04cc67180aa82ef16d405041078746033a06bc177020e073a051c0d70336000c05181e1017702ec0bc41e18986004206bc0d703ad077684e815083b7041407d80f7253205e206ec0dd014507662be80a083a313cc0e841d7833a040a0e8c4930a09073e2d18d7e80c7006c0314079800201e2034c2a500d1073631681cc80cb0bd403241cb803600da0e3c3ff030501d630780751a45034e069819e8077269c01d89ac805f006c01741c5898202e20e1c26104be044a016c4f1171d007e016801e813700b404d4005805a00120e0c02d11b506fe01687cc80eb00b403a40bb805a02ea02fc02d00bd043e016810e816700b40594123805a048a046c02d011906ee0168a1c810300b404041b9805a4aca0dbc02d112d01160168044818300b406041b5805a1c42058c02d016106ce01686ca825b00b409641b1805a18e20d7c02d0d8d04fe016813e811f00b404741ad805a383a0d5c02d0f6906a6016918a834b00b49a941a1805a4a020cfc02d25b9066601691e2832b00b46554193805a2e120c8c02d179d063e0168c9e831b00b458b418b805a30ca0c4c02d16d5060e0168afc830300b4623417d805a31620bcc02d11a105d6016893882e300b44b0416f805a25b20b6c02d11d505a60168ada82c700b4564415f805a2d6a0adc02d142d05560168a8a82a700b45594151805a2a9a0a5c02d14d904f60168cca826f00b45cb4135805a2ef2098c02d14b904660168bec822700b45a4410d805a292a085c02d1741042601689c8820b00b44f54101805a2a5207fc02d140903f60168a3881f700b44c340f7805a267a079c02d13b503b601689b481b300b44fc40d3805a002461640cf805a2882066c07302fd00b6000802c819741841918728818b12d43cf40af8986137c5e882a5026d02b604989ad0576274a03bc11108f643a2016c02d00ee128403b86350132032c0568491014102b603b84a1019618d4309802d0c761e2c82687930d5a1e34305802f005200dc0a980ad015e16dc2a89115052625c479e88ba815b02e429287c90b0642ec888885101ee4144021802705a606d406280ad1ae615c2062d11110a2009c0da85251c121bd43168467018a1c5423a854c819718d403b80990116253a064c4f10081022e0ce80b880cf1824849921125f609dc045876e8083019c4e88003008202ae0cb80b88147000c05c406780ce010406c82bb037a024c4f78f2121c618340ec80a280cf019c4ca40a392fa26fc7538a0a80e716cc4cd4067856a036202ac2670145010606c8041056a2744000806700aa283a033c0cf008301044ca405580ce004403984c300aa006c452406780ce004403984c3097a12dc55480d280cf004403984c3097a12dc06980cd00e6032403384150022122426184bd096e034c065800b00aa2004055883081a7010406488f7101a))) (q (ReplayFast.packedGroup 6 0xed469d90a480531614002402780423e5c3a2844c8043001432280050042137c00884e7034d0086002801b000a009c00884e709ca00a40108535058500a63018423084210fc04e853c804f00142bc84df0032004427f802913a600140088019139e010426f84e509de124c00d80050022104401390188053001400c804109be13fc06f84e70022379c272802b0062104412d802907f613c480c8fbb0926012a018c01b000900ae00284df01be00440a64029800a00442d08ab5000a004412d8159080205147dc849314e1009e1fd840117f500865f19167000a00440d1401f8c820012004d087000b00140048098801f18742498edc800b003c0de8004801f0014004807d21b204240408041000a006407f8e7902f100260eb800f000a0064004800100420104014801f031a063c0ca81930382183c17980c3004e16ac01e8100803f00a40028019008206640008baf0012003c00f860f05e600ac018813d026e0c343c08e790f5a05c401a868a8063124c018810b080204e40674031892600b200fc99702c6007c24992a480570084000800f036a00a402080090c1e00ac09e813702a216ac18685e28057070c307841d000a00640cc8baf092600c401580ce8063001400c808d02a604fa014c00500320084004811913820644200809b028d009e00280190362019407380290b520654013810a8053001400c81810312009e24980848043008437d80048043009c0078021005203da013c0d3019e003c07b800100120284307800500322ebc2d9872903320102010c009014200240d080050062003c02a802711b2008444788368063003c02a8009006e183c03f80cd006100de058868b0f5a001400c815b01fe2d1c0674031800a00640c68147132d00260138005109200240078037016200c2014c3010085009e0148009000a00642c58343004d00c6002801901ee03ec07f810502b606e430785ad022900be1b2929e8053003c01780290376001400c81cb01620104067819901ee03ec307812a805f001400c858b008a00c401783a1180a14ea022c0050032003c88883710b16009e013802f837607642c58005003205dc0918057201a0fa47ff4027800a3f54081400f800a003c0814005804e079c0308109000a0c040228178800b018c0ad80410c1e00bc34587ad0d121ac43cd84f1019e00142d9802f01ea197453b8a9c80c709e4045802680c30184081819d004d0186179860f005e0184000868b0f5a001409b861f061a34f40674061808a05e4307802f05e61e6c86380d916420102022c02704f202aa002c045004e0284004802f01b201840028109006e05e405d83c900810186050802901fe011407b80270142002407d82ff166600bc0ad932b0e7901160018027808a059c079806102f2036401380cf0c1a16cc03081b3012e1eb44a08067005e193c36a83091b9a17ac168814f0081009e06785b3008a018406c860d019e009c09680970eee00bc002868f0d8606b42e785cd07120e4c0f480fe80c3000402a81a9008a018413c80c10c1e00bc031818b02be187c6e685b3019d018e03082b501d9018603080550211018607980f7059a0c640d48045005e0184688807c80c306b412d8db10db50116017810f01e6036403180fb05f6018405286d500da0424002804480db47940674061839603cc03180fb05f60364306810f005e0614345875300c204240028761030e4cac942815a80c305ec020405f81224782017c05f00e2018413c802e80bf0104036800500be04c42d380ce80bf01c402f802902f200040ad82df01d9018603880f700c2033c2d380fa80bf00dc02f406d819e169c036807100ea01dc01780fa80ef0004030810d02aa04040a882d9029501d60018075019e169c038800900da0544080815501ee00dc0b692290002023203ac07100da033c2d3803700ea00240aa810102a206fc0b6804109e6000c07b80b3159e35442c786ba80eb01b406785a7004e04040a881bf029613cc43281e480db01b4014816680e301b4050406b83d21c6403540358b7e00f4032819b006901b62d180ce80d70d942be839a80cf00040894065827a16a40be405d8c8e441400092330621015e05083fd0209010e0e78178807300644e640278266338c07b400580aa009c0148005003209e405d801901b201040ad849f027500ae2d380ca804f028400080052676033c2d985a30206009c30f80ec804f001413c80b10c1e1ca40ce80c902b5001607b800301ee0014013812d035a096c0dd8267019e06840d585bd1b8a1e6c826869b1b41009e07b864704ce41ac37a40058c8e03dc133800515ca1f24292856920d1001600280f6803f265c200817e8033007c0158095096a226c1af80190a72257c3e040198086007c04a889b06ae0d7c03880410ca212d484a802b0ce61afc8d280190362104401c81d30a9a04440b080270fa23d2c80f84d3202100e60218039003e025444d835f212a00ac33986bf234a00640d8841120563b1c02b800310a2077c010816502f205ac7a54057835a096c7de4043803e0254038865111360064339841f0086015c0ec81bb0c5a3aac2b090d080af007c04a889b0a660d5c1af80710ca212d400c86730002107c0ec81bb0c5a019a021c01f012a226c1ab84b5003219cc20f809d03b204440dd836f0e9d00e600f809500e2) (q (ReplayFast.packedGroup 6 0x68a021c007029901060038078800b2e8c002403f800e096201ec007246500ee003831c8073347c00240378986001201ac4bb000900ce3228004805f189c002402d800e268a015c007139d008e00389cc8037001c4e54019800e275a008c00712e9003e2608004801b003c001801100160004013801b001a0ad40028007004e003c001801100160004011814d00322f441f8801d1746189c4d7836507ea40042db89b08047001c001800f0022002c0008027003614040d1401d8002022200dc0050982008400c80e50eda108c0348928801b003445c4011800a009c8738007000a003c0088003056a0c2c013800113261234141814d09862e8c3138999003a00aa008c00300022624002801b091a004400780270002008c26192e5003a26bc015c3651ff5008e17c842b000200ec2d189b0803700440138007000a000400189a91d6a37640a6849f000a00042c280c9042a26ba008c0350009002e000800a801f001c002800f004e004426089cd0976273c20a84890062008c01580070002006c5ac402b800e000400d821f16a9008e0028007004e004400184c30299007600383f307e2407480c831d0cb5004600380110002268c03c8f8d05260c747eb4011800a001c01380030022189c5d1814d0926127c01c89ce8023001400380030022006475a89cd093e0532008c0070006273c249848d139a0044011814d000e009c000871d13461dcc00e8f268047001c00289cf091a27340108493004e00041c1836508b630845d185f9122a11340a08e1e803b001c0008295063a3f3a00dc02d09e636ba00ac0050982008454c80bf003a01ba009c63f000900460108019180a0d02006c019001a00540088993000a006425e84e5126201a41c2863d06e200cc32940118022001c4c640118022004c050401789ea0102009c2fd002a003400b849b101a01cc002861d002619241ac8fdf015e01041fc8c768027008c30e80130036266a00bc2fd002a005c30e80a1000a266c25e8023002616f46fc801a80470384002401b800a168c67380a90e51005e002801501c2158a00ac019132600544cb800d03a21d448268ce50ac64a4c0024015800a433c4cb801103a21d4482692c319c9004600c8992801b001400d8011132e006400680871326158c0a34011801a02e400380051a72006426f80690092194a006c00d000a006c56a400d800a006c313858521aa00640e28007132e10440438993092637b40fe88f3049a029c4cd400b802a269a003c00301720014006800b0022122400390e703c2005c4fe88c513da034401b4017800a001c0078011091200ac01189f3002e00d2011c0050056003c006800b002212240178d5124fe006c01188cb043e0282017c00500560044244802f006b006c050402f8e5e1d4c221402d8e724134279805e805700140168625000e078400780110912284401589f106ca1054218872d209a1ce4231801b052a4994050402d800a07840ae8005005a003c006800b002212240038001134e26bc45d802509e60d94860927e805b001487380d48057028c006800b000e3d6a011c0a30016001c05084011eb500360cb802680170014001802303c2265c005898f07f600ac0038991001a264c008848900364b94050806b133100ae0058003000e1f7a013c0030171002e00581970045002e0078005001a00442448003004e00ac0058997008200b401a89fe805b001420080110912000c09c899a80570014013800d00221224001801b00162c5459689970c4213cc020866b005d009e00180071322001400d80050c1a00340088489000602844cc899312de289c2d584151ad6291c05189968047000c011400d800a000c00680e8802707644cc400781ba0012001c001000a001c0098027000604840568007003200b4251802b018e00de09d8040805702f4090800300560c6401b8287024a09ac08b402d80a203ba003c03f000d003e9728004800f001c08f87731965001e07c8005004e010c04980df006e001c007804b0089003e00280070086024c06f8047007a438400789ed137a013c0168040809f00dc7668489085a052453f8f10801f00dc0078006807b010c0498003004e038c0d14007800a011c01b8f050086024c06f8003004e27f44d689f10522001c0a1848d0105001e002802713fa024c06f89f1082a187c01b8d4d1e0a0a1c2fd8605007a13b41fa8dc11e16001c2a48a10807b3c6401e8040808f011c01380030345012e4d489ad0916269a023c0430126038c7908047091240e2023c027006e011c02289ac808f009c01b8297008213fc01e8f7c808b35244d4404382422d3c01b8027000604840948125034e03c4263403f8006010a013c037000a000c0008027007e130c5d18d5d0bf6189c01580bd0632006c29a815707e60a1c02c80831c960e3c7e6403f800200fc021c02b063100fe0008005004e3ad404980431f2e00fc05e805d1d1d010e08e91d9024900fe8ca8128804f00140218001212e000c18c80bd1d6a00fc25e8027025e04a4049403f8002000c84b9233000a010c00180bd00ba000484b83191d6a01143c8803e808b0a24135811b024a024a01fc0430006000484b84d710d2412c023804f22f6024c18c8255040e12a401f40438482001201ec4f509e227f201bc02b025d00d620082368057099c14280030002) (ReplayFast.packedGroup 4 0x2000c01780130052000e0068009000a000c05c8007006a00741b280250022000c00280b9006a0074007800b0086049c01e8d4a8023000c00280b9006a0074007800b0086122400d834f09e64462006c0450013001401b8026800b0034004803907ca000400a8003017200740038365003200cc00285f9003e4874008801d004612340058021089a112c48a918300a6005c761821b0a6a3da2011c0172005007e288800c80330074003836507ca010c24984f307ce400a006c009001a000c00c8031005500660018039003a000405c87f7001a00142fc8019091a002c0188bc501420ff400d4019802e001c1b2803101420ff4971801b0f5e2f143778da300150056000800300720074004804100760064018803f0b7a016400f8647000602e4249848d0086002c3c88014803f3f740238f95052600b200cc031007a00ec001803900121fdc0508023006615e400c800d07fa007c00dc0490035007e01c84e100b6007c0264049931e0ad44d2401987f205cc4cd92a10031008e0018039003a010c015849309e600341f38fd88017002c0114011800200444b782b512e1011e7ee83251f81007e00f8a7f1b7e335a004c029001100ae05084010085007600e802a800f001c03d4045800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40813 : (runProg 6 (evenMask 217) (s40813,get4 s40813 0) p40813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h94 h100 h103 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40813 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4743 u109 109),Z7826,(R u1 Z4 1)⟩,⟨Z1047,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1047,Z1047⟩,⟨(R u36 Z2047 36),(R Z5609 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2960 121),Z6712,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,(R Z4855 u117 117),Z292,Z292⟩,⟨Z1313,(R Z5269 u109 109),Z1313,Z1313⟩,⟨Z2238,Z5771,Z2238,Z2238⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩,⟨⟨Z493,Z4950,Z493,Z493⟩,⟨(R u62 Z1519 62),(R Z5374 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,Z6008,Z2454,Z2454⟩,⟨Z3609,Z7185,Z3609,Z3609⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5068 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u36 Z1826 36),(R Z5477 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2683 36),Z6384,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3835,Z7604,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4764 u20 20) u84 84) u117 117),Z7847,(R u65 Z31 65)⟩,⟨Z1102,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1102,Z1102⟩,⟨(R u121 Z2117 121),Z5633,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6760,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4878 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,Z5293,Z1381,Z1381⟩,⟨Z2254,(R Z5807 u117 117),Z2254,Z2254⟩,⟨Z3424,Z6925,Z3424,Z3424⟩⟩,⟨⟨Z546,(R Z4975 u117 117),Z546,Z546⟩,⟨Z1606,(R Z5395 u109 109),Z1606,Z1606⟩,⟨(R u57 Z2524 57),Z6080,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3668,Z7267,Z3668,Z3668⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R (R Z5088 u20 20) u84 84),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨Z1876,Z5506,Z1876,Z1876⟩,⟨(R Z2745 u61 61),Z6464,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3876,Z7668,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),Z5212,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z5718,Z2171,Z2171⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6849,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4910 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1406 28),Z5320,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2284,(R Z5843 u117 117),Z2284,Z2284⟩,⟨Z3488,Z7012,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z583 80),(R Z5017 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1700 65),Z5424,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z3733,Z7366,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5108 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1949 u46 46),Z5546,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2881,Z6524,Z2881,Z2881⟩,⟨(R (R Z4121 u20 20) u84 84),Z7729,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z4810,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1242 57),Z5237,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z5747 u117 117),Z2212,Z2212⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6867,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,(R Z4929 u109 109),Z476,Z476⟩,⟨(R Z1471 u61 61),Z5343,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2388 126),Z5918,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,Z7140,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5040,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1760 u100 100),(R Z5456 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2652,Z6248,Z2652,Z2652⟩,⟨Z3787,Z7534,Z3787,Z3787⟩⟩,⟨⟨Z917,(R (R (R Z5140 u20 20) u84 84) u109 109),Z917,Z917⟩,⟨(R Z1976 u118 118),Z5570,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6636,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4563,Z7798,Z4563,Z4563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4749,Z7830,(R u1 Z10 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u103 Z2058 103),Z5614,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6726,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4860 u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5274,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2242,Z5781,Z2242,Z2242⟩,⟨Z3372,Z6894,Z3372,Z3372⟩⟩,⟨⟨Z515,Z4957,Z515,Z515⟩,⟨(R u63 Z1557 63),Z5379,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6024,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3614,Z7223,Z3614,Z3614⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5073 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1830 36),(R Z5483 u109 109),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u114 Z2703 114),Z6408,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3854,Z7613,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,Z4769,Z35,Z35⟩,⟨Z1114,Z5197,Z1114,Z1114⟩,⟨(R Z2131 u109 109),(R Z5643 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3047 121),Z6801,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4884,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u92 92),(R Z5303 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2258,(R Z5812 u117 117),Z2258,Z2258⟩,⟨Z3430,Z6955,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z554 28),Z4981,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5401,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6100,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3677,Z7274,Z3677,Z3677⟩⟩,⟨⟨Z811,(R (R Z5093 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1894 u39 39),Z5514,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2786 62),Z6480,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3880,Z7683,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,Z5219,Z1197,Z1197⟩,⟨Z2180,(R Z5725 u109 109),Z2180,Z2180⟩,⟨(R u62 Z3188 62),Z6854,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z450,(R (R Z4914 u20 20) u84 84),Z450,Z450⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5325,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2291,(R Z5848 u117 117),Z2291,Z2291⟩,⟨Z3501,Z7032,Z3501,Z3501⟩⟩,⟨⟨(R Z596 u92 92),Z5022,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1706,Z5429,Z1706,Z1706⟩,⟨Z2626,Z6188,Z2626,Z2626⟩,⟨Z3739,Z7382,Z3739,Z3739⟩⟩,⟨⟨Z864,(R (R Z5113 u20 20) u84 84),Z864,Z864⟩,⟨Z1954,(R Z5551 u109 109),Z1954,Z1954⟩,⟨Z2897,Z6573,Z2897,Z2897⟩,⟨(R (R Z4171 u20 20) u84 84),Z7771,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),Z4824,(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1270 121),(R Z5243 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z5754,Z2219,Z2219⟩,⟨Z3320,Z6874,Z3320,Z3320⟩⟩,⟨⟨Z481,Z4934,Z481,Z481⟩,⟨(R Z1495 u94 94),(R Z5348 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2394 126),Z5950,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3570,Z7148,Z3570,Z3570⟩⟩,⟨⟨Z652,(R Z5051 u117 117),Z652,Z652⟩,⟨(R u103 Z1802 103),Z5461,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3801,Z7549,Z3801,Z3801⟩⟩,⟨⟨Z943,(R (R Z5145 u20 20) u84 84),Z943,Z943⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5581 u117 117),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z2940 57),Z6664,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4635 u109 109) u117 117),Z7802,(R (R Z4635 u109 109) u117 117),(R (R Z4635 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4754 u20 20) u84 84),Z7835,(R u1 Z14 1)⟩,⟨Z1076,(R (R Z5173 u20 20) u84 84),Z1076,Z1076⟩,⟨(R (R Z2082 u72 72) u100 100),Z5620,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3018,Z6739,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),Z4865,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1343 28),(R Z5281 u117 117),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2246,(R Z5791 u109 109),Z2246,Z2246⟩,⟨Z3384,Z6898,Z3384,Z3384⟩⟩,⟨⟨Z523,Z4963,Z523,Z523⟩,⟨(R u63 Z1569 63),Z5385,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u80 Z2489 80),Z6040,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3645,Z7257,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5078 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1834 36),Z5489,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2729,Z6424,Z2729,Z2729⟩,⟨Z3861,Z7627,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4776 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5201,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2159 u46 46),(R Z5648 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3060 121),Z6813,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4894 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1392 u92 92),(R Z5308 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,(R Z5820 u109 109),Z2269,Z2269⟩,⟨Z3446,Z6977,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z562 28),(R Z4987 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1666 1),(R Z5412 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2590 114),Z6120,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3710,Z7287,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5519,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2826,Z6497,Z2826,Z2826⟩,⟨Z3884,Z7708,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1207 u20 20),Z5226,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2187 u122 122),(R Z5730 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3198 126),Z6858,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z459,(R (R Z4919 u20 20) u84 84),Z459,Z459⟩,⟨Z1450,(R Z5332 u109 109),Z1450,Z1450⟩,⟨Z2306,Z5866,Z2306,Z2306⟩,⟨Z3517,Z7049,Z3517,Z3517⟩⟩,⟨⟨Z615,(R Z5029 u109 109),Z615,Z615⟩,⟨(R u36 Z1727 36),(R Z5435 u109 109),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2635,Z6208,Z2635,Z2635⟩,⟨Z3758,Z7394,Z3758,Z3758⟩⟩,⟨⟨Z895,(R (R (R Z5119 u20 20) u84 84) u109 109),Z895,Z895⟩,⟨Z1961,(R Z5559 u109 109),Z1961,Z1961⟩,⟨(R Z2904 u64 64),Z6588,(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R Z4283 u109 109),Z7778,(R Z4283 u109 109),(R Z4283 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z5259,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z5759,Z2224,Z2224⟩,⟨Z3324,Z6878,Z3324,Z3324⟩⟩,⟨⟨Z485,Z4939,Z485,Z485⟩,⟨(R u62 Z1504 62),Z5364,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2404 63),Z5968,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3586,Z7158,Z3586,Z3586⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z5058 u20 20) u84 84),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5466,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2662,Z6288,Z2662,Z2662⟩,⟨Z3808,Z7563,Z3808,Z3808⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5150 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5599,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u57 Z2947 57),Z6680,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4667,Z7811,Z4667,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4759 u20 20) u84 84),Z7843,(R u1 Z18 1)⟩,⟨Z1082,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1082,Z1082⟩,⟨(R u57 Z2091 57),(R Z5627 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z6755,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4871,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1352,(R Z5287 u109 109),Z1352,Z1352⟩,⟨(R u36 Z2250 36),Z5797,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3390,Z6911,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4970,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5390 u109 109),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u80 Z2498 80),Z6057,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3653,Z7262,Z3653,Z3653⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z5083 u20 20) u84 84),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u36 Z1838 36),(R Z5499 u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2740 u61 61),Z6440,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3868,Z7639,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4782,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),Z5206,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2163,(R Z5713 u117 117),Z2163,Z2163⟩,⟨(R u28 Z3091 28),Z6831,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4905 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1398 28),Z5316,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2275,(R Z5830 u109 109),Z2275,Z2275⟩,⟨Z3452,Z7001,Z3452,Z3452⟩⟩,⟨⟨Z576,Z5010,Z576,Z576⟩,⟨(R u65 Z1689 65),Z5420,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6144,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3716,Z7323,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5104 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z5537,Z1928,Z1928⟩,⟨Z2838,Z6512,Z2838,Z2838⟩,⟨(R Z4091 u109 109),Z7723,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4805 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z5231 u117 117),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2196,Z5736,Z2196,Z2196⟩,⟨(R u63 Z3230 63),Z6862,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z469,Z4924,Z469,Z469⟩,⟨Z1461,Z5337,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z5890,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,Z7124,Z3531,Z3531⟩⟩,⟨⟨Z624,(R Z5034 u109 109),Z624,Z624⟩,⟨(R u114 Z1755 114),Z5440,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2645,Z6224,Z2645,Z2645⟩,⟨Z3762,Z7513,Z3762,Z3762⟩⟩,⟨⟨(R u114 Z908 114),(R (R Z5124 u20 20) u84 84),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1971 u118 118),(R Z5564 u109 109),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6600,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨(R Z4407 u117 117),Z7791,(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨Z269,Z4850,Z269,Z269⟩,⟨Z1288,(R Z5264 u117 117),Z1288,Z1288⟩,⟨Z2234,(R Z5765 u109 109),Z2234,Z2234⟩,⟨Z3335,Z6884,Z3335,Z3335⟩⟩,⟨⟨Z489,Z4945,Z489,Z489⟩,⟨(R u62 Z1513 62),(R Z5369 u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u63 Z2420 63),Z5988,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3594,Z7167,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z5063 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u36 Z1822 36),Z5471,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,Z6360,Z2666,Z2666⟩,⟨Z3829,Z7600,Z3829,Z3829⟩⟩,⟨⟨Z1032,(R (R Z5155 u20 20) u84 84),Z1032,Z1032⟩,⟨Z2030,(R Z5604 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z6697,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4736,Z7816,Z4736,Z4736⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4746,Z7827,(R u1 Z5 1)⟩,⟨Z1049,(R (R Z5162 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u36 Z2048 36),Z5610,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2961 121),Z6713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,Z4856,Z293,Z293⟩,⟨Z1322,Z5270,Z1322,Z1322⟩,⟨Z2239,Z5772,Z2239,Z2239⟩,⟨Z3353,Z6890,Z3353,Z3353⟩⟩,⟨⟨Z500,Z4952,Z500,Z500⟩,⟨(R u62 Z1520 62),Z5375,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6012,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3610,Z7215,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u36 Z1827 36),Z5478,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u114 Z2693 114),Z6392,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3837,Z7605,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4765 u20 20) u84 84),Z7848,(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5190 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z5634 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6767,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4879 u109 109) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R Z5294 u117 117),Z1384,Z1384⟩,⟨Z2255,Z5808,Z2255,Z2255⟩,⟨Z3425,Z6927,Z3425,Z3425⟩⟩,⟨⟨Z548,Z4976,Z548,Z548⟩,⟨Z1608,Z5398,Z1608,Z1608⟩,⟨(R u57 Z2525 57),Z6081,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3670,Z7268,Z3670,Z3670⟩⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R Z5089 u20 20) u84 84),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z1879,Z5511,Z1879,Z1879⟩,⟨(R u62 Z2774 62),Z6468,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3877,Z7672,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4790,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R Z5214 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z5720,Z2173,Z2173⟩,⟨(R (R Z3121 u92 92) u122 122),Z6850,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4911 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1407 28),Z5322,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2287,Z5844,Z2287,Z2287⟩,⟨Z3489,Z7019,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z585 80),Z5018,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u65 Z1701 65),Z5426,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6172,Z2619,Z2619⟩,⟨Z3735,Z7367,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5110 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u46 46),(R Z5547 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2882,Z6525,Z2882,Z2882⟩,⟨(R (R Z4123 u20 20) u84 84),Z7732,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4811,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u57 Z1248 57),(R Z5239 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,(R Z5748 u117 117),Z2213,Z2213⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6868,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z478,Z4930,Z478,Z478⟩,⟨(R Z1472 u61 61),(R Z5344 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2390 126),Z5926,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,Z7142,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5047 u117 117),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨Z2655,Z6252,Z2655,Z2655⟩,⟨Z3789,Z7535,Z3789,Z3789⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5141 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5577 u117 117),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u57 Z2935 57),Z6644,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4575 u117 117),Z7799,(R Z4575 u117 117),(R Z4575 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4751 u20 20) u84 84),Z7831,(R u1 Z11 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u103 Z2059 103),Z5615,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6727,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4861,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5275,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2243,(R Z5783 u117 117),Z2243,Z2243⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨Z517,Z4959,Z517,Z517⟩,⟨(R u63 Z1560 63),Z5380,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2481,Z6028,Z2481,Z2481⟩,⟨Z3615,Z7226,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5074 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1831 36),(R (R Z5484 u109 109) u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6413,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3858,Z7614,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5198,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2136,Z5644,Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z6802,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4885 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u92 92),Z5304,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2259 36),Z5814,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3433,Z6968,Z3433,Z3433⟩⟩,⟨⟨Z555,(R Z4983 u109 109),Z555,Z555⟩,⟨(R u80 Z1640 80),(R Z5408 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2547 121),Z6104,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z7278,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1895 u39 39),Z5516,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u62 Z2787 62),Z6484,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3881,Z7701,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4795 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1203 u20 20),Z5220,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2183 u122 122),(R Z5727 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3190 62),Z6855,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z452,(R (R Z4916 u20 20) u84 84),Z452,Z452⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5327,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R Z2292 u100 100),Z5850,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3503,Z7035,Z3503,Z3503⟩⟩,⟨⟨Z599,Z5024,Z599,Z599⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨Z2631,Z6192,Z2631,Z2631⟩,⟨Z3741,Z7390,Z3741,Z3741⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5116 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1955,Z5554,Z1955,Z1955⟩,⟨(R Z2899 u64 64),Z6576,(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨(R (R (R Z4173 u20 20) u84 84) u117 117),Z7772,(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R (R Z4173 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4827,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),Z5244,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z5756,Z2220,Z2220⟩,⟨Z3321,Z6875,Z3321,Z3321⟩⟩,⟨⟨Z482,Z4935,Z482,Z482⟩,⟨(R Z1496 u94 94),Z5349,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2396 u109 109),Z5956,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3581,Z7153,Z3581,Z3581⟩⟩,⟨⟨Z657,(R Z5052 u117 117),Z657,Z657⟩,⟨(R u103 Z1803 103),Z5462,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2659,Z6276,Z2659,Z2659⟩,⟨Z3803,Z7553,Z3803,Z3803⟩⟩,⟨⟨Z958,(R (R Z5146 u20 20) u84 84),Z958,Z958⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5582 u117 117),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u57 Z2941 57),Z6672,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4639 u109 109),Z7808,(R Z4639 u109 109),(R Z4639 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4755 u20 20) u84 84),Z7836,(R u1 Z15 1)⟩,⟨Z1077,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1077,Z1077⟩,⟨Z2083,(R Z5621 u117 117),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6743,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4866,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z1346 28),Z5282,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2247 36),(R (R Z5792 u109 109) u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3385,Z6899,Z3385,Z3385⟩⟩,⟨⟨Z529,Z4964,Z529,Z529⟩,⟨Z1574,(R Z5386 u117 117),Z1574,Z1574⟩,⟨Z2491,Z6048,Z2491,Z2491⟩,⟨Z3647,Z7259,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5079 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1835 36),(R Z5490 u117 117),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2731,Z6428,Z2731,Z2731⟩,⟨Z3862,Z7628,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4779,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5203,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2160,Z5650,Z2160,Z2160⟩,⟨(R Z3069 u127 127),Z6814,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4895,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z5310,Z1393,Z1393⟩,⟨Z2271,(R Z5821 u109 109),Z2271,Z2271⟩,⟨Z3447,Z6978,Z3447,Z3447⟩⟩,⟨⟨(R u28 Z566 28),Z4988,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1672 1),(R Z5413 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2596 114),Z6124,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3712,Z7288,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5099 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨(R u63 Z2827 63),Z6500,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3885,Z7713,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z87,Z4802,Z87,Z87⟩,⟨Z1223,(R Z5227 u109 109),Z1223,Z1223⟩,⟨(R Z2188 u122 122),Z5733,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6859,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z461,Z4921,Z461,Z461⟩,⟨Z1455,Z5333,Z1455,Z1455⟩,⟨Z2310,(R Z5869 u117 117),Z2310,Z2310⟩,⟨Z3519,Z7091,Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z5031 u109 109),Z620,Z620⟩,⟨Z1743,Z5436,Z1743,Z1743⟩,⟨Z2637,Z6212,Z2637,Z2637⟩,⟨Z3759,Z7497,Z3759,Z3759⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z5120 u20 20) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1963,(R Z5561 u109 109),Z1963,Z1963⟩,⟨Z2910,Z6592,Z2910,Z2910⟩,⟨Z4287,Z7780,Z4287,Z4287⟩⟩⟩,⟨⟨⟨Z247,Z4835,Z247,Z247⟩,⟨(R u121 Z1279 121),(R Z5260 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R Z5761 u109 109),Z2228,Z2228⟩,⟨Z3325,Z6879,Z3325,Z3325⟩⟩,⟨⟨Z486,Z4941,Z486,Z486⟩,⟨(R u62 Z1507 62),(R Z5365 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2407 63),Z5976,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3589,Z7163,Z3589,Z3589⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z5059 u20 20) u84 84),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u36 Z1819 36),Z5468,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2663,Z6292,Z2663,Z2663⟩,⟨Z3823,Z7569,Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5152 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5600 u109 109),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6684,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4715 u117 117),Z7812,(R Z4715 u117 117),(R Z4715 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4760 u20 20) u84 84) u109 109),Z7844,(R u65 Z21 65)⟩,⟨Z1088,(R (R Z5184 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6756,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4872 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5288 u109 109) u117 117),Z1358,Z1358⟩,⟨(R u36 Z2251 36),(R Z5798 u117 117),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3412,Z6912,Z3412,Z3412⟩⟩,⟨⟨(R Z543 u67 67),(R Z4971 u109 109),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5392 u109 109),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R Z2501 u128 128),Z6060,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3656,Z7264,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1839 36),Z5500,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2741 u61 61),Z6448,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3873,Z7657,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4784,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z5208,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z5714,Z2164,Z2164⟩,⟨(R Z3092 u64 64),Z6832,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4906 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1400 28),Z5317,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2278,(R (R Z5832 u109 109) u117 117),Z2278,Z2278⟩,⟨Z3454,Z7002,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z577 80),(R Z5013 u109 109),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1692 65),Z5421,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6148,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3718,Z7362,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5105 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z5538 u117 117),Z1931,Z1931⟩,⟨(R u103 Z2857 103),Z6513,(R u103 Z2857 103),(R u103 Z2857 103)⟩,⟨Z4095,Z7724,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5232,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2198,(R Z5743 u117 117),Z2198,Z2198⟩,⟨(R u63 Z3231 63),Z6864,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z470,Z4926,Z470,Z470⟩,⟨Z1464,Z5338,Z1464,Z1464⟩,⟨(R (R Z2319 u46 46) u61 61),Z5898,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3534,Z7127,Z3534,Z3534⟩⟩,⟨⟨Z625,Z5037,Z625,Z625⟩,⟨Z1756,Z5441,Z1756,Z1756⟩,⟨Z2646,Z6232,Z2646,Z2646⟩,⟨Z3763,Z7518,Z3763,Z3763⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z5125 u20 20) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1973 u118 118),Z5567,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6604,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨Z4441,Z7792,Z4441,Z4441⟩⟩⟩,⟨⟨⟨Z270,(R Z4851 u109 109),Z270,Z270⟩,⟨(R u28 Z1291 28),Z5265,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2235,(R Z5766 u109 109),Z2235,Z2235⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩,⟨⟨Z490,Z4947,Z490,Z490⟩,⟨(R u62 Z1515 62),Z5370,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2423 u39 39),Z5996,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3595,Z7169,Z3595,Z3595⟩⟩,⟨⟨Z683,(R (R Z5064 u20 20) u84 84),Z683,Z683⟩,⟨(R u36 Z1823 36),(R Z5473 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2671,Z6368,Z2671,Z2671⟩,⟨Z3830,Z7601,Z3830,Z3830⟩⟩,⟨⟨Z1038,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1038,Z1038⟩,⟨(R u36 Z2041 36),Z5605,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2957 121),Z6700,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4737,Z7823,Z4737,Z4737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4747 u117 117),Z7828,(R u1 Z6 1)⟩,⟨Z1054,(R (R Z5163 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u36 Z2049 36),Z5612,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2962 121),Z6723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4857,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5272,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2240,(R Z5779 u117 117),Z2240,Z2240⟩,⟨Z3355,Z6892,Z3355,Z3355⟩⟩,⟨⟨Z503,Z4953,Z503,Z503⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6016,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3611,Z7218,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5070 u20 20) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u36 Z1828 36),Z5479,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u114 Z2694 114),Z6400,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3839,Z7607,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4766 u20 20) u84 84),Z7849,(R u65 Z33 65)⟩,⟨Z1105,Z5194,Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z5635,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z6774,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4880 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5295,Z1386,Z1386⟩,⟨(R u36 Z2256 36),Z5809,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3427,Z6947,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z549 28),Z4977,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1611 28),(R Z5399 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6084,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3672,Z7271,Z3672,Z3672⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),(R (R Z5091 u20 20) u84 84),(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨Z1888,Z5512,Z1888,Z1888⟩,⟨(R u62 Z2780 62),Z6472,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3878,Z7679,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4791 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z5722,Z2175,Z2175⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6851,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4912 u20 20) u84 84),Z436,Z436⟩,⟨(R u28 Z1410 28),(R Z5323 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2289 u100 100),Z5845,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3498,Z7020,Z3498,Z3498⟩⟩,⟨⟨Z587,Z5019,Z587,Z587⟩,⟨(R u65 Z1703 65),(R Z5427 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6180,Z2620,Z2620⟩,⟨Z3737,Z7372,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z5548,Z1951,Z1951⟩,⟨Z2888,Z6529,Z2888,Z2888⟩,⟨(R (R Z4125 u20 20) u84 84),Z7769,(R (R Z4125 u20 20) u84 84),(R (R Z4125 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z4816,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1265 121),Z5240,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,Z5750,Z2214,Z2214⟩,⟨Z3318,Z6869,Z3318,Z3318⟩⟩,⟨⟨Z479,Z4932,Z479,Z479⟩,⟨Z1484,Z5345,Z1484,Z1484⟩,⟨(R u126 Z2391 126),Z5934,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5048,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u36 Z1773 36),Z5459,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2656,Z6260,Z2656,Z2656⟩,⟨Z3791,Z7547,Z3791,Z3791⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5143 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5578,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u57 Z2936 57),Z6652,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4579,Z7800,Z4579,Z4579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4752 u20 20) u84 84),Z7832,(R u1 Z12 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5169 u20 20) u84 84) u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u103 Z2064 103),(R Z5617 u109 109),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6729,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z298 u69 69),Z4863,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1341,(R Z5277 u109 109),Z1341,Z1341⟩,⟨(R u36 Z2244 36),(R Z5784 u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3375,Z6896,Z3375,Z3375⟩⟩,⟨⟨Z519,Z4961,Z519,Z519⟩,⟨(R u63 Z1566 63),(R Z5382 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u80 Z2484 80),Z6032,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3619,Z7241,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5075 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1832 36),(R Z5485 u109 109),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2720,Z6416,Z2720,Z2720⟩,⟨Z3859,Z7623,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5199,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2151,Z5645,Z2151,Z2151⟩,⟨(R u121 Z3058 121),Z6810,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4886,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u92 92),Z5305,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2260 36),(R Z5818 u109 109),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3443,Z6973,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z556 28),Z4984,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5409,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6108,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7283,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5095 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u39 39),(R Z5517 u117 117),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u62 Z2792 62),Z6488,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3882,Z7705,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4796,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1205 u20 20),Z5222,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2185 u122 122),(R (R Z5728 u109 109) u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3192 62),Z6856,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z453,(R (R (R Z4917 u20 20) u84 84) u117 117),Z453,Z453⟩,⟨Z1447,Z5329,Z1447,Z1447⟩,⟨(R Z2293 u100 100),(R Z5863 u117 117),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3505,Z7044,Z3505,Z3505⟩⟩,⟨⟨Z606,(R Z5025 u117 117),Z606,Z606⟩,⟨(R u36 Z1714 36),Z5433,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2632,Z6197,Z2632,Z2632⟩,⟨Z3752,Z7391,Z3752,Z3752⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z5117 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1957,(R Z5555 u117 117),Z1957,Z1957⟩,⟨(R Z2900 u64 64),Z6580,(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨(R (R (R Z4175 u20 20) u84 84) u117 117),Z7775,(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4828,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),Z5245,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,(R Z5757 u117 117),Z2222,Z2222⟩,⟨Z3322,Z6876,Z3322,Z3322⟩⟩,⟨⟨Z483,Z4937,Z483,Z483⟩,⟨(R Z1497 u94 94),Z5350,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3583,Z7154,Z3583,Z3583⟩⟩,⟨⟨Z658,Z5054,Z658,Z658⟩,⟨Z1805,Z5464,Z1805,Z1805⟩,⟨Z2660,Z6280,Z2660,Z2660⟩,⟨Z3805,Z7557,Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5148 u20 20) u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5584,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u57 Z2945 57),Z6673,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4659 u117 117),Z7809,(R Z4659 u117 117),(R Z4659 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4757 u20 20) u84 84),Z7838,(R u1 Z16 1)⟩,⟨Z1078,(R (R Z5175 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u57 Z2086 57),Z5623,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6744,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4868 u109 109),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z1347 28),Z5283,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2248,(R Z5793 u109 109),Z2248,Z2248⟩,⟨Z3386,Z6900,Z3386,Z3386⟩⟩,⟨⟨Z535,Z4966,Z535,Z535⟩,⟨Z1580,Z5387,Z1580,Z1580⟩,⟨(R u80 Z2493 80),Z6052,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3649,Z7260,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1836 36),Z5491,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2735,Z6432,Z2735,Z2735⟩,⟨Z3863,Z7629,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4780 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5204 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),Z5710,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3071,Z6824,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R Z4899 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1395 28),Z5313,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2272,(R (R Z5828 u109 109) u117 117),Z2272,Z2272⟩,⟨Z3449,Z6983,Z3449,Z3449⟩⟩,⟨⟨(R Z568 u16 16),Z4989,(R Z568 u16 16),(R Z568 u16 16)⟩,⟨(R u1 Z1677 1),Z5415,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2602 114),Z6128,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3713,Z7289,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5100 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R Z5534 u109 109),Z1925,Z1925⟩,⟨(R u63 Z2830 63),Z6504,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3886,Z7714,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5228,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2189,(R Z5734 u117 117),Z2189,Z2189⟩,⟨(R u63 Z3228 63),Z6860,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z462,Z4922,Z462,Z462⟩,⟨Z1458,Z5335,Z1458,Z1458⟩,⟨Z2313,Z5874,Z2313,Z2313⟩,⟨Z3522,Z7114,Z3522,Z3522⟩⟩,⟨⟨Z621,(R (R Z5032 u109 109) u117 117),Z621,Z621⟩,⟨(R u114 Z1744 114),Z5438,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2638,Z6216,Z2638,Z2638⟩,⟨Z3760,Z7503,Z3760,Z3760⟩⟩,⟨⟨(R u114 Z899 114),(R (R Z5122 u20 20) u84 84),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1965,(R (R Z5562 u109 109) u117 117),Z1965,Z1965⟩,⟨Z2911,Z6593,Z2911,Z2911⟩,⟨(R Z4299 u117 117),Z7784,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨Z267,Z4836,Z267,Z267⟩,⟨(R u121 Z1280 121),Z5261,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R Z5763 u109 109),Z2230,Z2230⟩,⟨Z3326,Z6880,Z3326,Z3326⟩⟩,⟨⟨Z487,Z4942,Z487,Z487⟩,⟨(R u62 Z1509 62),Z5366,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2413 63),Z5980,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3591,Z7165,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5060 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u36 Z1820 36),(R Z5469 u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2664,Z6352,Z2664,Z2664⟩,⟨Z3826,Z7598,Z3826,Z3826⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5601,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u121 Z2954 121),Z6688,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4733 u20 20) u84 84),Z7813,(R (R Z4733 u20 20) u84 84),(R (R Z4733 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4761 u20 20) u84 84),Z7845,(R u65 Z22 65)⟩,⟨Z1089,(R (R Z5185 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u57 Z2095 57),(R Z5629 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6757,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4874,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R Z5289 u109 109),Z1378,Z1378⟩,⟨Z2252,Z5799,Z2252,Z2252⟩,⟨Z3415,Z6914,Z3415,Z3415⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4972,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5393 u109 109) u117 117),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2507,Z6068,Z2507,Z2507⟩,⟨Z3663,Z7265,Z3663,Z3663⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z5085 u20 20) u84 84),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u36 Z1842 36),(R Z5503 u117 117),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2743 u61 61),Z6452,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3874,Z7659,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4785,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),Z5209,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z5715,Z2166,Z2166⟩,⟨(R (R Z3118 u122 122) u128 128),Z6834,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4907 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1401 28),Z5318,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2280,(R (R Z5833 u109 109) u117 117),Z2280,Z2280⟩,⟨Z3456,Z7004,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z579 80),Z5014,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u65 Z1694 65),Z5422,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6152,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3719,Z7363,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5106 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6516,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4107 u117 117),Z7725,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z4808,Z141,Z141⟩,⟨Z1235,Z5233,Z1235,Z1235⟩,⟨Z2207,Z5744,Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6865,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,Z4927,Z472,Z472⟩,⟨(R Z1469 u61 61),Z5341,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5906,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,Z7137,Z3545,Z3545⟩⟩,⟨⟨Z631,(R Z5038 u117 117),Z631,Z631⟩,⟨(R u114 Z1757 114),Z5454,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2647,Z6240,Z2647,Z2647⟩,⟨Z3784,Z7531,Z3784,Z3784⟩⟩,⟨⟨(R u114 Z910 114),(R (R Z5138 u20 20) u84 84),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1974 u118 118),(R Z5568 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6628,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨Z4443,Z7793,Z4443,Z4443⟩⟩⟩,⟨⟨⟨Z290,Z4852,Z290,Z290⟩,⟨(R u28 Z1300 28),Z5266,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z5769,Z2236,Z2236⟩,⟨Z3341,Z6887,Z3341,Z3341⟩⟩,⟨⟨Z491,(R Z4948 u117 117),Z491,Z491⟩,⟨(R u62 Z1516 62),Z5371,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u103 Z2432 103),Z6000,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3596,Z7176,Z3596,Z3596⟩⟩,⟨⟨Z685,(R (R (R Z5065 u20 20) u84 84) u109 109),Z685,Z685⟩,⟨(R u36 Z1824 36),Z5474,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2672 36),Z6376,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3831,Z7602,Z3831,Z3831⟩⟩,⟨⟨Z1044,(R (R Z5158 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u36 Z2042 36),Z5606,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2958 121),Z6704,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4741,Z7824,Z4741,Z4741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4748,Z7829,(R u1 Z7 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2054 u39 39),(R Z5613 u117 117),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4859,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5273 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2241,Z5780,Z2241,Z2241⟩,⟨Z3357,Z6893,Z3357,Z3357⟩⟩,⟨⟨Z514,Z4956,Z514,Z514⟩,⟨Z1554,(R Z5378 u117 117),Z1554,Z1554⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6020,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3613,Z7221,Z3613,Z3613⟩⟩,⟨⟨Z696,(R (R Z5071 u20 20) u84 84),Z696,Z696⟩,⟨(R u36 Z1829 36),(R Z5481 u109 109),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2697,Z6404,Z2697,Z2697⟩,⟨Z3840,Z7608,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4768,Z7851,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,Z5195,Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z5636,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z6799,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4881 u109 109),Z387,Z387⟩,⟨Z1387,Z5296,Z1387,Z1387⟩,⟨(R u36 Z2257 36),(R Z5811 u117 117),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3428,Z6950,Z3428,Z3428⟩⟩,⟨⟨Z550,Z4980,Z550,Z550⟩,⟨(R u28 Z1617 28),Z5400,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6092,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3675,Z7273,Z3675,Z3675⟩⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R (R Z5092 u20 20) u84 84),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨(R Z1893 u39 39),(R Z5513 u109 109),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u62 Z2781 62),Z6476,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3879,Z7682,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4792,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R Z5218 u117 117),Z1182,Z1182⟩,⟨Z2177,Z5723,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6852,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,(R (R (R Z4913 u20 20) u84 84) u109 109),Z440,Z440⟩,⟨(R u28 Z1413 28),Z5324,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2290 u100 100),(R Z5847 u117 117),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3500,Z7029,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z590 80),(R Z5021 u109 109),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u65 Z1704 65),Z5428,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6184,Z2623,Z2623⟩,⟨Z3738,Z7378,Z3738,Z3738⟩⟩,⟨⟨Z859,(R (R Z5112 u20 20) u84 84),Z859,Z859⟩,⟨Z1952,Z5549,Z1952,Z1952⟩,⟨Z2894,Z6532,Z2894,Z2894⟩,⟨(R (R Z4127 u20 20) u84 84),Z7770,(R (R Z4127 u20 20) u84 84),(R (R Z4127 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z4818 u109 109),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u121 Z1268 121),Z5242,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R Z5753 u109 109),Z2217,Z2217⟩,⟨Z3319,Z6870,Z3319,Z3319⟩⟩,⟨⟨Z480,(R Z4933 u117 117),Z480,Z480⟩,⟨Z1487,Z5347,Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z5942,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z7147,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5049,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R Z1791 u39 39),(R Z5460 u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2657,Z6268,Z2657,Z2657⟩,⟨Z3792,Z7548,Z3792,Z3792⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5579,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u57 Z2939 57),Z6656,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4633 u109 109) u117 117),Z7801,(R (R Z4633 u109 109) u117 117),(R (R Z4633 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4753 u20 20) u84 84),Z7834,(R u1 Z13 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2070,Z5618,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6731,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4864 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1342 28),Z5278,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2245,Z5786,Z2245,Z2245⟩,⟨Z3382,Z6897,Z3382,Z3382⟩⟩,⟨⟨Z522,(R Z4962 u117 117),Z522,Z522⟩,⟨(R u63 Z1568 63),Z5383,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u80 Z2487 80),Z6036,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3620,Z7245,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5077 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1833 36),(R Z5486 u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2722,Z6420,Z2722,Z2722⟩,⟨Z3860,Z7624,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5200 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2157 u46 46),(R Z5647 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3059 121),Z6811,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4887,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1391 u92 92),(R Z5307 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2262 36),(R (R Z5819 u109 109) u117 117),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3445,Z6974,Z3445,Z3445⟩⟩,⟨⟨(R u28 Z560 28),Z4986,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1659,Z5410,Z1659,Z1659⟩,⟨(R u114 Z2589 114),Z6116,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3708,Z7286,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5097 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 Z1898 103),Z5518,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2825,Z6492,Z2825,Z2825⟩,⟨Z3883,Z7707,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4797,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,Z5224,Z1206,Z1206⟩,⟨(R Z2186 u122 122),(R Z5729 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6857,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4918 u20 20) u84 84),Z456,Z456⟩,⟨Z1449,Z5330,Z1449,Z1449⟩,⟨(R Z2294 u100 100),(R Z5864 u117 117),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3506,Z7048,Z3506,Z3506⟩⟩,⟨⟨Z609,Z5027,Z609,Z609⟩,⟨(R u36 Z1723 36),Z5434,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2634,Z6200,Z2634,Z2634⟩,⟨Z3756,Z7392,Z3756,Z3756⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z5118 u20 20) u84 84),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1959,Z5557,Z1959,Z1959⟩,⟨(R Z2902 u64 64),Z6584,(R Z2902 u64 64),(R Z2902 u64 64)⟩,⟨Z4197,Z7777,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z5258,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z5758,Z2223,Z2223⟩,⟨Z3323,Z6877,Z3323,Z3323⟩⟩,⟨⟨Z484,Z4938,Z484,Z484⟩,⟨(R Z1498 u94 94),Z5363,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2402,Z5964,Z2402,Z2402⟩,⟨Z3585,Z7157,Z3585,Z3585⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5057 u20 20) u84 84),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u103 Z1808 103),(R Z5465 u109 109),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2661,Z6284,Z2661,Z2661⟩,⟨Z3806,Z7561,Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5149 u20 20) u84 84) u109 109),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5598,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u57 Z2946 57),Z6676,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4665,Z7810,Z4665,Z4665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4758 u20 20) u84 84),Z7839,(R u1 Z17 1)⟩,⟨Z1079,(R (R Z5176 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5625 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6752,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4869,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1349 28),(R Z5285 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2249,(R Z5794 u109 109),Z2249,Z2249⟩,⟨Z3388,Z6909,Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4969,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5388,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u80 Z2495 80),Z6056,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3651,Z7261,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z796 80),(R (R Z5081 u20 20) u84 84),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u36 Z1837 36),Z5492,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2738,Z6436,Z2738,Z2738⟩,⟨Z3866,Z7634,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4781,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z5205,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u46 46),Z5712,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u28 Z3081 28),Z6825,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4904 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1397 28),Z5314,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2274,(R Z5829 u109 109),Z2274,Z2274⟩,⟨Z3451,Z6988,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z573 80),Z5007,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u1 Z1678 1),Z5418,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6136,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3715,Z7316,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5102 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1927,Z5535,Z1927,Z1927⟩,⟨(R u63 Z2836 63),Z6508,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4067,Z7715,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4804,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5230,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2194,Z5735,Z2194,Z2194⟩,⟨(R u63 Z3229 63),Z6861,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z467,Z4923,Z467,Z467⟩,⟨Z1459,(R Z5336 u117 117),Z1459,Z1459⟩,⟨(R (R Z2316 u46 46) u61 61),Z5878,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,Z7123,Z3524,Z3524⟩⟩,⟨⟨Z623,(R Z5033 u109 109),Z623,Z623⟩,⟨(R u114 Z1746 114),(R Z5439 u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2643,Z6220,Z2643,Z2643⟩,⟨Z3761,Z7508,Z3761,Z3761⟩⟩,⟨⟨Z907,(R (R (R Z5123 u20 20) u84 84) u117 117),Z907,Z907⟩,⟨Z1968,(R Z5563 u109 109),Z1968,Z1968⟩,⟨Z2923,Z6596,Z2923,Z2923⟩,⟨Z4303,Z7787,Z4303,Z4303⟩⟩⟩,⟨⟨⟨Z268,Z4849,Z268,Z268⟩,⟨Z1282,Z5263,Z1282,Z1282⟩,⟨Z2233,(R (R Z5764 u109 109) u117 117),Z2233,Z2233⟩,⟨Z3333,Z6881,Z3333,Z3333⟩⟩,⟨⟨Z488,(R Z4944 u109 109),Z488,Z488⟩,⟨(R u62 Z1510 62),Z5368,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2417 63),Z5984,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3593,Z7166,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5062 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u36 Z1821 36),Z5470,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,Z6356,Z2665,Z2665⟩,⟨Z3827,Z7599,Z3827,Z3827⟩⟩,⟨⟨Z1023,(R (R Z5154 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u103 Z2024 103),Z5603,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2955 121),Z6692,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4734,Z7814,Z4734,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4763 u20 20) u84 84),Z7846,(R u65 Z23 65)⟩,⟨Z1098,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1098,Z1098⟩,⟨(R u121 Z2112 121),(R Z5630 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6759,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4876 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R Z5290 u109 109),Z1379,Z1379⟩,⟨(R u36 Z2253 36),Z5800,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3422,Z6924,Z3422,Z3422⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4974,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5394 u109 109),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2518 57),Z6076,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,Z7266,Z3666,Z3666⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),(R (R Z5086 u20 20) u84 84),(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,⟨Z1871,(R Z5504 u117 117),Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z6460,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3875,Z7662,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4788,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),Z5211,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2167,(R Z5717 u109 109),Z2167,Z2167⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6848,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4908 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1404 28),(R Z5319 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2281,(R Z5835 u109 109),Z2281,Z2281⟩,⟨Z3458,Z7006,Z3458,Z3458⟩⟩,⟨⟨Z581,Z5016,Z581,Z581⟩,⟨(R u65 Z1695 65),(R Z5423 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6160,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3722,Z7365,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u46 46),Z5544,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2878,Z6520,Z2878,Z2878⟩,⟨Z4111,Z7728,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4809 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1239 57),Z5236,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6866,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,Z4928,Z473,Z473⟩,⟨(R Z1470 u61 61),Z5342,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2386 126),Z5910,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,Z7138,Z3546,Z3546⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5039,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u114 Z1758 114),Z5455,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2649,Z6244,Z2649,Z2649⟩,⟨Z3786,Z7532,Z3786,Z3786⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5139 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1975 u118 118),Z5569,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2929 u128 128),Z6632,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨(R Z4559 u109 109),Z7795,(R Z4559 u109 109),(R Z4559 u109 109)⟩⟩⟩,⟨⟨⟨Z291,Z4854,Z291,Z291⟩,⟨(R u28 Z1302 28),Z5268,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2237,(R Z5770 u117 117),Z2237,Z2237⟩,⟨Z3351,Z6888,Z3351,Z3351⟩⟩,⟨⟨Z492,Z4949,Z492,Z492⟩,⟨(R u62 Z1518 62),Z5373,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6004,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3608,Z7179,Z3608,Z3608⟩⟩,⟨⟨Z687,(R (R Z5066 u20 20) u84 84),Z687,Z687⟩,⟨(R u36 Z1825 36),Z5476,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2674 36),Z6380,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3833,Z7603,Z3833,Z3833⟩⟩,⟨⟨Z1046,(R (R Z5160 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2044,Z5608,Z2044,Z2044⟩,⟨(R u121 Z2959 121),Z6708,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4742,Z7825,Z4742,Z4742⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40813 ok40813)
