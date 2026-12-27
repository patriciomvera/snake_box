import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s31809 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85767678558219) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 125351037141044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920055308) (lf 8486529217773582450784) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859763) (lf 792714907673067532) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 1117004865827602439) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 125351037141046) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 138000521658388) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652350) (lf 855785094202769428) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10604437650) (lf 9150449837458353291292) (lf 10604437650) (lf 10604437650)) (node (lf 12684992669) (lf 8486403099391829803072) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214430691536) (lf 134702523793446) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522857) (lf 101166882258980) (lf 3522857) (lf 3522857))) (node (node (lf 270367) (lf 981879282807259180) (lf 270367) (lf 270367)) (node (lf 125907840311491) (lf 9150620998433449492552) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 1071984262515638376) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 1071984266475061352) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 1116987273641295883) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 1035951066443415604) (lf 7046750217) (lf 7046750217)) (node (lf 8707800064226900869260) (lf 137999446966280) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974935) (lf 7674539165976971395084) (lf 974935) (lf 974935))) (node (node (lf 1695903) (lf 136348770959446) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 1035951066443415606) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 1130514567211335702) (lf 66526426882121) (lf 66526426882121)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023))) (node (node (lf 118759605141652) (lf 8412724189696705167388) (lf 118759605141652) (lf 118759605141652)) (node (lf 105565935583406) (lf 981890277923536960) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504007331) (lf 16443179184) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 828755801064947750) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293661) (lf 1116987273641803820) (lf 53330676293661) (lf 53330676293661)) (node (lf 15436677314) (lf 1008918473831350348) (lf 15436677314) (lf 15436677314)) (node (lf 15906676909) (lf 747685501624123400) (lf 15906676909) (lf 15906676909)) (node (lf 3506533) (lf 7674728344649111994430) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 112155286749195) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 1026922976333217846) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1958095) (lf 138004682096648) (lf 1958095) (lf 1958095)) (node (lf 136905775325369) (lf 1044931879969292300) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 1117019160754192486) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 8486367067296275890234) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558295504352788506) (lf 1103472079396962336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 918828887084285996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557105825) (lf 9150611986836148224064) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 138004682637422) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 7674701309857208188966) (lf 3506497) (lf 3506497))) (node (node (lf 123708011454621) (lf 1035930175722176564) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564270277) (lf 1117012562409111636) (lf 14564270277) (lf 14564270277)) (node (lf 131407076245678) (lf 107763951239176) (lf 131407076245678) (lf 131407076245678)) (node (lf 3482023) (lf 8781587038866296668234) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1400971) (lf 1116994971498381370) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 109956934729782) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085524113) (lf 138001058463756) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056381) (lf 6272586620770541846548) (lf 2056381) (lf 2056381))) (node (node (lf 1220629) (lf 85767678771228) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 1026922976333447226) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794711) (lf 134701986906148) (lf 794711) (lf 794711)) (node (lf 3473693) (lf 828753601639006240) (lf 3473693) (lf 3473693))) (node (node (lf 121506572230797) (lf 8412580083304722071596) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 981894675970048072) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 1103509464806129726) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 114361558761552) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 1008916274136809524) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1035951066443415638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1044942872669356040) (lf 811059) (lf 811059)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 1026906486276390940) (lf 548875) (lf 548875)) (node (lf 3691307043) (lf 119852807929908) (lf 3691307043) (lf 3691307043)) (node (lf 114912724082829) (lf 9150621011627589025888) (lf 114912724082829) (lf 114912724082829)) (node (lf 991349) (lf 7453151215494289850380) (lf 991349) (lf 991349))) (node (node (lf 647185) (lf 119852807913483) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 119852807929910) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 1130514567077117972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303889002688) (lf 7674701299961603538964) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12416458903) (lf 8412634117704157593628) (lf 12416458903) (lf 12416458903)) (node (lf 35738356211759) (lf 918839882871832640) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214162190496) (lf 1103500667102363686) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309867) (lf 972874287541846052) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 94565114232876) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 112157300260940) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 96766418583560) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162463) (lf 1071961177267748926) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 105557411659787) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 125351439925300) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 16443113480) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 7010483400919983849484) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 119856096428122) (lf 1140957193) (lf 1140957193)) (node (lf 105564995960976) (lf 125351439925302) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769417) (lf 1130491477735243802) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 882806692101259286) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 9150611967044938924060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844126878) (lf 105560230510656) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134604255219359170596) (lf 134703329181764) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440955) (lf 855780697364217894) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207516225552) (lf 112155286749236) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852101) (lf 1035940071595622476) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 96768029392904) (lf 7449960551) (lf 7449960551)) (node (lf 3424615) (lf 8560262132181328658494) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 136347495350283) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 900825483422728246) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1130488178260787212) (lf 53331750395977) (lf 53331750395977)) (node (lf 136904835801273) (lf 7453340366678639755276) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422773267) (lf 7084324429206577840156) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 900822185827434554) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820241050) (lf 134701986873376) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326229) (lf 936845489851727898) (lf 3326229) (lf 3326229))) (node (node (lf 18143888236565) (lf 1008900880973873196) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 8043699260418551283784) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13208400242012188368934) (lf 138002266783818) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3195205) (lf 8560226090190170095654) (lf 3195205) (lf 3195205))) (node (node (lf 8265006124671624773776) (lf 105558753935412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638143177) (lf 1117015860944044116) (lf 15638143177) (lf 15638143177)) (node (lf 24696963176) (lf 104465953177608) (lf 24696963176) (lf 24696963176)) (lf 3424627))) (node (node (node (lf 42334217805837) (lf 981890277923356683) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 1035937872303685686) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322190992) (lf 1130517865075179532) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 6272613642368306118676) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122309) (lf 1035913683047727132) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 8265123232001670463546) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153246644708950046) (lf 1130507971080994852) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3211553) (lf 1044931881311469600) (lf 3211553) (lf 3211553))) (node (node (lf 103914386137229) (lf 900814489246040108) (lf 103914386137229) (lf 103914386137229)) (node (lf 1859779) (lf 109958277021768) (lf 1859779) (lf 1859779)) (node (lf 7047274597) (lf 1103509465208782916) (lf 7047274597) (lf 7047274597)) (node (lf 3260753) (lf 909831590145245246) (lf 3260753) (lf 3260753))) (node (node (lf 15235113123) (lf 1117002666804314164) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1117018059967332438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 1044946171204288520) (lf 2056437) (lf 2056437)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478823964700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 7114244148) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 1117018059967381604) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 8781316788803793485836) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 126450682986507) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 7114244150) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486509076) (lf 1130488178931875862) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3219847) (lf 8560226080294565445652) (lf 3219847) (lf 3219847))) (node (node (lf 14563942549) (lf 1008892084881113116) (lf 14563942549) (lf 14563942549)) (node (lf 34638576148527) (lf 8486421113790339317824) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 138001058709546) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 1044936279626416164) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 9150566939844758159404) (lf 10805829783) (lf 10805829783)) (node (lf 1026930679425286276) (lf 1026932871938097228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076801099) (lf 101165136265224) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342687) (lf 1044942878038360132) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 125351036878859) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 136347495776308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647243) (lf 138001460477960) (lf 647243) (lf 647243)) (node (lf 1693419988264583272) (lf 792724803277864972) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957257) (lf 123152416636939) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 136347495776310) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 1130496975293464602) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 864785690750517292) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475368992) (lf 8486484164185122619456) (lf 21475368992) (lf 21475368992)) (node (lf 130307766132933) (lf 134704134488144) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244351) (lf 1044931881714122790) (lf 3244351) (lf 3244351))) (node (node (lf 123705863954589) (lf 123151745204276) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166948361) (lf 123151745466452) (lf 48933166948361) (lf 48933166948361)) (node (lf 909359) (lf 101166210138120) (lf 909359) (lf 909359)) (node (lf 3457387) (lf 8560199085085080240196) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205138888510980100) (lf 102260219002891) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 981890277923356726) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510223433) (lf 1130493675819008012) (lf 6510223433) (lf 6510223433)) (node (lf 9187586568371679461560) (lf 7969903243938975268876) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013707411) (lf 85765531271196) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 9150485882748046737466) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 1103489671583268896) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7674728324857902694426) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635340) (lf 7084387488397454164012) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933327044768) (lf 9150503904843137646664) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040927463) (lf 130854232694894) (lf 16040927463) (lf 16040927463)) (node (lf 3162443) (lf 936849888971980842) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 1026926274868150324) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1117019159478976596) (lf 1663051) (lf 1663051)) (node (lf 24696914000) (lf 118759604551688) (lf 24696914000) (lf 24696914000)) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 109956800512011) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 1008918473160097846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 792724803814735892) (lf 1941725) (lf 1941725))) (node (node (lf 10537312403) (lf 837755299711893532) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 8486511182484352008250) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510223393) (lf 1103496268921569316) (lf 6510223393) (lf 6510223393)) (node (lf 3162407) (lf 7674701306558673305632) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 9150485875051465343020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 9150566955237920948296) (lf 46734412161093) (lf 46734412161093)) (node (lf 860263) (lf 1103509465611436106) (lf 860263) (lf 860263)) (node (lf 3424597) (lf 936856486444400708) (lf 3424597) (lf 3424597))) (node (node (lf 6778363941) (lf 1008918473160097844) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 8486511200076538052698) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 1044953867785797640) (lf 2056439) (lf 2056439)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 94563771711499) (lf 1597573) (lf 1597573)) (node (lf 15436464295) (lf 1035947767908483124) (lf 15436464295) (lf 15436464295)) (node (lf 121509793800333) (lf 138001460928574) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 6125012663782550487052) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 119852807929867) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1035947767908483126) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 1130496975025029142) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 828747003898052630) (lf 3293443) (lf 3293443))) (node (node (lf 118757994446996) (lf 1116978477548617756) (lf 118757994446996) (lf 118757994446996)) (node (lf 96111964126363120197550110) (lf 1026926274868314176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 1103509463463952426) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 7674728330355460833316) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 9150593961442522431532) (lf 12819095703) (lf 12819095703)) (node (lf 15503794371) (lf 981896876067078220) (lf 15503794371) (lf 15503794371)) (node (lf 1630363545429098538) (lf 882790193923571720) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375461) (lf 1044949475108126800) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 102258474139659) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 102260219002934) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712335) (lf 134704670638088) (lf 1712335) (lf 1712335)) (node (lf 141303956299993) (lf 7453250294686092181516) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14026940557) (lf 125351439925259) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 864793388808405050) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 1116987273641361452) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744825) (lf 8486511185782886891584) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074085041039229092) (lf 134705745100904) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375425) (lf 936849888703545382) (lf 3375425) (lf 3375425))) (node (node (lf 12953329821) (lf 136347495350324) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874249) (lf 136347495612500) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040902862) (lf 882798990016725000) (lf 16040902862) (lf 16040902862)) (node (lf 3375473) (lf 8560262135479863541828) (lf 3375473) (lf 3375473)))) (node (node (node (lf 352267) (lf 1026922978950807610) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 105560230330422) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 1130496974353940492) (lf 123709085573321) (lf 123709085573321)) (node (lf 3113076) (lf 8560262104693537964044) (lf 3113076) (lf 3113076))) (node (node (lf 14161207443) (lf 1116978477548339228) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 102261695610938) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 1103500666699710496) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 8560226083593100328986) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 864785692092792876) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 1026930672914825288) (lf 5570650179) (lf 5570650179)) (node (lf 15638257831) (lf 1130517868430622782) (lf 15638257831) (lf 15638257831)) (node (lf 3293515) (lf 7969930282029413957674) (lf 3293515) (lf 3293515))) (node (node (lf 11208532131) (lf 918844280247222324) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1035947767908483158) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 936853181466918920) (lf 974947) (lf 974947)) (lf 3539321))) (node (node (node (lf 112711552966797) (lf 112155958018059) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 1117004865827602486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 974959) (lf 101166882127892) (lf 974959) (lf 974959))) (node (node (lf 10256632915856606773254) (lf 8043645193033766928412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107373) (lf 1116994970223198266) (lf 12685107373) (lf 12685107373)) (node (lf 123709890896033) (lf 1130496976098770982) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 792724804888477732) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 981879282807242796) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 9150593976835685220424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032805) (lf 1130534362313244752) (lf 8121032805) (lf 8121032805)) (node (lf 3178841) (lf 1044949474571255888) (lf 3178841) (lf 3178841))) (node (node (lf 125905692565667) (lf 1117004865827602484) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 9150612001129799385178) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 5903624713299868942348) (lf 2056419) (lf 2056419)) (lf 774704900767711243))))) (node (node (node (node (node (lf 155653) (lf 981870486713761803) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 126450682986548) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 1026943867457142880) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 828743704692031500) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 1117004865827602443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 126450682986550) (lf 4228243495) (lf 4228243495)) (node (lf 119860928987282) (lf 134702523645972) (lf 119860928987282) (lf 119860928987282)) (node (lf 17249018081) (lf 936849887495585812) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805764245) (lf 8412616103305648078876) (lf 10805764245) (lf 10805764245)) (node (lf 1564735) (lf 900825485704495168) (lf 1564735) (lf 1564735)) (node (lf 1013430876934635680) (lf 138001058676774) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162411) (lf 855780697230000164) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 1008900880974135340) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1117002666804592712) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 1103512766159634536) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473755) (lf 936853188446388286) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1597587) (lf 1597587)) (node (lf 7046733833) (lf 123152416636980) (lf 7046733833) (lf 7046733833)) (node (lf 8707854109071898132620) (lf 134701180551176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974903) (lf 8781343810401557757964) (lf 974903) (lf 974903))) (node (node (lf 1695919) (lf 1008926169741606923) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 123152416636982) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287332425) (lf 1103509462121775126) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 7453250300183650320406) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 8486511165991677591580) (lf 1269787) (lf 1269787)) (node (lf 105565935583390) (lf 1008911876090413120) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 16845832368) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 7453250308979743342630) (lf 3424567) (lf 3424567))) (node (node (lf 10625612834976808796176) (lf 102258474139700) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15436726472) (lf 9150593979034708475980) (lf 15436726472) (lf 15436726472)) (node (lf 15906480301) (lf 96767760924680) (lf 15906480301) (lf 15906480301)) (node (lf 3539301) (lf 7969876249829001691198) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 119852807667723) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 1035930175722176566) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712209) (lf 1103463281961631756) (lf 1712209) (lf 1712209)) (node (lf 141303956185305) (lf 882806691430170636) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1543675923) (lf 136347495776267) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 9150449853951027707962) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510733439131) (lf 1130493677161185312) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326223) (lf 7674593216869081333786) (lf 3326223) (lf 3326223))) (node (node (lf 8043618171440365453450) (lf 94563637575724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288670369) (lf 1035933474525855808) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 134702926594110) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 7674728331454972461094) (lf 3522881) (lf 3522881))) (node (node (lf 15100813457) (lf 1116994970222805044) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 1026943867054456916) (lf 15638012101) (lf 15638012101)) (node (lf 131407076245678) (lf 114361021104136) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506545) (lf 8560262142076933308496) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1663115) (lf 918839882200645643) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 981894675969933366) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322191048) (lf 1130507969470382092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105589) (lf 7010456383720266088468) (lf 2105589) (lf 2105589))) (node (node (lf 29139004465171) (lf 981870486713974812) (lf 29139004465171) (lf 29139004465171)) (node (lf 105016045559979) (lf 1035930175722405946) (lf 105016045559979) (lf 105016045559979)) (node (lf 794655) (lf 138000521789476) (lf 794655) (lf 794655)) (node (lf 3490077) (lf 7674593220167616217120) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 8486367059599694495788) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1008916274136924232) (lf 15235326147) (lf 15235326147)) (node (lf 16577781927) (lf 1130531062570352702) (lf 16577781927) (lf 16577781927)) (node (lf 3178833) (lf 118759605272664) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 1026930672914726964) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 123152416637014) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 1071964470836232200) (lf 679987) (lf 679987)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 85769020735499) (lf 286739) (lf 286739)) (node (lf 3691372583) (lf 123151745466420) (lf 3691372583) (lf 3691372583)) (node (lf 121509793849541) (lf 1117015860944126048) (lf 121509793849541) (lf 121509793849541)) (node (lf 958565) (lf 7674512144379207122956) (lf 958565) (lf 958565))) (node (node (lf 647199) (lf 123151745449991) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 123151745466422) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 1103509461987557396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371))) (node (node (lf 14563942551) (lf 9150503880653881835548) (lf 14563942551) (lf 14563942551)) (node (lf 4362592311) (lf 8043699256020504772672) (lf 4362592311) (lf 4362592311)) (node (lf 9445746396616225063072) (lf 1130534359494672422) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375405) (lf 1044931881579905060) (lf 3375405) (lf 3375405))) (node (node (lf 253975) (lf 1116987273641639980) (lf 253975) (lf 253975)) (node (lf 1026932878649893058) (lf 1117004865827668044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108541542600) (lf 101164465094664) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244383) (lf 909834889216999492) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409359877) (lf 5771788299) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 1117018059967332404) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 16845766664) (lf 5436465227) (lf 5436465227)) (node (lf 16645021926) (lf 7674566187574735667212) (lf 16645021926) (lf 16645021926))) (node (node (lf 2214731789) (lf 1117012562409111559) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 1117018059967332406) (lf 105564995944592) (lf 105564995944592)) (node (lf 12691900407449987498056) (lf 1103472078994309146) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 936849887629803542) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 9150620974244193681436) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 1116998268757917760) (lf 1581121) (lf 1581121)) (node (lf 13134604253569890156580) (lf 138001864065092) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473723) (lf 882802295128490022) (lf 3473723) (lf 3473723))) (node (node (lf 10625756967207516209168) (lf 5637586996) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729796874309) (lf 9150621000632472748108) (lf 57729796874309) (lf 57729796874309)) (node (lf 909419) (lf 101166075904008) (lf 909419) (lf 909419)) (node (lf 3359083) (lf 8781695118660283990078) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 136348770959414) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 918839882200645686) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448841) (lf 1103469879031496716) (lf 5436448841) (lf 5436448841)) (node (lf 9445854497302812360920) (lf 7453367388276404027404) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570256915) (lf 8043555121041219354652) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 8043681238323460374586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020867820175514) (lf 138000521756704) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162391) (lf 882806692369694746) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 1026915279751790636) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 8265060189303468556360) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777123) (lf 134704134553680) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 8781587019075087368230) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 105558888153140) (lf 1335331) (lf 1335331)) (node (lf 128107668906181) (lf 1035953265466703956) (lf 128107668906181) (lf 128107668906181)) (node (lf 202317522337872) (lf 107764488110088) (lf 202317522337872) (lf 202317522337872)) (lf 3252619))) (node (node (node (lf 80999653353768227677749252) (lf 1008911876090232843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 109958276907062) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 1103500665357533196) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007277) (lf 7010483405318030360596) (lf 2007277) (lf 2007277))) (node (node (lf 10182836931262867980292) (lf 1116978477548355612) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 981886980462428218) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1103489671851704356) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 1071953479075741728) (lf 3244321) (lf 3244321))) (node (node (lf 121506572181645) (lf 8265042159511796252716) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1117002666804428872) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 1130531062973005892) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 936853187909517374) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 112155823800372) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 126450951569494) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 972891874627551240) (lf 2007267) (lf 2007267)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 94561490010123) (lf 1138821) (lf 1138821)) (node (lf 11678310562) (lf 136347495612468) (lf 11678310562) (lf 11678310562)) (node (lf 114912724033677) (lf 1117019159479009382) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 5682272791614206427148) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 7114227723) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 136347495612470) (lf 12819226795) (lf 12819226795)) (node (lf 5973401623) (lf 1130491477466808342) (lf 5973401623) (lf 5973401623)) (node (lf 3227907) (lf 8781587009179482718228) (lf 3227907) (lf 3227907))) (node (node (lf 14564139157) (lf 1026906483659030556) (lf 14564139157) (lf 14564139157)) (node (lf 34638576148511) (lf 105558888316992) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 1071957877390688292) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 8412724198492798189612) (lf 12819112095) (lf 12819112095)) (node (lf 1026932878448541828) (lf 1035940071327055948) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076604459) (lf 882787994900283400) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 1071964475802632260) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 7113965579) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 864793387331960886) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 138002265882632) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583256) (lf 828753600296828940) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 1117015860944044039) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 7379562422871689527354) (lf 3557187619) (lf 3557187619)) (node (lf 16711950553) (lf 138000521707546) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 6051252716781923729434) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 900814488306352172) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421873) (lf 981890278997311552) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132901) (lf 138002669371472) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277119) (lf 855785095410728998) (lf 3277119) (lf 3277119))) (node (node (lf 12953329823) (lf 125351036895284) (lf 12953329823) (lf 12953329823)) (node (lf 57729259970569) (lf 125351037157460) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960551) (lf 882796790993436680) (lf 7449960551) (lf 7449960551)) (node (lf 3506539) (lf 7969930296323065118788) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1138699) (lf 102260353220619) (lf 1138699) (lf 1138699)) (node (lf 164929764360204) (lf 1008911876090232886) (lf 164929764360204) (lf 164929764360204)) (node (lf 101553310987325458780586000) (lf 1103473177566429196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854496202495295672) (lf 8560199054298754662412) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161191059) (lf 900805692213329948) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 8265060181606887161914) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1130514567882424352) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 8560172040397571784730) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 8264979109117012951084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602263833815416992) (lf 109956934828104) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777063) (lf 138004682702958) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 7453340383171314171946) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 1035933474257109044) (lf 3422871587) (lf 3422871587)) (node (lf 58829174317131) (lf 136347495776340) (lf 58829174317131) (lf 58829174317131)) (node (lf 974965) (lf 127555697704968) (lf 974965) (lf 974965)) (lf 3449251))) (node (node (node (lf 95118293049477) (lf 1008916274136809483) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 1026932871938015286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 1130485979774369812) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 828753600833699860) (lf 1941693) (lf 1941693))) (node (node (lf 10537312389) (lf 9150422815860589019164) (lf 10537312389) (lf 10537312389)) (node (lf 9224218816401005428890) (lf 9150593969139103825978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 1103500666968145956) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 8560145022098342395936) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 8265060173910305767468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55530505183301) (lf 8412724213885960978504) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032805) (lf 1130534361910591562) (lf 8121032805) (lf 8121032805)) (node (lf 3473749) (lf 972885283463430212) (lf 3473749) (lf 3473749))) (node (node (lf 6778429477) (lf 1026932871938015284) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921925) (lf 1008926170412744794) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 1071975465952673800) (lf 2023651) (lf 2023651)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 1008900880973791243) (lf 1204363) (lf 1204363)) (node (lf 126455515504802) (lf 119853881704500) (lf 126455515504802) (lf 126455515504802)) (node (lf 130305886822541) (lf 138004682154094) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 123151745466379) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 119853881704502) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 134701986791446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 7674566193072293806102) (lf 3318163) (lf 3318163))) (node (node (lf 972878685320429716) (lf 8265123215508996046876) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691405487) (lf 1035933474257272896) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 1130531061228175402) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 7969930278730879074340) (lf 3506485) (lf 3506485))) (node (node (lf 855771900802187414) (lf 8486529189186280128556) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15503843529) (lf 9150566957436944203852) (lf 15503843529) (lf 15503843529)) (node (lf 1630363545428901930) (lf 936833390257324040) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391845) (lf 1071971072872398928) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 105557411676171) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649251) (lf 102260353220662) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 138003205521416) (lf 16040730831) (lf 16040730831)) (node (lf 141303956299961) (lf 8781415867995595816972) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879587985) (lf 1117018059967332363) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 8043645209526441345082) (lf 12550824083) (lf 12550824083)) (node (lf 6107586635) (lf 1130514567479771162) (lf 6107586635) (lf 6107586635)) (node (lf 3211535) (lf 7674566195271317061658) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 837764092583657516) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 1008911876761583680) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003056068993060733092) (lf 138004279984232) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 972878685722574886) (lf 3408193) (lf 3408193))) (node (node (lf 15100813469) (lf 864793387331960884) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745161) (lf 1008926169741606996) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040902830) (lf 972870983906312200) (lf 16040902830) (lf 16040902830)) (node (lf 3408241) (lf 8781623064364780814404) (lf 3408241) (lf 3408241)))) (node (node (node (lf 614411) (lf 102261695397899) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 1116998268757737526) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556937) (lf 134701986709516) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105595) (lf 5682272796012252938260) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 837755296490635292) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 1116994970223018042) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 1103509462792863776) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 6125057710773940551712) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 864785692227010604) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 1035937872303784008) (lf 6644392003) (lf 6644392003)) (node (lf 16040911075) (lf 1103500668712976446) (lf 16040911075) (lf 16040911075)) (node (lf 3342667) (lf 104465954111550) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 109956800512052) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 119853881704534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 909834881834975240) (lf 974931) (lf 974931)) (lf 3187075))) (node (node (node (lf 6346382602072256233604) (lf 981896874993221643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 5772050486) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1103473178103300116) (lf 6107586627) (lf 6107586627)) (node (lf 7986864191) (lf 936845489449074708) (lf 7986864191) (lf 7986864191))) (node (node (lf 10256777031044682629126) (lf 8265006121918684200988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107357) (lf 900825484228100160) (lf 12685107357) (lf 12685107357)) (node (lf 141302345441489) (lf 134701986922534) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408169) (lf 828753601907441700) (lf 3408169) (lf 3408169))) (node (node (lf 2214846491) (lf 1008900880974118956) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 8486529204579442917448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032777) (lf 1103509466550960216) (lf 8121032777) (lf 8121032777)) (node (lf 3277145) (lf 1071971072335528016) (lf 3277145) (lf 3277145))) (node (node (lf 125905692565637) (lf 5772050484) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 1035947768177016922) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403)) (lf 837755296490422283))))) (node (node (node (node (node (lf 548869) (lf 1008892084880637963) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 7114227764) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301387) (lf 9150612004428334268512) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224480056518695862450) (lf 7010429357724455305228) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253969) (lf 1117004867103031372) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 7114227766) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 138001058529300) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018049) (lf 1044936278552674324) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416376981) (lf 8486403079600620503068) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 9150485886046581620800) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214430691488) (lf 1130507971215212582) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195179) (lf 882802294994272292) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 1026915279752052780) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 1008918473160163404) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 1130534363923857512) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490139) (lf 972881985465417790) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 3624304651) (lf 1597603) (lf 1597603)) (node (lf 162734700544036) (lf 1117015860944044084) (lf 162734700544036) (lf 162734700544036)) (node (lf 8707854107422429315212) (lf 137999849668616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 6051252709085342334988) (lf 7986798647) (lf 7986798647))) (node (node (lf 927837191354318986) (lf 1026940568519524363) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 97318457409680) (lf 1117015860944044086) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769429) (lf 1130531059885998102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 936845489583292438) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 1008892085552283676) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 1026926274868330560) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 134702926528574) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 7674611237864660615206) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884652048) (lf 105557411676212) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15436726466) (lf 8486529206778466173004) (lf 15436726466) (lf 15436726466)) (node (lf 130307430383788) (lf 101165807435784) (lf 130307430383788) (lf 130307430383788)) (node (lf 3359079) (lf 7969930293024530235454) (lf 3359079) (lf 3359079)))) (node (node (node (lf 882795696851353733) (lf 123151745204235) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 837765199679471754) (lf 102261695397942) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465229) (lf 1130484879725854732) (lf 5436465229) (lf 5436465229)) (node (lf 141303956185273) (lf 909828289194442764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 136348770959466) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 7527172404258653405242) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 1130494776672829472) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 7674611231267590848538) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539877081226) (lf 94563771793452) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 9150620994035402981440) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012188368994) (lf 138001461477438) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3547567) (lf 7969876236634862157862) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 900825483422728244) (lf 15101075617) (lf 15101075617)) (node (lf 14564335817) (lf 1035951066443415636) (lf 14564335817) (lf 14564335817)) (node (lf 7449944145) (lf 118759067680776) (lf 7449944145) (lf 7449944145)) (node (lf 3539313) (lf 8781623070961850581072) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1155085) (lf 105558888153095) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1008916274136809526) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 1130514566540247052) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105581) (lf 7674539170375017906196) (lf 2105581) (lf 2105581))) (node (node (lf 46732801122323) (lf 1008892084880850972) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276715) (lf 102261695627322) (lf 105015911276715) (lf 105015911276715)) (node (lf 745559) (lf 134702523777060) (lf 745559) (lf 745559)) (node (lf 3522845) (lf 8560036935707285307424) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 9150449846254446313516) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 1026930672914841672) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 1130534361105285182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 127555698294888) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 1035937872303685684) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1117015860944044118) (lf 120410282221763) (lf 120410282221763)) (node (lf 13651122103079349665842) (lf 936859778536783880) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 1116978477548142599) (lf 548883) (lf 548883)) (node (lf 6912663591) (lf 125351037157428) (lf 6912663591) (lf 6912663591)) (node (lf 112713566560397) (lf 1035953265735155812) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 7969660049559096819724) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 123151745449995) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 125351037157430) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 1130531059751780372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 14564139159) (lf 85769021194268) (lf 14564139159) (lf 14564139159)) (node (lf 4362592303) (lf 8265060184905422045248) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 134701986955306) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 855785095276511268) (lf 3391789) (lf 3391789))) (node (node (lf 516127) (lf 8265123224305089069100) (lf 516127) (lf 516127)) (node (lf 918844288368394372) (lf 981896874993303628) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093896) (lf 96766955520008) (lf 136355080093896) (lf 136355080093896)) (node (lf 3277151) (lf 936856486981271620) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 119852807651339) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 126450951569460) (lf 58827831877675) (lf 58827831877675)) (node (lf 663631) (lf 16443179016) (lf 663631) (lf 663631)) (node (lf 2039929) (lf 7969714092754625363980) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 126450951569462) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987481672) (lf 1130493676758532122) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326217) (lf 1044936278686892054) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1116978477548781596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369022) (lf 8265123235300205346880) (lf 21475369022) (lf 21475369022)) (node (lf 13134604255219358924836) (lf 138002266718282) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506491) (lf 936845490657034278) (lf 3506491) (lf 3506491))) (node (node (lf 10805829789) (lf 5771804724) (lf 10805829789) (lf 10805829789)) (node (lf 44535120437257) (lf 1117004865827848268) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 936838887815544840) (lf 7449960495) (lf 7449960495)) (node (lf 3391851) (lf 7674755369545411149892) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4899020805) (lf 864793387331960843) (lf 4899020805) (lf 4899020805)) (node (lf 164929764409380) (lf 105558753935414) (lf 164929764409380) (lf 164929764409380)) (node (lf 6510223437) (lf 1130491476795719692) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360888) (lf 7674728317161321299980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 8486276978811053899804) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 8265042167208377647162) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224362949183415074970) (lf 138001058627616) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 936849887898239002) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1035922479140749356) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 8486421118188385828936) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257891) (lf 134704671424600) (lf 15638257891) (lf 15638257891)) (node (lf 3342661) (lf 8781695105466144456742) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 981890277923356724) (lf 2617548835) (lf 2617548835)) (node (lf 128107668971721) (lf 1117018059967332436) (lf 128107668971721) (lf 128107668971721)) (node (lf 24696963152) (lf 111063023042568) (lf 24696963152) (lf 24696963152)) (lf 3375481))) (node (node (node (lf 81000833945388945089052676) (lf 1035933476740448320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1117002666804314166) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 1044912087216488460) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007261) (lf 7674566191972782178324) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046450943836164) (lf 7084387479601361141788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 9150566947541339553850) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288977) (lf 1103492970386636836) (lf 6510288977) (lf 6510288977)) (node (lf 3277089) (lf 882806692772347936) (lf 3277089) (lf 3277089))) (node (node (lf 6936696433977169445004) (lf 8486403088396713525292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 8265123239698251857992) (lf 15235375299) (lf 15235375299)) (node (lf 8121032807) (lf 1130534361507938372) (lf 8121032807) (lf 8121032807)) (node (lf 3375445) (lf 972881984928546878) (lf 3375445) (lf 3375445))) (node (node (lf 29140078338083) (lf 112155958018100) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300426) (lf 136347495776342) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007251) (lf 1044949469739221000) (lf 2007251) (lf 2007251)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 94561624227851) (lf 1204357) (lf 1204357)) (node (lf 126455515504802) (lf 1008926169741606964) (lf 126455515504802) (lf 126455515504802)) (node (lf 121510062301325) (lf 137998776573974) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 136347495596043) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1008926169741606966) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 5903651740395191353366) (lf 3252619) (lf 3252619))) (node (node (lf 14564139169) (lf 1035913683047989276) (lf 14564139169) (lf 14564139169)) (node (lf 4228341815) (lf 981890277923520576) (lf 4228341815) (lf 4228341815)) (node (lf 7181459523) (lf 1130514568553513002) (lf 7181459523) (lf 7181459523)) (node (lf 3391797) (lf 7674701308757696561188) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 8486511174787770613804) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649892996) (lf 1117004865827684428) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 58830516477995) (lf 936831191234035720) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490145) (lf 936859785516154954) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 136347495333899) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 900822184887795766) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 909391) (lf 134704133701640) (lf 909391) (lf 909391)) (node (lf 1693419988130267224) (lf 7674593209172499939340) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805715085) (lf 1117015860944044043) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 7527136375461634375738) (lf 3557187603) (lf 3557187603)) (node (lf 16711885001) (lf 134702523695130) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 6125039693076896153626) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 94563771777068) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 9150566950839874437184) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 138003206242392) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309887) (lf 882806693175001126) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454623) (lf 126450682740788) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333810761) (lf 126450683002964) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076833871) (lf 936839987327189000) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539307) (lf 8560226106682844512324) (lf 3539307) (lf 3539307)))) (node (node (node (lf 106507) (lf 981886979388424203) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1026926274868150326) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 1130494775330652172) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056411) (lf 8781559983183671934988) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 85767678754844) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 918836585679126586) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1103496268653133856) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 7674755346455666966554) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305586188) (lf 9150422824656682041388) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 981894675970031688) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1130511271360757822) (lf 16577798375) (lf 16577798375)) (node (lf 3244363) (lf 7674728333653995716650) (lf 3244363) (lf 3244363))) (node (node (lf 3422904355) (lf 105560230330420) (lf 3422904355) (lf 3422904355)) (node (lf 58829040083011) (lf 1008926169741606998) (lf 58829040083011) (lf 58829040083011)) (node (lf 958563) (lf 130854232637448) (lf 958563) (lf 958563)) (lf 3473785))) (node (node (node (lf 112710479093893) (lf 1026930672914726923) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 1035940071326974006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 1130488178797658132) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 7674593213570546450452) (lf 1810621) (lf 1810621))) (node (node (lf 85771907383428) (lf 7379562406379015110684) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 9150611983537613340730) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401054597152) (lf 1103509463061299236) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227943) (lf 8560172043696106668064) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 9150503889449974857772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 8486511190180933402696) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258185) (lf 1103500669920936016) (lf 7047258185) (lf 7047258185)) (node (lf 3490133) (lf 1044942877501489220) (lf 3490133) (lf 3490133))) (node (node (lf 29140078338053) (lf 1035940071326974004) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388921869) (lf 9150593986731289870426) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635)) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 1026915279751708683) (lf 1335435) (lf 1335435)) (node (lf 2617548809) (lf 1117012562409111604) (lf 2617548809) (lf 2617548809)) (node (lf 8707854109071898132676) (lf 137998775795720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 7010456379322219577356) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 7114244107) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 1117012562409111606) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 138000521674774) (lf 53332287348809) (lf 53332287348809)) (node (lf 3416479) (lf 7969714098252183502870) (lf 3416479) (lf 3416479))) (node (node (lf 118759605059732) (lf 981870487788011548) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691405471) (lf 105560230494272) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 1130534359763107882) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 8560226089090658467876) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 9150611975841031946284) (lf 1318945) (lf 1318945)) (node (lf 13826064578) (lf 8412724216084984234060) (lf 13826064578) (lf 13826064578)) (node (lf 1630361895557480490) (lf 1044919782924828680) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424613) (lf 1071975470918910040) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 109960491499574) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 981886979388424246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695947) (lf 134705744510984) (lf 1695947) (lf 1695947)) (node (lf 136905775456473) (lf 882802293383659532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14027071633) (lf 1117018061242564708) (lf 14027071633) (lf 14027071633)) (node (lf 102266595197074) (lf 8265006138411358617658) (lf 102266595197074) (lf 102266595197074)) (node (lf 6107521051) (lf 1130517866014703642) (lf 6107521051) (lf 6107521051)) (node (lf 3244303) (lf 6125057707475405668378) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 864785690750533676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744817) (lf 8486529200181396406336) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074083391570215076) (lf 130853695823982) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 1044936279760633894) (lf 3440961) (lf 3440961))) (node (node (lf 106113677893777) (lf 900822184887795764) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101532535098593320968) (lf 1035947767908483156) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 131407076245678) (lf 12349472776) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441009) (lf 7969930299621600002122) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1155211) (lf 1116994970222804999) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 918844280247222326) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724066449) (lf 138000521592844) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056429) (lf 6051225691885624573972) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 864776894657511452) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 981886979388653626) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510305367) (lf 1130534359092019232) (lf 6510305367) (lf 6510305367)) (node (lf 3326235) (lf 8560027928508030550048) (lf 3326235) (lf 3326235))) (node (node (lf 121506572230805) (lf 8043645201829859950636) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 109958277005384) (lf 1614019) (lf 1614019)) (node (lf 15504007335) (lf 1130522266477199422) (lf 15504007335) (lf 15504007335)) (node (lf 3375437) (lf 107764488994884) (lf 3375437) (lf 3375437))) (node (node (lf 12013838499) (lf 109956934729780) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1117012562409111638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 936856480001851400) (lf 974899) (lf 974899)) (lf 3219847))) (node (node (node (lf 7526974222789667537028) (lf 1008918473160097803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 119852807913526) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 1130494775867523092) (lf 6107586579) (lf 6107586579)) (node (lf 974911) (lf 972874286468104212) (lf 974911) (lf 974911))) (node (node (lf 10256777044239291965446) (lf 8412580074508629049372) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559213) (lf 900825484362317888) (lf 12953559213) (lf 12953559213)) (node (lf 123709622460577) (lf 138000521805862) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424553) (lf 7674593222366639472676) (lf 3424553) (lf 3424553))) (node (node (lf 2214846487) (lf 94565114216492) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 9150611991234194735176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 991337) (lf 1103512765085892696) (lf 991337) (lf 991337)) (node (lf 3359067) (lf 1044953872617767000) (lf 3359067) (lf 3359067))) (node (node (lf 94569074278532) (lf 119852807913524) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 9150621008329054142554) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056371) (lf 6124985642184786214924) (lf 2056371) (lf 2056371)) (lf 918820090991050763))))) (node (node (node (node (node (lf 155659) (lf 1026906483658555403) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 136347495596084) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 1035951066711900256) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157))) (node (node (lf 385041) (lf 5772050443) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 136347495596086) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1130507970007253012) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248821441) (lf 1071957876316946452) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563860629) (lf 9150485866255372320796) (lf 14563860629) (lf 14563860629)) (node (lf 4362592315) (lf 918839882737614912) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214430625952) (lf 1130514568285077542) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244331) (lf 936845490522816548) (lf 3244331) (lf 3244331))) (node (node (lf 253979) (lf 1035922479141011500) (lf 253979) (lf 253979)) (node (lf 125907571875973) (lf 1035940071327039564) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 666609712007053320) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539291) (lf 1044939579503476798) (lf 3539291) (lf 3539291)))) (node (node (node (lf 873787397950750852) (lf 102258474123275) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 162734700527624) (lf 1035953265466703924) (lf 162734700527624) (lf 162734700527624)) (node (lf 8707854109071898083468) (lf 138000118136840) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986667575) (lf 6272613637970259607564) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 119853881704459) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1035953265466703926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 1130534358420930582) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 972874286602321942) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 1035933474257289280) (lf 105565935485086) (lf 105565935485086)) (node (lf 13134604255219359170628) (lf 138001461411902) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391803) (lf 101166882275366) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225564) (lf 109955995058228) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1646665) (lf 9150611993433217990732) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1044923081459761160) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 8560226103384309628990) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 125353654517814) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1116994970222805046) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 1130485979237498892) (lf 6510223439) (lf 6510223439)) (node (lf 141303956054201) (lf 936849886958714892) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812127763) (lf 774704901438930972) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 900822185693216826) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1126020867820241098) (lf 1130496975696117792) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227925) (lf 855780696558911514) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 981879282806997036) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 1116998268758081600) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798886) (lf 134703329247300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 7969930279830390702118) (lf 3178821) (lf 3178821))) (node (node (lf 123708011454609) (lf 918839882200645684) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638077641) (lf 123152416637012) (lf 15638077641) (lf 15638077641)) (node (lf 202317522337872) (lf 127555160834056) (lf 202317522337872) (lf 202317522337872)) (node (lf 3359091) (lf 8781695132953935151192) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42334217707533) (lf 105558888153099) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 1026930672914726966) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 1103496267310956556) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105565) (lf 6051252713483388846100) (lf 2105565) (lf 2105565))) (node (node (lf 46732801187861) (lf 1026906483658768412) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 1116994970223034426) (lf 105015911276699) (lf 105015911276699)) (node (lf 712783) (lf 138001058660388) (lf 712783) (lf 712783)) (node (lf 3178785) (lf 936845490254381088) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682637) (lf 900814489111822380) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 1035937872303800392) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1103500669115629636) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 130854233178222) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 109958276907060) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 125351439925334) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 972888576092618760) (lf 2023669) (lf 2023669)) (lf 3473789)))) (node (node (node (node (lf 548899) (lf 1116978477548142603) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 126450683002932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 9150621013826612281444) (lf 130305886871693) (lf 130305886871693)) (node (lf 958517) (lf 8559955859918876213260) (lf 958517) (lf 958517))) (node (node (lf 81605370723245044590002182) (lf 125351037141003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 126450683002934) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 1130534358286712852) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 7969930269934786052116) (lf 3195139) (lf 3195139))) (node (node (lf 12416458901) (lf 1116978477548601372) (lf 12416458901) (lf 12416458901)) (node (lf 4362592287) (lf 8412634137495366893632) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 138000521838634) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 936849888569327652) (lf 3457325) (lf 3457325))) (node (node (lf 10805829787) (lf 981879283881033772) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 1008918473160179788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080077512) (lf 936830091722391560) (lf 136355080077512) (lf 136355080077512)) (node (lf 3318163) (lf 972885284000301124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 123154631229492) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1117019159478976564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 16845832200) (lf 7449747535) (lf 7449747535)) (node (lf 13872496543863466164312) (lf 7453223273088327909388) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731785) (lf 1117012563684425818) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 1117019159478976566) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 1130494776270176282) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 1071957876451164182) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 94561624293420) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028256) (lf 8412697187890150195264) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 114361021407312) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 972874287676063782) (lf 3522875) (lf 3522875))) (node (node (lf 106113677910173) (lf 119852807667764) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745221) (lf 119852807929940) (lf 57730333745221) (lf 57730333745221)) (node (lf 909415) (lf 96768163627016) (lf 909415) (lf 909415)) (node (lf 3441003) (lf 7969903274725300846660) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4899086345) (lf 918836583665713163) (lf 4899086345) (lf 4899086345)) (node (lf 164929764409356) (lf 105558888153142) (lf 164929764409356) (lf 164929764409356)) (node (lf 5436448785) (lf 1103472078054785036) (lf 5436448785) (lf 5436448785)) (node (lf 9445854497302812229816) (lf 8560172032700990390284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094675) (lf 9150359765465805717532) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 8486403096093294919738) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126020317460381850) (lf 1130507970812559392) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 7674701303260138422298) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1116987273641377836) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 918844282260521032) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726957799) (lf 134705745166440) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424585) (lf 101166882308138) (lf 3424585) (lf 3424585))) (node (node (lf 2885984291) (lf 1008911876090232884) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874766045380) (lf 126450951569492) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 202317522337872) (lf 114361557975048) (lf 202317522337872) (lf 202317522337872)) (lf 3408249))) (node (node (node (lf 81000834017446539126980612) (lf 105560230330379) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 981896874993221686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1103509461450686476) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 7674584206371291693076) (lf 2007229) (lf 2007229))) (node (node (lf 10182981059645083369476) (lf 8264979100320919928860) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029082) (lf 8412724206189379584058) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288929) (lf 1130514568150859812) (lf 6510288929) (lf 6510288929)) (node (lf 3326241) (lf 936849888300892192) (lf 3326241) (lf 3326241))) (node (node (lf 8117288054694580748428) (lf 900814490588217388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 981894677043822664) (lf 1613893) (lf 1613893)) (node (lf 7047274569) (lf 1103496271471706186) (lf 7047274569) (lf 7047274569)) (node (lf 3391829) (lf 1044939578966605886) (lf 3391829) (lf 3391829))) (node (node (lf 3557138469) (lf 981896874993221684) (lf 3557138469) (lf 3557138469)) (node (lf 981897982089117834) (lf 8412724223781565628506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 1071971067906097160) (lf 2007219) (lf 2007219)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 864785690750451723) (lf 1335429) (lf 1335429)) (node (lf 15436406946) (lf 1026940568519524404) (lf 15436406946) (lf 15436406946)) (node (lf 130306155323533) (lf 16845766773) (lf 130306155323533) (lf 130306155323533)) (node (lf 991351) (lf 6051225687487578062860) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 136348770959444) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1026940568519524406) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 1130494776001740822) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 6051225692985136201750) (lf 3260675) (lf 3260675))) (node (node (lf 101165808402580) (lf 85769021210652) (lf 101165808402580) (lf 101165808402580)) (node (lf 4228309023) (lf 1008911876090396736) (lf 4228309023) (lf 4228309023)) (node (lf 7181459491) (lf 1130517867088445482) (lf 7181459491) (lf 7181459491)) (node (lf 3424565) (lf 8560145024297365651492) (lf 3424565) (lf 3424565))) (node (node (lf 12819095707) (lf 1008900881645305900) (lf 12819095707) (lf 12819095707)) (node (lf 13893181635) (lf 8265123241897275113548) (lf 13893181635) (lf 13893181635)) (node (lf 1630363545429098570) (lf 101165404733448) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3514795) (lf 972891881070067792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 136348770959412) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 918836583665713206) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 138002668584968) (lf 14027448523) (lf 14027448523)) (node (lf 141303956300009) (lf 7010528436916257636364) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879456909) (lf 1117015862219309152) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 864793388674187322) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007624) (lf 138001058578458) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 6272613645666841002010) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 1008900880973856812) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389089) (lf 8412724209487914467392) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074085041039229124) (lf 127555160940648) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 7113982004) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852041) (lf 7114244180) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927759) (lf 972868784883023880) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 8781587035567761784900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 221195) (lf 981886982677020730) (lf 221195) (lf 221195)) (node (lf 103915728511147) (lf 1035933474257109046) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573325) (lf 1103475376589717516) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056379) (lf 7969930265536739541004) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 1026906483658752028) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1008908577555513402) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1130517866417356832) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 7969930273233320935450) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 7379562415175108132908) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1008916274136907848) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 1130514569895690302) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260747) (lf 7969876238833885413418) (lf 3260747) (lf 3260747))) (node (node (lf 6644129827) (lf 1116998268757737524) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 1026940568519524438) (lf 58829979623499) (lf 58829979623499)) (node (lf 958547) (lf 882809985133166600) (lf 958547) (lf 958547)) (lf 3506553))) (node (node (node (lf 112711552835717) (lf 1117002668079775816) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 112157300195382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 1130491477332590612) (lf 5704933395) (lf 5704933395)) (node (lf 9445858999802391134396) (lf 7674611227969055965204) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1237015) (lf 864776896133988380) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 9150620990736868098106) (lf 12953559227) (lf 12953559227)) (node (lf 123709890961617) (lf 1130534359360454692) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260711) (lf 7969930276531855818784) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 94563772039212) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042086981) (lf 1008916274808094792) (lf 55531042086981) (lf 55531042086981)) (node (lf 860261) (lf 1103509466014089296) (lf 860261) (lf 860261)) (node (lf 3539285) (lf 972891880533196880) (lf 3539285) (lf 3539285))) (node (node (lf 55528894341157) (lf 112157300195380) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1026940568922259546) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603)) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 94565113888779) (lf 1597579) (lf 1597579)) (node (lf 7046750245) (lf 1026943867054456884) (lf 7046750245) (lf 7046750245)) (node (lf 8117504253868195217548) (lf 137999044263944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974951) (lf 7453178237092054122508) (lf 974951) (lf 974951))) (node (node (lf 1433759) (lf 136347495612427) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 1026943867054456886) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1130507970141470742) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 828753600967917590) (lf 3449251) (lf 3449251))) (node (node (lf 118759605141654) (lf 9150566931048665137180) (lf 118759605141654) (lf 118759605141654)) (node (lf 864796144299262110) (lf 1116998268757901376) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007363) (lf 12349472885) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 8781695104366632828964) (lf 3359031) (lf 3359031))) (node (node (lf 35736342732817) (lf 9150620983040286703660) (lf 35736342732817) (lf 35736342732817)) (node (lf 126457663258818) (lf 8486511192379956658252) (lf 126457663258818) (lf 126457663258818)) (node (lf 15906676941) (lf 738678302235164680) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 1071984267011932264) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 112155286749191) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 1008908577555300406) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 138004279394312) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456441) (lf 909823891147931660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027202705) (lf 126450951569419) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 8412580091001303466042) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 1130534358689366042) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 8560027925209495666714) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 900814488306368556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171377) (lf 1026926275271098432) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 134706147754094) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473729) (lf 1071957877524906022) (lf 3473729) (lf 3473729))) (node (node (lf 123705863938193) (lf 1008908577555300404) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027399365) (lf 119853881704532) (lf 14027399365) (lf 14027399365)) (node (lf 16040706222) (lf 104465416306696) (lf 16040706222) (lf 16040706222)) (node (lf 3457393) (lf 8560226109981379395658) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1269899) (lf 1116994970222805003) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 109956800512054) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 134702523580428) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056413) (lf 6125012668180596998164) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 900805692213346332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814563866) (lf 1008908577555529786) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794715) (lf 1130496975964553252) (lf 794715) (lf 794715)) (node (lf 3440925) (lf 792724804620042272) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 8265006130714777223212) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 1117002666804412488) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 1044939575007182910) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 111063023878218) (lf 3457357) (lf 3457357))) (node (node (lf 15235063971) (lf 981894675969933364) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1026943867054456918) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 972885277557686280) (lf 811091) (lf 811091)) (lf 3375485))) (node (node (node (lf 7527046280383705464964) (lf 112157300195339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 123151745450038) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1103475377126588436) (lf 14698569923) (lf 14698569923)) (node (lf 909375) (lf 1044931880506163220) (lf 909375) (lf 909375))) (node (node (lf 10671546515) (lf 8486367050803601473564) (lf 10671546515) (lf 10671546515)) (node (lf 12953559197) (lf 8265042170506912530496) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 101166210785318) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457321) (lf 7453250307880231714852) (lf 3457321) (lf 3457321))) (node (node (lf 4228128799) (lf 1116987273641623596) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 1035937872572366920) (lf 125907571876035) (lf 125907571876035)) (node (lf 860233) (lf 1130534362850115672) (lf 860233) (lf 860233)) (node (lf 3391835) (lf 1071975470382039128) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642914) (lf 123151745450036) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 1117012562409242714) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 6272559594774731063308) (lf 1859795) (lf 1859795)) (lf 85767544340491))))))
set_option maxRecDepth 524288 in
private def p31809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139457245e98bd22fea830c60f056207bc8504bfb8caa436c54d469d8c2e18c22f4d0d70cae0adc2f481eb0d3a0c8460c90a113a91a762f4869d1a8a2fec65b819320ce41648398021002a41bc0fe4bfba0c2065c65b4be78b02159234ec6230caa0b4486f869d21b11dfe13281768e4b1f8c3bf45e98c460adc86290e30c1e0b7439287290fde1f4c389872305820b2c0f9820d21be17a42fc865d17ce439432a8bfb09ca2faa5f3c65517ee13945f350e58b0214e2871c65521b3286c2728a10a18b188c304869d21b218c43e787e30e4e4312870c3c708cd43662f485f90cba159c2bc853914511a7630482b70d39435e86c82b721ad437e32a90dd97fe13945f650db89ca2a4286cc9b70562435e16e87250fde1ce419647d18fa61f4286ac6c1011d1dbe3f1876ea1a7183c15882c2a1a30ac416050cf9aae10cc6b250cd80be195c12182410042027c39050cb831e41ca465c1951195431e02f86550cae431a864c05f0caa195c014802b18c6321c863c0cf02b6050a862c2b7062a0b72861c43b0b7d1b1636287dd0d4d4306658859319753fc67f88c1ea17f10ec05250a38862428a85ec197065142ee14d85bea173033c82c50b783b207f2823c0930132411a63ad0b718ea31140a48c4898eb053c0a58c74a16f31dc654814d189942ce30790b2a16b195c1688320a1670ac485045b780961afc37b808f0b6e083a858c231011e41a438247038fb61c0a857c0a101460ca2856c65520323452855c7cb0de942a607c8c98a14f1bac354c7cb0d51429632a90191865428e80c8d06a1430b0481982dca13f1fbc3925037a06e18c284ec49317b5426e3ee86b09fc7179432c8fe30f8d42667e88798a0a317948288798a12f00ec03d46f38de642563ee8704a12707041a950918d721f6c35746f9886e1be2847c6bd011d1be602e86550df142360108244a10741cc665504b8caa10cc80c8d2c9197017c82547578d9e03e2102c757040a420a34ac65703260ca2102d06f040a0a5c330865f0cae195434a8329042602640508197004a07640b983ef199632cc62e8ce31a1e34b40a584bd0492232a3abc297207a1d5a841c6610cb6195c841819306a60c82845d087011d4216842808ea1131f2c36750878d9e1f2c35e50858d7e404c07c508180ae016465846cb8fb61b2a348c0490d21412604790490d491d5e3ab907f852e084a3abc6610cba0a5c02e907f04e2354c32a8017004a420c04980a102f201fc03d83ef07e2051c687802120b201648408cb31a5a031c21a84bd0b260f7c3ab81288db71edc36d5083852e416a840c2970cae0ca40cc8c9ca0ff195c0f08244a0fb0cac0d1507b8cae0cd4190507985260ca283bc28d20b541d60c180f8a0e7056483146f18fb61bc2838c7dd0dad41be330865d0cae09d413c8061052641b60ed8244a0d7195480c50698fba1aea833c1930cae0a3419d83248eaf1b6c3db8756a0cb1b9c0d2468d818e012434650638cae19540a0c05f0281323e647814b00ba31c2830c6610cb6195c190905f86520a341a9505d81260a8234ac65703260cdc1924691818e023c346c6b90d761af434686910d2a1b9c36b86cf034a04a426e80faa0b7195c1945059832e1c8282bc6cb0fb61a9282ac6e920a71f7436250518fde1f1a102c65700c2081237cc40907d91a6e34d86f8a09f1fc43d6c7e30f59412e32b865520950816149824083ff07fc00b8204a09b017c825c0d5028941263ed86b8991f051c0a4814b191e31c4823c03900f5411632a8431208740646b94d538cae0c846a983351a81410604a8328a07f0a5c81ec1d904251efe2e486a18d421efa81dc35d074140e600c802503f91fb630f87df8d021a8e3f686a30f9b1f7c32c47218cae1954191c05f02890c86191809f06411a7616e87250e4e1a8c34e87130f9a1c841608631043e0b2a819d0330e4907960f181e50c0906f617f84db037940de3e787158fc61c5281ac741065d1c7e39c87178fde1c7a34fc717065e1a7c39e50338fde1c4a818c2c3200b196480287168c67182431947c98f921792817c6df0ee31f4c3b8476d8eda1df63f7877ca05b195c17782f1057208fa815c7d30e2d40a626d8071037e05ca0dec1bd00e205ca813c2ff0ced4096149823c88db0a4411f446388c6025c23650238c1a12642388488a0430054011838ca03f07740ed9016a03b0bbc80b806103b60a4c11f501b86ca13fa80cc063087a0d941f746538d06194a179c65705f20bca80bc65705e5405617e8676a0271edc3685011887a403e1cf900d8a9a1554302500b813a009a804c60b0a5a401e32c879d200b1f4c3f241df83ba077c3025003887a0e72800c64b0c520e927ffc6850ca53ff631486509ff7008c07a47898fb61e227fcc6110ca53fde1548ff5813e07227f9c0bb06860aa22e0c28f0b8113fe031843d07d113e627f84f90ced3fc625e8c329fd7018c1af8fea9fdf10e41df8fed86ba0e7a7f5c403086e0fa27f4c659065a1f843f1873a9fcf136c18086769fcb136c33b4fe38fde1f7a7f0c3d70b353f7e30486310a523f763e7879b8fc61e6a7edc24d1fb3196438787c10fcd3f5e26b86769fab0f5c2604fd388b211840524fd18fde1fb27e7c6090c3a18ca7e6c6090c661774160421b83c20a4410d4fcb841a0892317c6090c5d3f2622584511745) (ReplayFast.packedGroup 6 0x41f489387b718aa1ad403546b1a1e6432c0d190f10dda446c3db8c7d0d6a431c0358c548457028404f91170d62346c11546b180b2016c856422ba22e0c242da818f032e05e4023822b1a26331c0578c47011e1af435887cb00061d5a623d1170142027c14385bf1a391ac62da818f222e331c057830902f2024c04f8099008e195432b86b90d7a1f6c3e586af0dce1b3c07c8c4701820cac0a18d0f028e0a8463b824700d508ae35883090b6a065c0bc80470456000c86480f904fe422a115c6b1061216d40cb8179013e026402386550cae08ac0a18021018203e436887b70d7e023c13f8281042a15846b246b181521ac2115c18f045644ec0cb822b20da051c18485b5031e05e4023808f0d721af43ed87cb0dce1b3c07e8cdf199541b613f8d268457051c0cb81790142027c023822b0d6231dc047827f050216fc6b24c77861216d40c78179008e1ae435e87db0f961b9c36780f901fa030c63b8cdf89c2069263bcc4d218e31da358c1230bd2063c050809f015e02c466b8c4d0df2337c669422b828e445c09185e9031e05e4023806501521ac4123822b0492023c35c87db0dce41b40ec90fb03f91ac6054819702f20284023806b221e1ac41d387dd0d76023c13f82811aca15841d14c738ac2170a184c3d5031e065c0bc80a1013e026402386550cae31cc8658d05198a428c879913d19f243341228247004200940a183ef028e341c02d83090fba1ac40358c55224e33f2184c6bb0dd2023c18481a2a27b0f5409185e90142027c8358d070b2644de2df8d0aa1e700a40158c55218e31f286dc047005e0ecc02850a38caa428a639c0a1013e31cc68dc4350b7e4112677c2871a39337e2c990f2994b195480c8cee98e731cc88b818f032e05e4050809f0132011c32a865704260084012814307de051c6698d571a2a02bc02c827f011e1ae43ed86e70616068a639d117024617a404f8c730b26329466f82230432156468d4ca5813e40f2639c09f042608640ec856119ee15641118d848b6b232c64e88cb07aa325c88b8c99024617a4050809f0132195457290c504323254012822307de329465085530b26329a1eac18f032e232c0bc80a1013e011c1ea85b51926327c0578283226a31cc89b808f0d7a1f2c37a821d192a444464c81d1041e15042e190da98e7232c64e85b5831e31cc2da913b815e332a2dacc7307aa065c09185e9031e05e4050809f008e08746938ccb0e6a16d43db86d10dda41f48998c46a27310d482251338caa195c1838a3ca0fb1bb436881790132011c32a865701f203f406084dd0286051c0d24c73813e024c154818f043a435c050809f065631cc83e91330b7e19fc67b5133a222028404f85bf21eb19fc68e4cc3998e444466150d78126027c05780a91986435c626507d87aa048c2f4818f02f2028404f80470b6a1edc36886ed21ea311e0bc8099008e195432b8c4698e70f5409185e9031e065c0bc80a1013e026402386550cae333c67480af2222344c2da87b70da21bb4623c0f90346030489943d5824617a40cb80a1013e19541ea82c9043a349c67491111a2616fc6b2877f8b2640646ab43d5832e232c83e88cb0efe311c0149135032e327c141818f192602bc0bc8047013e44dc04786bb0fba1a3c35c87db0dce1abc09185e90126026432a865704120f540a18147034601ac195824705410f56465818f1926028404c86550046030406783ef002231cc65083d5029e01b23bfc8cb226a065c64f8283031e324c0578179008e027c89b808f0d721f6c37390c7043a32543bf9096a26f016402a8c99224e311a89ac655086240646505133828e050a83ecd27059232723bfc147031e232c0bc8c95192641f43bf506d82f2024c04f86610cba09dc661907d054116d613e81d100b21afc37b808f041e15042da85c3208941a605380af015232a4624834304ca0aaa671d0890db11e3e008808f20d21a3a384c78f0e111cd632b8ce31a1e018483646c183a21b0418c82d70cfe449465f46c18e621cd43e5878f0dea1b04107808f0a8210d42e09044a25f44bc65f511183b64442898c0a308d544be16b8d1ca25b0fbc696474b8f961d2a895c1db04e944a619a82a8a24f017432b82590481449614785bea247424404751218076097c88fc1db03f9447635d808ea19702bc0548cc52196315288dc0c5018632bc4658c96a233343c16b8d26a22f018486f5115816e0a82889c1470296425c63051118cae018412a8242a16f00fc85b510f808e02a40358051221b1aa4359510b818e03e2884c2d7045d441e1468324a20b16fc6a05103813e43ba880c059045d1a76304869ca1ff0a3413850fd8e42033c0bb50fb80be198432f86550cae005401f803b028605140c78176a1f30c1c19650f78512091286fc65721bd43d633f90f38b7e3372393c7e30e4d43c602380af02fa068c07c90890dd543be04982a8a1db02dc86b50eb81760aa235bc76b0e6e1ada874c43921cf0d741ce50e5816e0994150509780ba02dc1329096a1c7071428550df83c20a4412250db8cfe329a86bc26505494316145821297f718c456cc6590f9e1f8c3f046ff8e321f0437f45e98bd22b6418a8bfaa1430a3c861506f8b7e329a572c28b207917a62f48ad98caa195c5728aea91e323c40738ad88eff198432f809f0126063c3bf82a095cb)) (q (ReplayFast.packedGroup 6 0x1a32398c67f18e21be46bc468d8cfe35ca18ccd5918c612f439841d5824a02bc66581d520f633320eac125015e02a462680b119ae1be41049117198e31dc3468cdc824b0824050809f0caa049480c8c730cf504961158209222e42040bc80a1013e011c09281d50322064c1198cb7011e1aec3ee86d70e0a1d4c639865520321b0c6448c87018e04b416b82d91832355c18c83e0991f19e47f14c89994e359406382d70259321e64f8ca1001e0f820eac209222e321c63b809f014208cc6a9828103aa41ec6884c8798ee08240ea8cb7024a08ac88b908102f2011c0478c8720f6354c6448655203208ac1049117210205e4023808f0d761f743a986b90fb61a940928c8f07c23522647c0a1008e0d54002839d074e0142644c209222e3442643c6bb0fba1d4c38286d7210205e432a8c87025604a400686c305ae359480c83e11aad321e0bc8093013219540a386c3191219fc66790190292052c6ab8c8718c6164c01c83df07e201f2644ccdd1aca323c16b8247025a002c11746c3a1ea344a348c6c3011d04960928193194908ce119827f050231cc6b24233a22e344c63983d883370f646494125824a082488b8c97045632c40cd8cc31aa60a0465b908102f2195425e901919a61a446504125824a051c1158209222e42040ea8cb702f2011c64b8cb10336330c6a98281011e1aec3ee87050caa12f480c8cd30292052c6448c65212e411c123823299870824050809f18e532de050809f1a3532c60cc8ca598ee329425e867f195319548214ca58caa406425e8d56992f12f48564c958b26355a649cd1305023592648c67f225d08ce1158209222e42041178233039e33dc2c98ca49903033407a4c558126027c152467b8412445c11584bf8bd2430465f43e18b260f821ecc27f19dd075e354876683ab0824050809f03aa349c639820483ab028404f81d5209644120eac209222e343c13f822b19660b5c60b908102f2028404f80470caa195c04786bb0fba1c1480c8d2d18e635042c98aeb046a19ec25f81d703aa3f8a007c27f05ae0034007812d07b208d2628c67f1a81305604f82128e6b1ae404747318df2355a104c0a1013e16fc10446958aa234ea184c2d715d108261048199061216d62da8285050e34122dacd0b05063592184c695041206440cc809f0132195c1848d0b19ba35942da8d1d048a076c10e8cf68b6b08ac65f805702f2011c822808f0d761f7438286d70126195416b81d1045e091c647812b097a410a184c209033216d43988309013e087439a47318b6a08ac3988cb28b6b08ac32a85b50bd232bc60a9019218130561158733a222087465645b58412064439885b5198a087466145b58d2a1cc41048199061210d40bc804700ae023c35c87db0d5e027c04c86570e6609048939111048e08742da8c508e6719fc6894731886a1a540bc804700ae023c35d87dd0ea608240cc86552032015c21a86550cae19fc60c8d57097a1b062c98aeb07c21ac616c83198cf20c62346c6550cae1a346674695841206440cc822b013e195432b80af015202c46548ccf19ba332c6268cd7224e1be4663868d99a60b5c2c984bd15d50826104809f0132195c64b868d193209140ed821d19291a3610480a1013e41bc1048c9704fa44d41158c9100ae30540bc809f008e195432b906b194212f42c98aeb0cf219fc16c8c9f0d2a324c057808f0d761f743a983e106330d641ad8fe2841308243468c811a6a0b24141822b02f20284023821d063232a465b8cb3195a0d0c888906910761b046584319843a0b2414181790142027c023805718aa332c86b8cc303a20b5c18c87310e661f2c3db86f50b6e083c3588cdc98ab0874164809f18aa0b5c39a8ce706861d5c09284df11ba06c45294ce79a2244446734c558caa195c62a8a3c9a6b082469a8ccf1a8a349c1a1906ca0fb164c6894d35813e082434a8093013e33348948cca9903320419582090126027c83686951a6941b6049809f0552349a640cc810d1934d61548cca99030b246404cdf89fa0f142354c81a2660c1c62ac65709ca28ea623c30b14752aee18591328d1b027c050868d226d1d5e32a865714a20c5455d468d8412331404f8695061319fc682420998aa311c104830920f6340a184cc4718aa082467e420b86ba0e32104c0af045605e40508099008e1954184868d0eae1bac37687cb0f6e1a4c35f8c81041608246598057018e023c008843106aa44b2640c0af02f2011c000820b011e31f62188c61a0d634b23abc179015e068c0d4865b0cae0c84330819d0d1a0d4c1158cb3029213bc64081131a691a3683d868d043a339a346c22b196e015c0578179008e44448898d110d1a09f4047843120d63522184c22b061232cc65b83350ead0c260bc80af008e015c063910b21e21b440a3814b0f6e1d5c35f86f7043a0c2419a8c61212e339a63bc0a1013e16fa62ac65706560c84623c19d01ee08ac0cd45b5805216d23abc22b0126027c3ab82a919651d5e0bc80af008e015c88586d10f6e1afc37b9103043a0c22358c5410b8516d60a5806a87ab34748888cf6861305e4050809f0e6a074413e808f041e412c2a085c31a8108ae0bc80a1013e026432a8657032e063c1ea85b5061208ac8658d05198a43cc89e8cf9219a09141238021004a050c1f781471a0e016c358913319fa) (ReplayFast.packedGroup 6 0x1b0414580cb045d082635d82d7024a313400680b10192082405386c10cae195442b8ce7001a313432a8657009e2b2c22c83d48d831b0468286bb01923254626800d015202c41048c630df2355c2c98655009e08845b783c71ac51b0633f86bb05ae03243608d0a8d871f143a2874306611b06626800d0162032410486550cae013c1108acb078e361235dc0c9046600340548d49001a02a4064867f19bd08261c78d588193003405880a7024a032421d912504123174693805d05ae029414c8cfd001a313432a8657009e088456586b9878e34ea064c00d016202a46998d5918d20b5c0068c4d0cbe195432d8657009e2b2c1ea84b10a0100360068c7d01910f8655d875685b3412c6a042099a66343c14a820883370fc423340c98336003462681250caa195c6998c1701920f846a0820519fa318421c85951a1e164c57582d90442087469190b514362ffc1608617206d1656149820887c30324181819b001a34cc2d3843b1a8903260068233001a066c699843b1986066c0068d330876349c0c28c17189a015c02386550cae32dc04786bb0fba1b5c63081d51a1e4464064419b885a00342ca86b9040a354c0cd8057008e33f41f08187011d0f8609286570d761f743a983e120f2343a1f0c655203234b462680570b260f841ef83570442112c6958d3b07862dba35cc00d046616560068441198633f4184c6950b7108ce6288d26833716d46778d52801b0034145819b0852346a0cdc00d0516049432b8329033600341459117189a049418485bf045e08cc361422f9ab2325405f8c97045e0292119c6550cae08ca184c3090cfe032a184c441087235e2119c2d710ae19fc05280bf1af1066e0c3819b001a0494145905a845f08bc6ab419b80ae011c0cd800d051608cc04786bb0fba1d4c88b8c4d0caa195c35c8595033600341459117189a048c09286550cae0c2405d80a51922215a184c67f06111ae60cd8ccb0019066e006828b024a195c194819a8d632fcc346c4e117b50f5632a865715d2138456e419b830e003488b84410336313402b80470caa195c04786bb0fba1d4c1ea85959832344c64a90191aae164c67486b115d50f5600691170882066c02b80471ab904ae092828d0cae0c9419a906719990036006800f824a41da006c655001e003421491252032433a006c00d001e356405f8c19189a015c09280470caa195c0c3812b224a16d464a808f0d761f743a990191aae08bc05282890d82344a117c65500c241f4454412b801a003c065c4391ab1003e007913908524492007c0cb224a359400680cb224a16d433f818500ae011c04786bb0fba1d4c38286d7189a195432b8d7907aa32a405f82d703a2003c1ed8857025608bc1f88069028e091c0408c708197003422085b501950e3e33f8d78819719fc0c28057008e023c35d87dd0dae313432a8657183635e41ea84370d1a0b5c064caeb025a165433e80cb01923f8a1adc7dd0ea50d660308289014908ae03183ec801b110c6268057008e1954006842d045634140c390191aae44942da8c95011e1aec3ee86d70ea60e3c674422b801a44942da8057030a011c047822b076e0d6433f818500ae313435d87dd0dae0c24644810b1afd08ae35d87dd0dae1ae43ed86a5030a313402b804706b20b5c115812c86b319fc1ea400d989a015c0238655013a028c2148d6d1832061c80c84411aae16d464a808f0d721aec3ed87dd0d5e1b5c3a98ce9000a00341ac835b025a355468982d9191d355632b8cb10482318c12383f500dd33a61f083db1a260fd46588c62871f195480c8d57189a015c32f865d06aa00341ab81291aaa088410e81471ac633a41e185350086425c211838e9adb10a402b8047030a11042da8d5d811e19fc35d87dd0e0a1b5c0c2805719520f540078d5c9acb19fc6854d5d8d761f743a986d7030a10a404b809d189a015c65483d507b60b5c1f883f307ea04ac6b68c71028e00f403e43098886196c32f8507189a195432b8cdd07aa13c41844d4998c632c46894d45a176325269ac08f210e03ea68bc0b719cd344632a8cf780c60fba677c28519f9339e14580a498d331a46588d1699bf34746588c7099af0eb42294ccfa14e06a2665c28b0b7d1a561108694998b025c05182a499870a642df43d59a3a018486f8d0b043a0f5265bc28319f932c61449126994b189c7f14c9780c6325a64fc35f016e109a64bc437017e029264acd531ac931368358c4c990f00a4037467b815e19ec6694c73812e0aa2626cc87097a31cc6268d57051a34b2639c4bd190e35cc09286570cfe31ca383c6a90e0d324e2a085ba98bb02a462e4c8786320a3c25e8c6098e70ca46ab467ba0ce34b2104c6610cba195c0308241048a02940ed8208863311042df422b80060142104c0b904f1075614a85be824b027c050822b024a02a405881d5189232f437c85bf0cf50756104831920d607540c986550cae31cc5758c870cfe3252643c3190cae1954639809f0142049405885bf03aa06446538d7915ba124c2708d7f09fa2ba2639c209013e02842df831920d607540c981910caa0b5c64f8d651aae164c639909d1ab931ce0ea819301420494058820905ae31cc6ac4209813e028410485bf03aa064c88b86c298e7024c66f473189fa11aa18ccc7703aa064c09280b101520c643988c4d897a))) (q (q (ReplayFast.packedGroup 6 0x16411a46318c1218c231ac6090c69122630684888a5b182c29645278c16149a294c60b0a511e763e987c88f2f1f4c3d4474f8fa61d3a391c7d30e451bf63e986fc8eb71f4c3ce47518fc61d6a386c7e30e191a4e3e586928d8f1f2c36347358fb61cd2345c7db0d151d163ed87508e871d143a1472f8e8a1cba38ec7450e391c463a287108e031d1438046e58e8a1b923cac7970f291e163cb87848eeb1e5c3ba47618f2e1d82371c7970dc51eae3e087b08ebf1f043af479f8f821e7a2f2c7ef0bc91e963f787aa8f231fbc3d247378e6e1e423b5c7370ed51d3639b874c8f1b1edc3c6477b8f6e1dea376c7b70dd91a3e3ee868e8e931f743a446598fd619623bfc7e90cb11d6e3f086588eaf1f9c32c46998fca19622f2c7c70bc9004634c80108d2f1a5c00846938d260042347c68f00211a2e34580108ea7031c02490748e67183c868446d80c211b2387c0612049194e30886528e0b18447fe46f78c223ffa1f4c06307d1020e02e808280ff017403f45398c2614e21f5c06307d509160308244847b018411e423f80c208fa121c06104850bbe32b82ee8c97184432544c98caa1322265c6550995133632a84cc898f1954263407d80ba01f203dc05d00f5020602e80808a6f184c29b453f8c2614fa29dc6130a7514f6309853c8c9b184432646518c221942327c6110c9d0bd632b82f485e3195c17842ed8cae0bb209fc05f027d04f602f813c8287017c0a144cf8caa133a37ac00d21491b5e1b290028dab003461d46d1801a30da367c00d18411b060068c3e8d7f167c33b46bd8e321aee3e0870e82df105c27c416d82de19d40b646b98b4609c21a8c5a308390d261a8866906911a56047907b071d19ee27089808bd31cdc3ad45958fb61b521f0c0210425023e04783ec848309dc095c0b70551023e09581230bd2023c88b800d1866309c2ca8593188105160118392811f04ac02f86550cae023c0c781450042090432b90f6848304ac047800d1862063c83981230bd2232c120838f801a30ba120c34307c2003432f865d184a30cc60e8c2705920f5c2c9824118824284211408f8632023c0954241871e292a092c1f31fbd023e465805f001a30946198c21183a0a0c0bf82c90482016c025800d0cae0a3c8508c37024a10ac04786bd0f961bd433d820f039607441228c268cf70a3c64945c38532084a2dac191014916562208cc2897f188c7f14459852a170a1c7c307071d0fbe35f808e825704ac1f6c00d18550f660068c1e87ab12c4285438f8caa195c5228a3d07ae28da18cc00d18610c260068c40825700340958c3085b302fc21c80a4825704ac00682418cfe3102095c12b08820a242df423380420402117d12300dd082646d830b11d904ae065822f097e003432a8657186230cc62082d70b263fc45754125801a30840598c3681970034613400f851e0aa2006c00d00c6049432a86570256051401183ef01460822006c00d0bd2003c065820905260a6c11942098cae049419480ca825704ac007c00f0195081614683288197032c69380cb040a0f4463042058412081488b80cb001a08cc2f44205831a032c63082090b6a032c09582d900b6195432b805f024a051406082051196011c04786bd0f961b3c0238c9d063233f2119cd2d1a1e164c6a042098882330c0658cfd01961104104805f024a195432b81450046032c34a83a4841300341848cae840b0494057908318b904ae0068cb2819700342f48655045e032c64a877f019604ac1448d12819708bc092865f0caa19740658233222e0a2c102838f0412110c03183ed07de327c67342338caa406411785b50196049412082050512195432b805f024a051406088cb001a17a4023818d04660f548568d071942074416480f90da21edc37b85a9041d0f5632a865700be04940a280c1119600342f4804700b610cc2c98cf919320b2407c86d10f6e1afc04780af0152331c8398c588467063432a865700be04940a280c11196011c68e845900b244e436887b70d7e023c05780a904650816330865f0caa195c1024209801a12fa065c2090196028c117911707aa0e3e00685e9024a32f465f8c972181032e1178209014604940658c97071d032e006818d045e16d4051809d0bd2049432a86570482232c0a280210182091406580af015243d4119859319a641cc6324241801a17a465f8caf0e664302104c09d045e049432a8657031a165488b83d9041209022cac18d045e16d405880a3013a049432a86570482232c0a280210182091480c80cb885200342f480470196016404786bd0f961b3c22c85931a0e0c646504459808e329c18c8d0a819710a4051809d008e032c67c8c9900b60b2404790872151090605884290146027400685e9008e195432b8cbf2032430465d91111962090402d8cad1892091c047802d07ea424403743d58caa195c04e812504110c6616480f8846733748398c70840b017c8318145019e0814052422f851e0c62104c14500424312102c0b7017605da095c00d024a195432b8cb91a26032602f80c88197003409286550cae32ec68a80c9a11a0512006c1250caa313400680a7016203240658c5d1a66017437c867b0256354c1028cfd087216546878593009e088435c8b6e82570a6c85f40cb81920034057812a819303241198c4d001a032410480b1024a) (ReplayFast.packedGroup 6 0x396c0f58e95a00a0b0272dc05d00c2017c13b85a1117a07cc70ccebd05923a5a709ce190592396c74a814f1c253ad617e805d00c220dc85981eb03e609dc2d088bc9cbf026400d81008a97152c3024e1980ba017c75a8e5f029e38628aec7570d42171a8adcccb04ed45663df87569d6f1d5c3cf85269cc30174030805f1c363adc0a78e60a2af09d48aac09b01220aa28a9c013003a080a89ccd270b313ae63ab86a10b9939ae2b985289cc7017402f8e631c5344e4735814d1c51398e7318eb8a2771c7489d51518fae3f3a8a7c46b084545361589030a297006c00980f4a21b00a4028910d0f6145260dc834ca28f017402f84d9228b06ec0b94e21829e052471051438f3a1fca8a0c09b01220a9289fc6a10ead354e6a98698a27b3ff4244513b8fb218c2731ce63029e387289cc1490296381289bd0db20ae03e289ac28b225144ce01e807ea25f183c3a847ed8b661fb216dc22d0f9a427c16d41e783ce07a4302512d8c0a07a480b512983b20852893c0bf08d132561ae8c94a24b016c2188734a24700e488dc0b704b201fa88cc61f0d01445e05d911383260292888c3430545443e7c783ad1f2d442e22083a2a2130a2415251058872119a11ec28904793d5e7ab82891ee543de7ac82891eed08f612a81db04793f762b9852d1fba18c287ac5110a5543ce85480a500be405a878c3f507e6381a86fcad91f9d435e2e486a10fa9434601483f500d9433e25e83daa19b158410a50cb8b260f72864c183018e049a860d10d00d542f63ca877ea15b02c42158d3495d300d457450a980c20a4c05246c58762121c3628050a14b030c0638df68d8b1b1407650a3882e11a2850c0db064542761ae803d083601fc2d083929a6b012469a50918306049c67180faa11b010c013508b839e09248805087812e02542df5083832a03540805037887a40da840c19705d2351283ec59920f30c0c11482ec855702dc03f42a3855602541515077a0561cf283ac4db00f205da839c57d0aee28aa837c5af0ae21722836c4b30ca541ae2878528a0d311c424b848aa0cf12cc26c8504a0cb1a1433b50638b561a0282dc7ab1ad922fe14983269123016c02c88bf1ada1eac448904b8c1a1d5a823c0b908d14116342904385a2193a81bc365073d40ce3728152a04b149c3ad87ae872b183c3ab438b871600641ca501d8eae404635085d0a0071ed4388824ca00302e403f4fff855e1c741604ffd8eea1dfa7fdc19d0a093fde238876f09113fc618382de9aff04dc0ba4d798f9a1e942cd4d738eae1eac2ce43618bfe14e429b804306c20e32394c7292056434a6b6c5ab0b3535960e0834c9ac713546ac4d5d8f4a1d726acc1370991355e28e80269aab1dd43eb86329aa71dc42454d498c2e18ca6a2c2930649350628e851b004d34ee02a8059049d34ce17c8676837f06fc0d880a49a5b039c0a94d2b8936344a693c7ab0ead348e089817085c31f34158909f05c1347615882e09a37016c02a8d0e9a2b016c02c8d069a272b643194d0f889a0ff2685c05700aa06840a84d078a221672682c473098133f614982e9217933e63af86e099df016c219873499d300540fe4cdf89b606f417f80a500ba05ca66ec6730cea107266bc35d07820e72669c03d00f9333601f82029997184c1014cc789b205da661c43b0b7932fe0ca80d5027932f62d184248a1312c4281c5090cce140a65cc28d054930fe0358c3f034932de0c482c901f132ce067818f02ae04f2657c13d028203742634cad854a028c2334ca98cfe1732653c0930549328605f82a48abf008c06880d3074a156e2ad855f0c090da61b483670c090d1e14683351931059e0b38ca106830d1c1a086769943059427c82a90556028c03c8468993f10e41cf4c9d89ba069264cc0bf0551318605d8c60992b0f0c1cf4c93885a1cd2648c1990149323e29a858e8fd700fc3f587a899130cfc33b4c8780520eb41fc8c7d80a231c6886806c98d30a3c1524c6586760a348754c638502423a630c33b05511f7613487dc98bb0cd462cc28d0551314618e80a4989b03340804c4980860e32620c1a500da30fe84d86e898770d8c1c84c378d8e1aca619c1d708a530c6399903305b530be1fc806c98570254049831e984f00941014c2588720e72610c2c1183f1c5460ec73b0659306e1e1839c983314d43f74465887211923eec0b50fb9305e84f87cc95d71cd48324ae9890e03b256ed01f03f92b2e0a380f4957703ec6718128947b0d741d248ed8a820e92454c5e50e25215e21c83a484e71104052426f84e619cc13747ef86ba0f0c1c847eb804203d23f4c35d07211f9e32c8743065d0d8e1b183610c0909b601d826d083601fa3f2c1870e691f8e14d83268fc311cc1b884888fbb11ac0b784668fb700647fd422f80aa08ba2dbc2850b6d1f4e1b290108f97016488447c98162335a3e3c055221d1f1630890008f83195c80e47b781763fda3d8c055190d1ea601f81fc80a3011c028452b8c1614aa093c057024d01be02a806e84630164118412980ae04a2096c057025901ae02a806a87bb016c1ee420f8096083a07dc04901f503f602480fc81f3012407c43db80b60f6a1efc05b07bd01b602a806c858b183c16242c38c1e0b0a163c60f058d1236306848c89231834248448f8c1a123a245c60d09150b0630782c0846b)) (q (ReplayFast.packedGroup 6 0x492e25184a513d145b6238916ca39715a48e54c3f815630fa8adc66b22b5151630f85449dbf3b7c7745249815e06922afc4410abd46be0c391aea14702e485150678376419a617c0ad185d491e05f9104a22f0a3488b5091818e4242643c0ad190d1f2e13f87ca8f8f00a43e3524189aa4902922c1e3042d48260219208a40b10ac9025201816e48028f5c03123d5476626d91d89ab315a483547b181521ec265dc0570caa016c80c8cba8283195432b8143004605040508cf7032e023a449c893248a01fa121c22b07d600941b58d590485491600b8019047e028c1f552438bbe1302920c137099548fe09b8d158992180c80b48b980ae016468e4893812a025c11f802507d5207e40f870a90eb054c0738892903f21d468a860f00b6015440f88b90eae1d7c1ff83771125207e43a860f103e48f67ec8d3aa477227426e88a6a47307dc12848b98b4222e2693c1c1232921d602d80591ada183c6934871895e21d41bb8870a46f1d5c3af83fc9a2b183c02d80591a2a167c43f92359a4e35b2919cfd9049d345668a860f117245fe693805b00b235b268ad23322fe168c68a887ea467016402a81f704a21c44918c60f0cb145fe40f8d159a2a14443d788338eb620460f988108f871d843e1470b906616ac8bf870b102548be3da8711049d1c2e02d805500b2093c38587a51ad945fe2d08831106634542bb87ad22fd48b62b581f120d548ae1458218a453008400a8202a44f076410b5225a0ae0142911cc4d0241488605c8080a43f10fc22c51ab83a246aa90ec03f01e9486e1bb90f4a43302fc05d8502a42f15d42b7857b181d48562d785ab16fd484e2be85711701484680b82550f81483e2bf857d16f948365e883771755482e2b485750ae62e025bdcb7d0ada2dea904c2550a6a08060ed8200845f02b4217822ea40f1484013520586ae0fcc1ed51b38aa246ca236c1e108d916ee06e84c5064516e62dc80a30b75480e2d786810fe61c8c3cb82cb0bc2151a671cce30259480612c803d00f547fe1578fe2a3fb136c0bb51fb82b201f28fcc47309111e4e3c984f4a17b42f427a51f788d647ce27b91f2a3eb07f429e51f389f619da8f8c33109ea47be3ca8740a3db100c23351eb829e02ac03646d98d8e1b6261bc031015630da644c5190a6d0d161a28c888a8b16bc2a251e98e3a0b1a8f3c1a109e947960fb82c723c73bfc296433f867e32628f0c21d1e1d477e28c8538a3bb163c2c685190a79476e38a82c6986f053c61b51d98b4601e421351d78e2a0b0261bc06d186e03b28eac1ef1d29471617d91c4a3a700bc028837b0e921a9a8e8c5a10ced473e3ba91cd88e21222610c2af1841472e83591c99dfe0b028e3c74906f11fde19687430fed41d61809074a38b135409b81709dbf088476f4e7f85ee0d3a738c4d50ced363673f8d8d044239c28e1cefd044236b28e0c2231b6946fe10e8f00a37b168429f51bb843a37b28adc66f22b546e617c82eea36f13540bb474b8e961d528dad00b073d46ce220839ea253156489451b186be0fa20f2c1e504253f9617d8fe4a35f12f409651ad86da18128d5c27d041d46a60208392a34f036408051a587a2132a8d1c7570f56165a8d0c7ab0f05467e0e28118a33b085400e80a4a337195c17b8676a02b1a1c80a485790ae0f3a8ccc5e10589465e1ba915f8a22149a2edc5db0bba457a8cac4d90a0d464e0c990a88a5707cc16287190e361e7c3ba85290bbe122a242c5df090a14aa8c8c7bb0ba1463e339867102e605c401c807ea2df14648b7518d8eae1d7c200518b8b56409628890250b2d46262d485130b2d461e18085a300f209d28c2c37f070e009a0a2c0150289460e185832ea3031e6c8bfc7bb0b9145f630791589cb7183c72d517b813a007c1d251799e423cdc2c98f3ea2ef1d6c3de51758c1e3a528b9c62922e31a1432645cb8f76172a8b7c5830a6d45b631285131fc545ae22585c6a2d3018c02f84d50995459e13e8734a2cb0074109468f8966193a2d6c5990d1e16b488e5163862a0b6a8b0cfd10d01452e070848ea0671dd42444f5389b6108a6a4c7510f9e3522194c2d11c320ca2731c2c30e3a1f643194e198c2e2182709ce191cc60b5c7094f2380ba018413a826f0b42454a77fc79f0e313ad615782c290970bfc02e805f10953a8e07081749cd3399c0a58dfa9cc340cc32c4e1380ba017c7098e629cb740143994e298c3a2182713c5110a5138660308e611c32052c0a68e689c33398402e80611bfe052471348618c122b642be8630909713640e08172902315dc29447a988e6122a194c8611cbe38643d4881110960adc04d809900ba228444b914b106e039c161871b0eea41a445b81c506520c5471447a99096026c00e8e5b04263ad417f82b700ba018402f8671112e18343d4882304ea0d0c0b680e1206220da3d4c4d5115e136c442806300ba018400e805f048e1ea40b68337118a08b41eb8ea31ea5396e72d88231d6a136c26a8885115e018c0308837118a07bc11683d71dfd3a8e75182c91e45457e245906185863af638e87769d6b0bfc02e805f037205ca72dc2ff00ba018402f826f04ee0d0c33881729c33386472d9061106d386672d884b0136007402f8eb5042638640f788369d6b091c74bc013003a07f272dc84b056e026c00e882305fa3ad410988370c1e) (q (ReplayFast.packedGroup 6 0x183c34c877106de44f493d849096bb183c32b890d16ba11443a887bb260a2f4c9cc860f034232a43f353058952494e2bd9252a593183c5e39305124949ae0f79318979f187497e4b6f922e0d7c832859f26622f3c309859f1fca0e0c3078bbf25921a14935929909be494c2bd8b6ea5930e0c964932389be2cca964c40d06de183c96480e10d321dc424884df09462dba964c2fb23fa067430792378ea21cec1984bcf922e0d7c832860f179d419627f84d5048648fa5e7cbc705f60dbc1e8859f081610349988bf308e61a643e687710efa4b242474917a71e183c1e89397122e2e265c4860f07a21a643bf902b0ee21d849c480e720d241945e78988a0cb3ad453b4bcf889a01a41fe4b8992fa2e24486844d00d248da48bd38f27164e5c269859f179e2edc30786570d321dc448b82f720ca24b40739322922f4e5c9c7938b09a62f3c5db860f0ea21eec3bf86e30d321dc42cf932519124e6c8348917165206840aa8065084e2fac22185af0b994e6e0739388a64b24b40739324a7334c5c58e5397a71e2f1c492860f0d3240ac0738eb515454e561818fe8a72707ac28c93918ace14ea9c7d38b271b135491f82430b3e4cc29c5d2b11fbf137c3464bbf89be2efa5e7c60f0b3e49b46a4856d1fbe129495e8bcea5634ac45f9538989c2245a9c3c1f7270b15cc34ec6170d394e0e27089889fbf159c2bd856d0a6e14645bf4bf78c364bf24c7cb33131e2fdc54d8c2183ee308234ec69d1fbe1f3c2f091d6a70300e403d537f83ee3ffa9bed36915454dee26f8bd6a6f3264498d8a9ca33340ac8cc5377953a0c2c59a537583ee4da29b9c4e509be2f929b8d01705de0a4c11f536f8bee0bba9b6c30305e140d63719034a6d706848c153698c1e3ffa9b3c30b1fd1413e2d99189209e4462948d291047d4d9623c8976a6c713745dc536183ee4d7e1858c20a6bb11e45dc535b89ba27ea9acc6190c362faa819c1f318411e868af90330f414d5e2388bdca6ab18343a8535382c209da803d00722bd2e665d084df17314d465fb84df18054a4628e9290a69f0ddc89e4fe58cae3f9299ec7a526794d36239913ca69713945ef534983e23f7a9a3c4851fc54d1681585dd05814d0e4c784df132d4d0605a807aa67f19fc7f4533da312286426f8a20a67708a46835061a0c2124295bc49908e24ada5dbc4e1176d355e29f85390712355a99cd2d117854cde77f82c6a66b185c97e53338fee4b32998c2fb09a60f8c09b923f099217fc30187c105de14f42068173264e464a997c6010f814cb6238932ba56e3ad2994c49b094e2d8a89ec60d22794c4e32b82fb026e4c4a993c071036e05ca992c60d18161a643b89323a0d22fb2990c19d06614c7e83c8680a63b16cc51040838076020a98dc1f726330abc160521b86ee18343bf869924aa1d843ad83ff0492486a91fc4d505f648fa8d6c36b235947a68f48658a4b349643ab531785ee419298ac49b094a2f7a449c06907fd090e449806304860bec09b81730146028481681b9064d4c4e26485ed0ced3ffe7ff8658a6231c74162530f80d21dfc3b083fea61b00ec03e530b86161f9a984ceff05894c1e24d8a0aa60b039c981c77f200a0b0c3ba85e3091d4c0625b8f3aa5ff120409d84c8a5fb183c68952fb9ffa1242967d2cf18094be61b2843d07d54bde1858a7ca5eb063c0c982f0a5e71444978d0070a51468e28891a29a67195c69952ef886e11aa976ccf7086e109a975c0a1064d4ba60118cf697af13845eb52e785fa4192972c7af0eb6457a971c6090c1628aa970d1dd0a7d4b7e1448244a5bb00840118245014633da962c09f01424b1296dc19706494b6607090d29a3b048c68e52d788a215fc2e352d58706476222ec45d01494b4e30886830ced4b4624f8bb2a59f125c5f452cd8c460c2c34052cb835a0292964cd0501c2048c0ba514d8c1e4532963c7750f41490e21f82952589468692185d50bae16748d084c0a4871f346b9877d24850db61b6835f0a6d07a60f481db0a714b16122802519ed4b0e25284a716ed4b0624d8be2a4fb1eac181927ca57f15ec31752bd870645ba95dc19501aa04fa95cc30b136d495e3e787150ede495a95bcebd09154ad605e846aa5673ad455852b189ca2f8a644c58119114abe3d685caa55b144440852ab8b5e2d0a954c5af179d4a9e81582c6a54b271418589a6a54713845d752a1893e12a45a9476d88e634143b68488a53f13945f0529da532302a94dc1a11d6a41dc198529989be2ffa092c5790249443e8878dd0a52f00641015295831e0d3a949c4a50921488e911811ea0cb1844832529183b614f2947c37520454a362b2858507394a2e22d84af0a014a262c28564a50f010c21352858946125c5b45283870a109a939c60f24e62a42940cd6d0b5649fe3d5927d8fea1a02743c38903f614f2740ce810cfe3a1a93dc0e708e2245a93cc6090c1a281a93bc5af223149d60c780a4a4e71a648158eb4a4e30e24213526f8ae649b63a887cf0d3949ae25184a5170549a614482a8a4cf138450852658c1649528cbc575232d498e251849713b9498606780f4a4bf128c252849716d549760c781c8a4b7076c101524f89da493a92cc7ab2311495e24585e3058549562888d729cc318340738e60a4a72b6431a5251894a125c509524f89e23362926c2d31a99) (ReplayFast.packedGroup 6 0x3f5431986351f9a4e4c9ac447d8a3214ea0f6c36f094a0bec291894103da048c8fa8fcd08ee18d20f6c83f10821294682835706f61d1c34581ed1f9907d617d93be824f138c307847d0a2a4e3c4c1860f0a2a1dfc3c284731faa015c34c902b0f9a1c5c0a382d521222a2c1578fe3058240c4167851703ea012c09345158c3634aa23ec60f08f9138e960937c89130fd42e6447d8d3240ac4b9926b14e111d626f847488f70abc8ea44758c1e0e9c0a3852305aa2234445897b178e2e141eb877f0d321d843c2902b14fe0abc30e82c3058207d40f681270bbe11ec23e8d730d1609243a3837d07fd049e3ce8fd5030e1454062812680cf01c40338c4d08ea138c4fc89e9140e2874518847307ae1222271c06700e211d4626927909c61f8486f89ae8fc349e43f088ab21be269a455c47306e212248fc83d70eea45444db47e1a1be26a22d6c289069d138e0338c4d24f22b647e789aa88eb31344f889e1136228944ff84751429019e038806689130dc4224848907f61d7c3b9447783d64e4223ac3710c3a22ca033cb550fc2183c5a5877f0cb21f343b087750e3a1e9426f8b71153a2ffc45588ad13222e6c251837108920abc89e8491231a0fec2ef847508ee03a4033843109c60b040f682490b592d2e25293348fc30bec5aa81470fc122ce6aa91f88fc3183c16a877f0ec21dd43c287e1154a2e8c5bc88b51166453c5fa8c0b278a0abc1b886231fc60f5c1ff8cdf030e145c28a803101ca049e09386db0d2d1f8630787cd0f4a3f443bf87850fc2129c9618b4b261e2db23f0c60f0efe1dd45e78a7114ca1f8454a4b558c1e344c26f8b55260a2f02689c60f170a2f2453f8b5717762f1c1eb861d1a261dfc9368761075e41929dfd1f50f824dc429e80170ce24efa9e2cba3229e2fd47ea8c0aa77f05c40ba80b500fd4ebe00b802507194d8e32c871d0582177468953438a3a146c9d4533185f647d42cf85370a720e0480f93a8a5430e0429e527189b6167c03a9270a527188c340525f89b6167c00c807507124bb2925d11f03fa0ae417652038c46480a8fac6010a3a4dc28a7cbf508e62f2266fc48f1791313662689e9277e2892626cc4d249612a44ed4c4d93c2129c4ff407180e2167c9989240891b01740318091013a453a19cc471227901c60388383096e2edc24693c719be0ce46264cdf87120e042cf82fb177e4f2c9944c4d8372313402f80990136027466f4c4d87120e042cf82fb27964e8c9e49016891b1234315d3b5275d12362b3807107061dbc25b838907022edc17d93c70c5606e46268339177e4d0c2fb861505de056c2464bbf80be4eb23b7d1f524be4a849e2448d8c560384307807106de12343b792fb26c62f023b7c4db0b3e18cc3e787d50ede1a849498ea30846110c5df8e638b56171a246c62b01c201c41b7848d26e62fd2246c6330f9e1dbc9e6848d0bc6398a9e6cbb109ca2eea626c389070231329e4d083023d313617d8c4d023e420c9d64c4d863a313408f462b8b3e01c41c0838905f6136c9d0862b27964f1c5db93c906720bb430082b903fa14e29e4c4db05f64f229e5c1e9275118ae17d84db274201c41c483812686155431553c9870612dc9e55343a75200842419342a6534e8c17651f5a7924ca48fa53cb837205c4841811aa7932ec45e484a116ad4f1e3448bb6a523017c00e9370a3eb2de424c8be480e301c42cf91f5180618ac26d859f25da4a4402e807526864ea29e2cbb9093a2d7a948c2fb0bfe180c241853d02661f02038c59f00e247d601280190a3647d2038cbb70d1212dc26d859f05f64bb402e807500e24f1420e929108d54f162cf84db25da01d402e8bb705f633dc948d3a92746028c05080212522040417690170672056c08e482f905e4ea29e1c44d08a227629e0c4df14354efe24e8a12a77b26bc26e89aca777144c2d48598a773286c4ef8a1908a216a47bd53b789ba284a9dac4e109be28229d9c19302e14ec62bd89e6a75f28542728a0aa75b0bbc178806127454eae02f806105e14ea617d93a3274f009c0999370a74b13bc2768ef0a7470ae415d8026a743017c02e8174a15b016c856539f836e0462818c60f20614e7622885d0a5db4bb4212539b817211aa9ccc289047d4e5e7f48b3aa71f186c30e8a8aa0ab03b482a81a4a7172a5453893898f9a1df47ea537d8c1e437c551535186be0faa9a1c6130cae0ae428e8604a0fb144c2d9907d22314cbe2c08650a64f138459053258fee1a028dac51d0a3246d2987c5ab07ae3f842ec859704520c0c2ef82f102463f52964cb0d259a29c295ec537265e14fa942c1ef058149ee2b2927388820e72832c3b507f53a8e9c69018995329f497b93329807167c95e4bb78c26167c7f24b99a59a0c2c3fb4b898ace17225b7c22926d917662d585970bb21a0248bc7190f3e2042128c60f0d321d5c81586bb058a245c12849258d761cfc196491780ca3a8a205c917176e2dbc832836b1ac6102c492935106ee2e625b7c4db122e0bec5b78137247e0f8c264860305de4c9c8c9817101c213849394b6f8816245c9a1860f26a21a640fb902b09be4c6454d4b5d896a1c12492c40b26864d440fb85772011245e2058997180607dc9be440b96de245c1b7860f07a2102c5c48997124a4c3c5d0440b96de245c1b7859f08160e0c9648b5d250a))))) (q (q (q (ReplayFast.packedGroup 6 0x90e80b84d5026e090c265440b969e019c20584e11309102e585813705f6358c30190170452183c26a84cb07a2102c6b985e103de09425a7c13705f6358c301901704522c2c30784d509960f4492a840a96172c2c0338b4b89c228325a4c0f300ea05d2585c2fb09aa182c09b8d630c06405c4558229035a05cc032923309c224d253ec4d5026e0bec45581ad0996103c0b949fda6323bfc71349f183ee27be8e48e268d871b0c2e849e18886107a3d0c3750aea11cc3d0488b8a2618942d48547841a151a22ec105021205c222ac45508b920be0fb8e9487f70f5c1fd479194d625bc9bf89e68efb0dd49a6468b87ae0ddc8fc876d0ee6048c3d5933b202d16460f982af23950ce61bb83388a2b1df43cc447586d20e92224c60b25e507d6963852c81cb0ddc3d040718a6e010c0fe406783ea11d40338a1508ea4ed2033c07108ea137c072925f00ce167c1c185870a6e147428d882e81cb137c23a82fb13fe1834072407180ce11d403885670b0214543428bb708c611244f88a23142a27841eb931d08964cf43dc85c688934f042dc84df13de277c50c89af089216ac1068f7b24563d2a28ac0710b02159c23a8515176e190c2c88a2313fe4c7433cc60d22b1164615185b90b2228144ed85ab08a234f480e4591854616e426f89df1436128c2d58f7e8a2b01c42c084750a2a288c4ff860d1115145623182a30b72137c9dc407188ea01c426d925f0b3e123428a8a2313fe24dc50a860d0b221f343a8865902461df43dd87111a0a0f44345451588ea145426f89fc8a2b11d430684df1436277c22885ab1d7101c6038847513e201c423a851480e311d417d93b5144627fc50a860d00e1145626f89ee88eb0bec23a87910cf21a145db8515026e2c2c37b8a7c961717dc3f645158a2a183c537c6590e3a137c2708a8924d6260237bc4b505a21bda4a0c4e1171922ce31487ed85a245c233cc4750f2214540fa8685176e161c2c085670c1e1d443dd86790c1e113480e46798cf21fb42288e628fdb137c5a44679969e19e45d447e3807a05d23c8c1f50f22145445987ed0fc6183c3a887f10f76137c2d58a6f12822c2a537d2cd128229ba56ccb150b5632a23f6c8b30fda145253ed1f526e21f0400b8025071a14ea4bcd1850a6d25262d592cc928311342e647ed8c1e1d443f884df0fda22fc1578941166245b45904941a59a13842d98bd8917f138454447ed977a2c5497b87ec91673f7c28a47e388ea18a428c82fb0b3e136c92f8c030b2214e429b848d025e0e049d4924b03b21f8c2b248aba02e22fc17747918f2222362b387d18c1e20fa3c8c1f508ea161c2c085670a2a183c3a887d10f220c2c99147d18fe21eec3c886230d024e7490a479189be2a6a33cc5af25ad18ce307847a8a2f0454691451585f611d428a85170cf21e4430787510efe1f343f887850f4a16ac319930f03ea183c3a887f1152a188c168868122e20c0c9b7463385f611d428a85170d0a2edc3c885ab0c1e1d443f88b8514e2188c340830303ea0bc45cb82290c6612f491a47918c1e265c23d8aa28e8f1e443dc467988ea159c28b8685176e183c3a887bb0fc219e45d045178a2e183c3e887510efe1f343f887850f4a07d417d85ab25924c3c3a3488b8ace20fe3a887bb0fc316ac2e447d18a2e145430784751742196434c87110ee219e40fa8997178e0bec8fa860f17e611cc3e882291fb6093c0f580650a7214ec338836f229605d23e8c60f05e20c0c9cb46798ace161c80e844b16ed145e28a859108ea14543078679176e16ac28b46798b22159c2c08751180e1eec31ac5af0b91164626d859f05f64af41c18389091a4cc228ac47505f6048c09b85150d0a2edc95885910d0a048c30787510fe218cc54a862305a216ac3408303229118ce307877f0f0a18d22c8c60f0efe1e143194515826e048c30785150efe1e1495885910c6518d62398fd509ca2e3a2c8c60f0b222cb49b38a948b23183c3bf87850ea21fc42398d051faa4e2c96486790b2118ce5dd8b851faa11e45d84515826e183c23a8bb70a2a18d43a887f10b56145c3198747965a4b3454a46338b56183c09b82fb0b3e1dfc3c286590e221d443f887bb24be048c02f8d0507a218cc529862326861a0429c8303249518ce26d92cd0c662522345c5ab09b618ce9a186328b2316448ff463589b604dc92f812300be183c5f98997167611cc9a187510cb21dfc3dd87110f0a13041e8933f0c67167c2e685c90886159c211853900ca07ac12945158c1e2f1c75185ab227e145228bc5810c8a0a8c2dc8f668a2b136c2cf85cd0b92110c20e83830afe2d5a271c327205911de1b8902288eb019c0fac13709aa4e34265406780ce49e40fa8a1d13fa145450441f580ce07d49db8a2483eb019c93c81f526b6129486f93bc83eb27fc28a8a0a81cb288c4f880718efe1f343c28fd10f4a4c3a033c07100ce039430789910d3240ac9358a9c81d30abc81840e58c1e1dfc3e687a51fa21e1417d929d09be4c3c5d1406780ce039407484a5179e4bf430d8a8883db199429f412783b64e62074c60f12f21a64815926b14f903965dd860f0a2a2f52033c07100ce11d409384a508e6183c1d382fb0efe1a645e7934d0eea1e1481587d106de122c07080e501d207b4271812323ea07d4156863508ee0b02271c4a508e6) (ReplayFast.packedGroup 6 0xab450a42438a22182c3868e6b048626044a384e308e220ba121c1f7048607dc9b48a628e1b39ac386479d88e61444305934d0d320dd44b4879d127d1df623985110c161df44ee8ca5134d1c36288860b141226bc4ef84710c4e41448cb440b8a22019c2fb82ad0c161a2c56c87a10e1a102c4ac8977128620be3ce85ab0fe64b32386c60b0a222b643d08683105e159c32584af0aea1c32417c1f70a22182c4fe8e2714f61e6431084790bc91e864fd89c913562ea42d584790f23450c966470d8a222d4c52f847911511a2e033840f85f6136432b92d30c0604dc266840f2289172e3cd85ca89c725743d089568673182c89e83750f21090e1ba8efe837b06f42bc82fb09c6090c19c82510e1a1a2c417470d89ca2e52121c2fb026e090a271cbb921be2f4c5dc862105f604dc1779017060608a45d041bd9fbe138c0de870d21b9138e3868bed168e13945ff89a100ce136417d813705de4dc480b8303047608a427181b102e60194492824e8e1b019c26c90651a0e1c3412885ab09ca27844c5470d80ce136417d899117ba18842d58a1d03ee1c34340830305da08a4801859893c3278489e85251aa9341e17d813705de405c181822924820f4468387ab0fea418c87ac6210c462a4a832cbb912fe419486fc4e51781419e26c9312a0cb019c26c82fb026e0bbc80b82290526138c0d8924102e60f44032922f1a0d413e1ad876497ef18a45fb4fdf80ce3a5634190669cd71a0c26c928a97ef1a0c2578bcf8b0a192a5d7c6830966410a0dec2fb026e06f2271c2fb2522019c09b902909c52d2e28888a98c1622a25a4c37516a1265e3058a9d16924de24a2c1bb0a1520be5e9934f17590ce65ee833917351d6e8e7871a8af30bec03384d90cae1694969445f8c161d5c3cf913d21ea2f4a22bc45b07a9102e239936484a311cc9ae412588be115c05240678af2049403382510816301498a8bc28af3049403382510816301450f8bf717bd0946033812504a215e45a58bcf09c22a322bcd31525a104963ad8125132e288a092c12504a21d6c49b89b10c3a15e23adcbaf04a21d6c156882f17462512417c60b105d147e28f92068eb739ac3ad8e95132f265c0fb938504a13a567358125824a0942735c75b144639ac3ad840b14491d6e26f875a928b2fdc5e789449cd716ac74a45798a2215e25d7c251175e102c7ef4baf9a9209423adc2510eb62ebc6a4c60b1a911d6e12882fb026e405c735875b2706049630b851102491d6e114875a9cd704dc1148e6a9fbf127c92889fa9cd713547ef4baf893e12945d74ba3893e12944bb475b83ee135409b860b05f62e8c34c85e10eb639aa7efc60b0eae1eac93391a51a0d3bfe8e490f4915307dc15788a88af315e49a4425184a2102c0338d239a463012695c4df17f1348e2708be884a3102c1288999144a07dc9b48aa484a309442058fde84a3094415686030c1620bc2058d631a45094677f840b04a24a64288840b0c1634ac0fb86590eae1c743cf84df153a0abc3119347058934ae2058d2284a334ac5188ab103ee09427efc4e113153f3e3018d629a2b16ac2bb8d5484a3135409b82af05f609441148d149dff102c77f8a069f9b182c98d82af0c461c4c2f2846f1ac53bfe4bf81f726d22a1a751c6b708a53a562b98d549ae71d143574d558c16456269ed2e50b31348e50984dd1439337e9a286989313262426645159d7a123a236c51521e9102e236840b00ce2a7c5e1846d0816019c66f89929a2745843dc4cdf8c1a1a64815926b143d2eee18585ab266511b6205846d14462a8c9ba8996942b182c74a478d87de1e3427449e18c1627848d14917a302389a236c46d0816285466f840b0a222eec5458a0b055e07dc48b82c09777102c23684e5142b144450a8bd5152a1884157860b1fc611c45dd4cdf89ca260a386c5110fe21fd43cd870d0f5a1a8487a82530b2e337c2e64b8d86162a52454c62711524c625a4c627055e22a2537c07523f9265603180a49313135409b82fb07ca2d249d1446d89aa04dc308806705f611b4342919b1ac6169430181bd837a4a44177831d0636138e68980a488db04dc17d8d630c064a4417790170526138c09b82fb1ac6180c80b846d04520bbc18184d5131211fc2ff85f5081602840d68b8d02e6132c03283d11a0e1ed43889239209e26524c4c13708160bec6b1860305de405c1818229141618845d0440b80ce2624205937a9313348c4c4860b14dd262609b82fb1ac6180c80b822909aa348c2708d2b13122a440fb82af04a134ae17d81370c161f343d2901704522e123cec2af0c4e1e72691c40b2769344e1f192408cf7048c0b8452b8aee14aa205c40b0d0a184417d813709aa358c8cd8603202e4dc400b82d103720d4c0b9911b081e4902205c40b00ce19ec9bd468d87ae486a33dc4df081619ec3058d130b561a32689ceb9089a25025edc5770b9127861e8860b0cb21c441298065049a1d5c3cf90f50b260dbc4f08eb88cf719ec205806726f519ee205867b09be136c30587570d761e7c27093b517b607dc2d5825321ea468c75c8cdf80ca0dbc1e889e0995316ac5484bbd8c42188c546467b89be19ea5d4c6210c4626b25d1c1f704a12e862d5927f0b3314442cc4b8d83aa4a325c2c51116ef16ac2cc4b5583e627f25a7c657225a4dc2585c3d124c9)) (q (ReplayFast.packedGroup 6 0x426471345478c4a151a37fc6ff1535498e2d49263231130c61588c308efb1df47d9533584720bca999c5a10a714cc622585d0a647371c798821d1e150ace15982c2a63b02c40578ee6a63719c43398172a627009400e801705f64ca2987c1d919994156061817d20a91d2e26884d9027d0dee1ab83dd0e960dea982cba106be023a29fc59f0a7d4bf6337866d02e12b06560831514ad176697e87ab0b2e17642ea86a2a5fb1fd43ab85d30d014bee21c83a2a5ef15cc80352f38afa4bca4a5c1ef03e228aa497c92f136607bc4a5492f83e607c449752f38aee15c46075165a2ca0292972c02d00a14b8e06380fa83bf077c66652d7818e04a2968c2ff02e54b2e25c813ea5930efc87452c780520142961c05900ae386a960c6830a154af6472820d12454ac628c85810a710a460f0829104254abe21e836507491fde3fb9276a5330a3c63985c0a5230a6410c528b8cca322293fc5ff099149e62d7918120d549be225837322ef171c8bb8526a4c70fcc2e352558c1249b2925d2af0b2d491e0218ad6a08f102482352418d0612bc3255239905e3d927e0c431085a10d47e0522f897a3b02816c2fb05de17bc17880611fca168c816521b846e019a903c18f027947fe2d182a2a3eb1c243ac469786ae00dc34b50b9805603140a480af025242e402851db874a009410b4c478316124c62351cf818a05ec0944c7d87620fdc63e51cb89de060492451c9886e102403e801907d51b1601586c4a2c3458439d51bf83e6472a8d2c1370c060bba28bc4d5026e0bec28b5197826e45b617d82eea2c31c9c16e515181ce3ad216ec2b105b9068e05781a3214e01428a7c4d725151e8603c87a08c4f13543134d278d0e349a743c5a31d0d452e1e392468e1b1354386505d8b424172842c60f25c52f7632b8bdc8843012484241678172059a20fc4210ce2107a8a2c3ad005e01428a1c60d25f544fe14f829d014944b607390d2a04701041c647d786e2186c81187750fae4afa87ec27904ee0a7412250f580ba018c21250df80be018c26650dda06e327c20e4bbf85f6026404d8327177d42e683886a6998f0bfc0e08cc6a0cf35140c9819702e5419627f808ea0bb14740fc853883d307a41225059826a03c40ba4dc99e6608746e45003804e04cc9d64fdf832622aa126c22d04993f367fd832e9aab0ac46aa4b3383de2cca7e5c67f1e193e1602f8061202d3bfe33481769cd70c8c0b94ad780c62b5a49dc30b060e24ea6aac30705b91c3609a870c9a9319dc87e81729a0f010c29b4c2f813e41720eec033185d01c630081dd00e133a60cb8322994b00846744c5182e605dc02f8bdd019e42e4020808f15af0d7c0134a85950a2b342538ad6950b12945424c47818603ea610c2930489285650a893897db164c1184bdd804a008432a832320b202845d0cd11011d2d4e9b98b4b97ba13845fa469f8d3e0b025a4c60f24f12cce19690770e652b667c289fd8cfe3e723cec48109aa1e7426483eb026a402a128c25126ae2f024a3c94713f929161838a44958f00ac0284a9b83de0892542c4a9158d29f60f7873294c72c7c1838ada942b270c1168a3092cf25ac2528966941325c44cc84a312fd27f6561831514b527867cd867f1f0526ee09881ad02e1265e93189fb093a276a4c7c17702ea06b4191498980f23d4a170c60f05c126061838c4692fb3c9c8df8dbc92ef2adc18a8a4c928f0c2c1838a46928b1c8c3f9494389b24b4a492c0d101a61812454c4b50c95185e30b90f4836f06dc965482f9e4e08846de47a189b632f23cec4d5098d1e4615882af147d1df63248f8c8e1b1204264468da3b61eea27cc9a5062a26ea271c6ff1f9512ee18d8c50867311fc1f541bd837a125419c806708bf136434381c10a090ce619c840b8c1649ba19cc1bd1fbe125403382fb0cae0ce420586650cc6138c27c868c88170ce403384d905f6195c386840b0c0617bc31384070ced102e0338a7d20cd0ce625d85110efa0ce422f840b055e1394549477d9426139450e44e380ce136417d81370efa22ac301862700c6138a3bec0670362140a386c49500ce13644a2468d80ce136417d813702e61024920468ba3c60b02313c137099911b62368fd489772ac45a3830b097515e604a8093064d12fe4cf81f7145d12ee4d08a31156230845a34479851a0c9a0decd490379103e185832c84870ddc5a441bd837a090c2f782ad0c16019c26c82fb0cae103c2d286770d0e3f3c23c84bb08be11cc9a68377175a29e428884be897727e451889390d1a287223cc60b17a62a1c5e08511097e16ac30584bb2345117e59a8991153a4ddc610440f855a019c26c840f03821a1c23c85791a2a26845f681f708e2117c1ba8457170515e6033884b09b22ee486f84e38c06138a23cc6870382182c26c8a071462284c4dc851108e2189c2f28799232e115c4f4440f855a103c19c8fcf0816144486e440b8c16102c12890f51fc50ce64bf8bd3150e0ce42888fcc881f182c4eb8a071462284c4dc85110b5611c4310879088172f74238899686732ee44bf8bd3150e2f0423c8b4a848715e403385f7175e090c0338e6b081e102c345833916662a6c185898e89c704dc4c4440f963a25f4502936115090ce623983388817284423883388487019c2fb8baf00ce0ab4205840f048639ac3be879d03ee) (ReplayFast.packedGroup 6 0x382c216833e868f4514703433f9b0e03f470585b7182a37f419f80570002001c6fb8195032e37d47029225196d0cfe60a8dfd068e0cfc6fc80fd1c1616dc60a8dfd014246cc7088551192a381c9c1827d1bfe487c8a2910d09e230ca9c1c0a1236638442a88c951c0e03f470585b7182a37f4025817926ff423c9bec6a9228946ce07e8e0b0b6e30546fe804b02f2028414290a5a11e1aa48a28e0706ba306a19fc0fd1c1616dc60a8dfd02f206440c78193067e37d22dbc0b11b0d0d1e1108e0e867f38146fb90a505060b2402b842081fb361c07e8e051c060d1c70040fda6fa383c60a8dfd02f20284049809f050603f46fa8195032237dc6fc8057015e38042db91b30dce0cfa8d9cc151bfa012c0bc91250e6a382421a8e11078e0d948d945b78656326219fc1a909d613bc23583cd1c1903f660a8dfd059205e40508093013e311462185b701fa087470084931c0637ec650833f1c1a099c1e291f68b6f30546fe82c902f2028404f86d320261a6c10e8dfb1c02380c6508ff304aa37e46ff80af00b207448d585b70a821704708537d982a08846fe537999ae381a0f3c1e704894dde1e286d6982b3054707809f26eb156410c4c15982a361a9b7c2550549305660a822303b237ea9b4c28d1c014d960cc8100a6c32b946fd45b5817616d29aec42b06ae0f729adc67f1c214d5e2e28e0ea67b4abc704532384aa0a8a97bc05904fe423a846c36321191ca60c581870e514a3670782231b0d4a1619a8e02a4df04046fa50818686380a560cdff210237da394c7291be92afe0848df902f61ca68418df68a9f1ca416e454b8a9e152a521c3c3236529061969077250925464a88a55062a2afa4a8c30b060e290249ecac106160c1c521493b927624f418a8950a49b13b474d51a394a60c5455e4da385f2368a8b2cb1f1202039c4eb510da21a3a341fb8e0aa21b0fe41f98e089cbf016472f50df80860e4a84cc0a922193f9e01c80f49e231d941ad83dc993b010407a41298306404c36d86ed01f632740944edf8c22493222ec45d1c83184476f8e41092e127c5034e419dbe184472092f69dbf184c3088edf25ee126c0f98c049dbf184c3088497093e426276dc4410749399e30882d31859390624d8a249c6300f499e4dab9b563c4479e821d1ba536ae7188221043e36aa718cefb044636c26d7c4b30c95368e179819705d936267208d89044238c26d0cedf1b4501c603881fe9b3f3b6c1108d9e916f088c10f8da0915f0c1c1858a3e827b036c09e4859a64622bc42c8da8915f4c8c111821f1b5d228600b80250721225e1838fe8910b039c81848098afa2024733806300be225c44288a1115e134c26548a19012399c7f388b6910b027400f83a5110a22dc04e8063003e017c7f388af099e132c1ce88a108de19c424b913d06de0ddc8b788bc9fcf13744504809813a007c40483a49cbf09fc2104809813a007c1ce85670dee3f9c3148e67013a026c04c809100c6017400d805f0ace12d4325865124de0c9433386691cbe132c8b285650a32437c4c781c90aee202286fc05d0036004c02f80f5021e05ca7f3d26f0ace3f9c04e801f0cd212d43e24fe78c52027404d801f00c2007402f90170c02084c9464e67813a007c733839d17ee0e9277cc2f71f093ace30591a29cd3168c7f34e67a2f6159c4508e6709ca22ba733c09d0136007426890df0b7e17d42ff8e5d84261592200c069080138967348e5c9c273894759814d1ccd216611082231df112362cf848d070643d2423c1eb1ffd202602e805f02da211c4048e1310b14d1e0a581a4a687018402f92fca677018402f82f905e14bf617b82f0a4df027404d85be9aaf167c6ab518ba06e327c211513b804a008c15e4fdd8b3e14da673c42708460dbc1e8918a97c70be45f1823926512f8e013813b27592ec613b80b700f90ad62ba926e81c70ad407182c28fdf184c9ad469d8c261fbc6944461940e0ddc4fc445d88ba18442308fdd13f51186230869d090e184c3088bb117d207cc309861120122fa25d8c45d094a2ec234ec6130c221a745dc47cf816234c20e9cce70ac907360e681d30581117622e8be3037611843e7848726ba4cea84cc1f317991f3e5f1845d03764d0c23087ce8d3b2ecc9a3869c8f9f1f3c53d461d8c3a44ec98c4be388ba071424a80e10c222f8c169811c97c711742308611021227ec5098487094e2f8c4ee4fdda4a2282a50fca2b03e224e249bca1f03e224da22ec4950cda198c282845c984f010c613839088bb038424a81191fba11749ab90990c22494222ec49501c2046422e8fdda1064bf24c9c1f303de264a22ec45d26ae121c9a1933b0c3a07cc7ee535d83e6402222ed35701ce12540708119024219b4337908308ba23829adc26503fd4d662f082c0a6af11849a393568f9f187431887cf0e2a4d1c98c535793f6184c5d986110d3a2ee29a4c6130c22163a9a3c613176607cc4fd52f78c262f0c0f989fea0a341442934cd5892a493c2778cd49a8f104c6694be581ce27e25f1cd4f0786351a5d8c6130c22181c5d88be517be121c97b8be2a68b02c48a253438c224d0a99dc613267628329a1ca130c222ee40738918a67f249c0738bc8a67b184c3f4533b81ce244a230c6130c2215f42bb8be8838719b433184610386142a84cc9111416039c5d84a9ba0c6))) (q (q (ReplayFast.packedGroup 6 0x383a022c00b008a37d400780a7012e361c023928d1c02383c70180bf01760cd47058df902fa429402c80571581002e0228df5001e029c04b8d87008e38140c48e01017e382c07e8dfd0592088410e8e0f001637ea07ece011c0a361c5728dfb005a003c91580451bea02fc7058189014e011c11190c50522383c0f18dff0aae4bdc354836281f30764846400b81f21cd484784210d4a42ac0059145041e381c2a08c9481f3003c05f8e0b008a37d40538d8700b2001c6ff80f92412404c70386ab228902261d386d6808b022407e8100801f38043878e0f001e37f42ac922a801f04b47058e0101fa16f4007842f08563844704828f1329003e2de8e031c0203f40228e11051e003c0528329066a4d0a022ce01008a0b8c6ff827d025a382c2db8d87008e1b4c02c908f215646ac2de808901fa08d47048063014a0a341bd8e04846b380402282e31bfe09f40968e0b0b6e361c02386d300b2423c85591ab21aa1c240e884110b260a3411a83151c091b4e7018e0118ba42fa2dec2e31bfe074413e8d871c0604b470585b71c02011c0518429087a11047048e1108222afc0c58df48823016486a87090b790b8e6c3821d0da504b670080fd0e1e383c21c82e31bfa04b41e3846b030a452c8ff82a31b0e311410e8dfb04c6380c96982d285c70a2c2ac919c825b1c3c7078439078e310c622872905c6384407e83591bfe0a040c2914b07e201140e882a5051a04b470284070822382470384330b260d5c1ee87550eb242ac38491ab062a08d2394c467030a11ac2d1901486f70b2493742d985222b9413b412d988a310c1a28e02808b15043878e0f008a04b481b82d91c16452c7f784390546061465e42d9808a49a43878e0f008a003c7088541025a40dc7048d871bfe0b6481d8e0685b3164c2218433005e0eb4886837b0a46162a096c8ed1bfa1c3c7078045001e384414283c70786382c703812d01fa0d646ff8541255e382c21785b71b0e382488683570b260f749be8754825b10f4704805b0e5101164768dfd0a821c3c7078d87008a31a41528e11014609ec1468289192a381c017812d0b1640dc16c8e0b229606142cf842485b3361c1d69214825b1c3c7078d87074e0f1c70585b7085e46cc5f6812c808b23b46fe85410e1e383c14e82d91c16290c0228dff00b209f4394c3c31c0e361c3948eda808b1c3c70783c3011203f412a8359008a0e5c706900a94870a742a080fd14863c44942867f1c09290e52180a485b3150470780fd08720b641e38a43803e0e7a476c541245509ce14782728e1f361c110822326c237f2369ce011bf61a6e144936e8b7b0a94123833e85c70b8c700434786ba290a171ce0f0876311462180bf051e0f1c23381851c0602fc64c8345047f168c152418588ce135c235412da10237e2060c1812249022e05f8c14811304b46fa8089011637f470182c91c0a03f49b48e01066a0c9a045c021218a3802044c089025a37d4214818b0872382c2db80c105c610f4704805b08410226011839d011237f4700802101fa0614145823e8113361c04590130d560d1c700808903090d1e1108e0f078e0f0c1a38e0a811716f404581851c0116f60968df5018203e20c2c12d1bea012417180c1004616f4147828b051a0a247088dfd1c0a37fc0c48059030a423c2db8e0b073a0f1c707854323561a6c3698cb68b7b04b46fa82e30182008c00d80fd188a310c05282d9014e02ec7058d871bf205f407c84212026015c00086ab1bee014406d80dd074e0ee48078e0e847f325c8668e10830b42ac47691aa825b08fc0968e11051e3802096c23f01b2035c6228c431c020a2c6fe812d1b0e08848068e0e825b04b411f8e01051637f402580d51bee061402b82e30e1e44747018d87015e30ca096c0d51bee08fc700828d1c0a0a246ff82d7051637f40e8818501460b8c0608023212a41c411a812d0b2612e467b8e08830b08fc05180d51bee006c0bd81851bf2381488b8e0087c30b548d7423f803603f41f080a5047e38147018e01066a15e22a5c12d097233da1f0c097047e38147009285055108fe06a8df701ae0304010830326b643c436d83e1087e08fa1f0d35b07c237f406c80d7188a310c2de854b1c1e4a361108d868b7b16f49ad423f9c1246bc16b823ea1e34d6c06a8df7030a015c17183e11bfa012c87883ef003603f421480a5085a382c05f8e00a1e3006c07e80a70b6e029421d8e0a847f08fc6ff470f88664cf211fc245237208fa2b1c55d0ac61812171c27b0042084c0118015003637f4141827d1c0a38046ff8d870e1e4e8c17482e3242208746fd470f9bfa380407e801b04f643c41418e05014a09f46ff80210e1e0a7c18f50f19bfa0a14788c4411c213b6e023842d0b6e4dfa706c025074a4abc76d83a10852382470893571bfa07846ff8593251a0f241e18e0d1b0e381c87884ed06ae3c443e4528d83b24a346fd535788524d5c1e483c31c1a361c70390f109da0d5c3e48765043a0d6c6fd83dd03b6164c6ff5225878e309264bc42f0866382c64b8e0886c716dc6228c43228a381c1b18051074e0ee470785590741487e2178287211d46ce0258dff00b21a9439a8e03217f38140c48df502fe30ce0848df8982b0a3c85f4bed815e014219fc28117d903f66c3833f01fa382c05083b7075a4de4706433f81fa) (ReplayFast.packedGroup 6 0x4d6440851d78bba475a318c5a90c614cf618080790b4609e2991c3010b42250a82bd05714514b8e0c081a4a58718a432751098b52171a3f1c0410fc538961499108958b11442268ac4974715c47c0499391161d1c2e441ed8b0e07b42c3864b0be614ea4c1c51d03b214e224dcba31306126c4bd4937932624da709ce131c4938ae715814d029639b2715c00b029238aa93ac5c51efd3d7e2c98f5e9c2f017c93a4df99bf228041b889f29c27384c0a781491c2d4b06388824ca41f15dc90752bf8cfe3e9295cc391071a167c8ef4ef182fa06247784e1f80aa016c70f45d98b56176272fc0c31cbd4a3617c82eca50b0fc41f5526f8b264362933c577174d1ade21583f508a61adc037524d86ee4632695cd2b18093a7674e84ef24993a7675884f11d3948b6240922ca4a706ec26c8abea45b11fc01340df8bfe037a90bc1930391397e0c48e5ea417326405191cea413487464e853ca3ff106466951fb8076080a118c1d104fa08c28f8c60f01ce47a23f2c0570fc92e962498a28827b065c173813c970f2d345c38375174947b604980a108d547461f9859692d70bdc17644a7894e12944b551b782da46dc82651cf817e11aa8e4c5f70c0215928e1c0790b464bb2345c1f30aee1a2a8d8c43f2361458609191609c0b15dc702432f8e3e0cba75ecebd0f51401e3059006a36b11342e851b38b06477a8cec5190e1d45868b0832ea33719d43348500a3030a6c19251778cea19a421c8500a2bf085410d828b04dd452e3fb8a02934716ac8ae4979a0ba25e246dc9a311b6039c51c4c1980863062104c209060e452a8a7d0211939452e18a88dca28b0c2c18389a281bf037c28f4eeb9dce171477551338c1a183c4e45113856227be0f989ee91e323c4250510d9d7a0b12884c5f70bde17f430181e6a1fb035c9b250f187ea4262518c17b146142e60bd90b89b4f00bc6d350e9817247223cec0210f39314632b8c50837b148c0de50d987e64d72508c5eb1421410e34290429a2f017468b50d781524b1a0e1c4b10385411e21b9046a1ab10fc0ea50cf8292473a5dfc01f177d4336341914e98bb058c62e4c6982ae31a2865c055258541360ca904c9a8f02e46a350bf878e163a801c2fb200542c617e90fca157183c9b1479d802a1e72628c66118a12efe0098bbe88af135c22b49bb89aa26ea5b6c51b23692d865b084e116d9429636b90e90845413e05a8cd2a02318243078a1c988702d48fd4a3181564d1a514c18325c5288e21883f309e2481482787c8943710dc8f6433d832e42a2199c333067a19da508c5f30c0217e46214a0589ae167c22d8383083927de14b821893cf06848f849d580ce26de2d18fe491db16bc8ae44a18942499c51147d98d76094a3ebca3d079d1f562c291728cf706ec26c84b3258118c686b86308af7038433d44a189421a0c70c8a30894328442bd89d50faa429450d84a1146212cc282819d0d851f563eb89f70faa28c49d888ed0ae6300c51447d58fae27dc8a7857f13cd12862bd89d5136e12843ec8743081d15ee31087d713ee429450d81c50a0a115c24a84b313ce28c42bd92bf20221f52250c6210fae27dc8528a050a02116c4f384a1257d281624a84b1257e279a3ebca0521562754852860d0fae14140ce86590e864ae419750aba14a071428287d71409429626890d8a08718a48214a1ba14a135c4fb8a1b142142962218501092a12c425989e714622d249294a1b8886112c4f384b10a0213442728a1aa103168c69945478a1e151a7ecc61323a11f5e24a84b10966279c51887d714212d762c28b5c9e2316ac2d78c129dff134c2cf83e507021092772c0691fb2094a2e5c5ab0b96457a689cd130b8d3b6e2d789889c2301648584e0f80820e42706d13b06d1222e2b8888a9ab34cdc6ac4e0b83e64cdc4084e098a62162a6a9c60d1aa51c7e38f82ca9c0f0c2c3fb4bfb8c122fea702c1f30a51380e3cb85468a53183c3ab86590f3e1c749ac85289c0305f40d2468b85621a2a2a9c553252137fe1c1853e8287131c0a140fd886603f26fec369073937ee0108025275e355c1c84df993c637de4ec837713b530ee0208c3a99ef109c2698cf7083d37d6343919a9b4f0ec46cfd1cb214e2fb2362c0c50d89361e21890ce9acb05cc01c8170997b00fc01d81748133024404c81c8992f14dc28d92ec9927033c09f4c69819e063c09f4c5d816a311601c807c98870da41d04c339302293a046d217011930562bb85af230248b25bdc44d0b8d2b063078fe8916f2b0445b8d9f09e2470a45bc8b70446087c2788db495832b0476e84f11e392b065608b7b043a13c47724b7b89e2369a560d1bb1e912afe18081709577110c2814a4397b213845f84a2d8d0e0bfc6b249958b46119a4c4c5690a1e45da476c56d14591d6612586bd05811c3e2d0853c8da70c04099901704be05b2166c493059916f60638aba8b6f0dbc1e887a08aaf03c483a4421a10605b2208c5a300cd0dee2d1898886c710b40c6873486530a6c88942e385fe0d3a11ac6671dfd04b60598c9281fb0d5c865408da4162dea022c0b704b24422007c40d2265002e0058d87001e37f4141827d043a38047028dff1bf6380c19a9322801f002c046812d01f9002e700800b001e02fc2168e0a8017002c0228dfd025b003c04a8d87043240fc6fd82230ab2)) (q (ReplayFast.packedGroup 6 0x31060558c40a5a304cc80b5297879215928ccc69923324bc28cbc4db05fe47f496880f119d1417e97483229d33417c1a64187830e062c74c4c6b98721f1c6354a6f81e629ba2bdc025252d0b76869857b05b93f3e7e79196a7cf4c6425053e58c161a62886c2af22194f8e30587508e2f039c5d942cd8e2e0b329f0c20d144d4f7e1b98b5a8a8f15ac2a341b58d0e06d29bcc68726f10e1600c8384a49b1834926516b8b5e45aa9d8c9f710b1495e14d834e97630bfc5d8507b86024ec235bc0ad0d6d2846508903b0a7918be49292088bf3184c29c85f90ced176e1c7907b07d9160e07385db24ae18ba28ac0e70a2a454223ec58308f91f663ec8718a7bb19d413c4121824204740c8810087970f2c25b53db88be0f3469353058d0e4c12786cb8b00d225fa6e4cdc91e193cbe1108f2ea7b302e413746f3993213141bd42318de608c22ccc5991c4d4f5e5798adb092e2b9a9eac57118114f4e2bb8bcc855700ec15553d187ae49e29b0c57715e94bbe4bf898b092e266206fc60101bd49e68c4927911154b6e96d8a86a59f4b3c5e652dba5b62a4a975c98b00d22e5296dc4971549470e10b88589473136c8e145278aea149a121ca39048511b61bb846ca3474b6c26448af915e468a5c6cb8d16592ad61768197202d08560518214949716ac5d64a37946e0c541858ab4946f28dc1838a4aa5534da495a5143a5de10927e4c101022d39c605192ea986716ac9544bb18caa39c2242c757228644f43cf8484930330cc18a898115712e9e5d8827094733f245d38bcc92ef25dc183830b14712e9e1b88375174d3f261b9837517152d467e48b50a5ff134497f53058caa4d82978c60b25e108ae32f86550cba023c982822aa79f163c9e751cf998a473a9e7d20f0d8139ae26d841323da39aa0f2c28b03c94f360348252a79708747a34de9897a37a26f8d3cb1be20eec1d783b51bb94f2e6f893cb07620ea46f653cb9bc20edc7da439180460e427dcc43908d537c67dc93cb07560eb46f853cb9bd60ecc7e14b5196a211345bc52c38d0a4b0a7dccfb91f660ee46ef4f5f9df638cc1248f209e9f3d3c7af8f66a15f4dec1a6422b884e08aa820d0af23da410423553c987f24262093c255024d4f1e21c91cea78b0da48058dfca78300ac014800aa77f02bc0d44de39b72378c2c98dda995b02fc6564ca7994e4efc1dc83ab1b954efe6e983ad1f214ef65f484e517f1344e2d58d12a7733e6c7ca85931ea149d693a8f7c8e531ca415253b794d215a453353b58b0245ca9d9c0bd08d14a3e1ba81f5251d329e7cc8dcf07663e32293c60d0eae1e7c1ba85270bbe44f2102c353069a08141468ca6a763195426a8fd8a75704d4013435fa67a461c8ec837b03b60184021835f248e400c38692dca5ab116c96a53a986de46328abc06100ba455a93fc4d5026e49fa252c06100ba09da24fc4a513f6127c4ff50518a2241428eec59f23ba14fa9ced1850e1d4e660f99318a67714d48ec5329a67a424c8d252df84ee4b7c13c5203841a274a56bd1d915ae0dea8b4c1f303e224c27eec451221138962d78f9c98fb02a463e41b589a206d270fd1692405282600e8a089aaf37ec6ab4d7f89aa35fa3cec0230f39314632f8c509bf7146c7ee4daf80ae387a172c2e51c490b3631082cc992f1a0c6d74129818e04a263ec03318f92f8e2cf8c968da70aec3694a09802e37ea096c18102591a5e02d8696894f129c5044967a6762f8a254d3ab2651129e4b384a7095225ea976c01900ee010497651c998ee472293ad2751eed25164a29062a72f1994334827085570994155537b823e4dec9b250e38d0e438a9c9c687038a115a983c1c5024112962529306a6f70484066811ea697180c2fb81e523914ce69bd934aa62b0f3c1cc8392a53f4c5499c4a439486137c94f41b5836a141a92ac2af110918b63169254a723044c663538f8382019a9c6c51f0ac94e2e1808fd89fbb0e047ee5385807600fc0bb53838a320d7493d502789b21a1c813537f8b4240529b7c02526dd25e62d08978a6df008c00c90390b424dba9bec095014611a29bcc3410a0d4dbe4048567230a350429b5181832e46029b4c0970142072292cc3d724b14d8e0738d52a6c3134433b534ba6962fba27fc69507d90e1627f838500ee4bb29aec35d24e54d6e13891fb04e943e62688504a0ef1ccc83b90f8a21b11c4073910d09154d662d58b7aa4ab483c92a4ffb9ff61f9a5b1c4d70a152d865b084df09ca2d8a9abc3011feb01e426d8172957f067455f42e38d0e07041714eb78fe2418a3ccc60b1d6d16663cc87a50b310c165688b05060a29b2722c0951fe932e665c834c93e30ac44f84e0b8a1e382a721d3571c8a0fd41f98e429c8b3e2c1fc8e44a6af391c7ca83f71f194c8675a80e1264241d28d2c301234909061208270a27744ec6fe52c1832e4eca040c0b7010149e63d687a6a4d306841984abb833a2aea91fc1f723e148b62d192e69f633ec471351a58b4601e413b4fb1a5821e8a769cfb1097a3b4a313c2fb234a189a4c4c3771311090e5af824316f935fe17d8d7ea40748fc6b182392459424e05d92689a1315a493c4cf388e2354a318c68705fe424a30ccda509e2373a0d5c20d0ae2480a0d3cc391a1208746794085835602140d3456d8ada186431853478b5212829a1c79b0e2a) (q (ReplayFast.packedGroup 6 0x4d406d92df281a28e47f5808f0a5e1afc30281e90c720472495c8c1133e07a60dd84db091a04c403c83010b42043c0ba9329285624ac09a813314720e0c95a920b014607a48c3499f9182267c0dd84db091a01e4180940b01e205d409a80d5147204741c184b6933f04c40dd84db091a23044c7d329125701e426d83010a6a50ac82c8a38918306ec098807909b60c0430980231bf60e0477f87a1086e24ac35f88c103761a22495c657131e043c1c748c18262161c95a933b2651155e098942b265104c60dc813086f7417c77f93aa826304c41bd907506023fd4067942b0aae14d41b287a082630dec26d861300f20c042d091a5267a06e483a8ff5019e4f7c6a0853d07060e046288027204e48b41a2823902620c8c73592c51ea504c609884b72445155e2ab837b80c6024404e884b06f61e841c1846a8aaf06e42ab4811860612a2046c08d145d1b0611c81bc811b1b040468b4506162aba3ecc3d70bb11b060468ac11689032e30787cd0fce196484f819d019517e62fc80e1183e434a2fcc4db00f20c0483a8175033a45822c6c0e1157d11ee306930281971c7416e408d945e02344958aaf055e1632046c6c108f6023414e82e3181217e457b823705fa0bc409b87d8811b032c046868710210c662d1845525062b5a046c08d118220440e08fd32329032e23d85f915ee1b0409780cb181246e43018d630fb10236609847b10220704046831920e9204636085f915ee302426f8fcf17f902365c08bab089617e457b865708f60bf434384d91fb2303c0468b870b951b061818f110d811f6626f8bfc8d832abc3118a2f0c1e1f7a2fcca2f0c1e17e4557468ba4d607bc3ec45f98c460c5478887de88f7267c517860f08f62aba2c6c88517a112fe30791390bc240c218ccc1301c2070434384d900f20c6460792d5271641ec2c68c5117c50c66517851103e628bc4088aaf0f460abc98840cb85c628bc0e0868709b20bfc6b28173016e032c18c8af7097e0bc403f82892059032e17181c109b20bfc0b880e102e602dc0328d650d0e12fc4cf807f0196303c0fb87d9058d032e5db8fd715ee0f6465882d7019512fe17181c109b20bfc0b9868704ca09ac25f85f927b6163225fcc0f25e6162436081f319ea409a18cca2f0382136417f817101c2434c38c86bb05c605cc05b8d650d0e0c6425f8fd900f2303c906868a897f01944cf807f04a63f5c25f8c0ea7f70b445ae5385815e2baa997d41b11d54a864fc81ef12e935ce1ab83f71b0e35cc03652958ad2274293dc60b27f5318e02c8c629dd7022c28348cf919e24e266fc1ff143e33d25b5d38503f92d9e92f8b66943f287c5b54be798aa4a525b5c94b1339287e0f98a1e8d2b19541f690190d2921861b284fe8c13182466f88608d1f1a0c3474b698c524cba5b3c59f1a824a848014b65846e08e492f812515ad2bf627285c29593135c2824a7d89c2170a530c6291dd5277628c85810c5249ec81e896981460e722e1c5c313b91bfe2b8820d0dfe49aa2e1cb690b862d9c2d486fd8c1e15c48ac45c38b862d9470289dc8c3b3fa483c8fda8b87170c4b48a610c6627722e1c5c30b0238645b545c38b42298428c86fd266614dc82e81eb13ba18745b586290b864e0a30ec57d0c3925162f088108dfb25145b489dd0dfa16ac70c85c916d61eec314879b255a2d9428c8be68dfb29844a28a7d15fa27741038291055e2da42d58e19059617245b58303062a1eec3de8ac90f361c5437e896b255a49ac112860116ca25a40f59426928b29f457e85670afa22cc5b542cb8c4625141654a7d93ba183c9b38a60849b07bc12686bd14f931662bc8c58a85707ec0fc8026a2d34f040284f29a7460bd26dfcf6f1b7e08847944961a2d227440f78960a85315dc2d58faaa84f16049994dcd80ba018c2114d979b9a12f46cb542596a6102c99c5423993e37c2a10c60f0bb21f3484f84bd1aa9507e0f78e5aa66315fc998541d8d0e3f5a89dd13b07393f5e3098fd6a837039c54351e98c1e47a2a0cc25503fd1ca62a8910a879b0284049809f19320f34394541788560fcc3e454158e8a48128b3c05922cd43be883828d21dd504e13382a29e073dbc6df82231e0531ce0518c72a8230a44915826e9fbf3f7c8dc4391802a0e42a07c28d25193f5e2cf8fd6994f40ec65346c18b124bcc360540d9a8a441c13a4eeb8b021932774cc99230d39967758ee89c5709dc84982788aaf37ec2ab940a9c4338ac75d8e2b1c423992a05d05d004e07ec6ab54098b4214740fc853ca80f1954269922ca80b16a48ae536389324d8a502cc03255e28128b5c56f22d5500e2899138a80315c42d79158a7ff40e41d053fd8c1a183c4ed4d4989b6167c6a446bf89b61afa9fdc60d0c1e28029fcc8090fc14fde2dc8f111f013c2e97985891e154fd649680e717a5233e4bf80e7119d492e0f981f1126516de2e585b724954fce2d58598889307cc224528f83e64a3a9f8d13d0bbe1e628a1d14308c51216305837509094fbe0ac8274a7db1994339835293d70dd44f553df85fe06e453744258dae42942125251944a49445034b878a462e1c1bb93dea333182c8cc53eb8b5612829f4c23926254bc6914921ca5d3017c030805d263609da943c7a70a890f5626c81bb07a91c9e38a872705b901d626d8075250d4a0e26d80752505) (ReplayFast.packedGroup 6 0xc77091cb0dd61bbc354876b21ae4b9422983c31c663bec1f882ab2471000e262855b028e3ce421684651e7613b43c58f3502520e9c0c584931b6212ac36584e901f63b840018d9e8ab73ce421684651e7613b43c58f350252156c77081031d3e13a4255c493074e12ac3bcc3c31e7913a6249818b0d961e245d284e91d8212e463444ab89da1de42be84aa8ab7060479c80b3085a119479d84ed0f163cd409483a7012236c4023898f08a60fc46698e3300aa00a486b8b450d4a0cac2ad812c931f02cc3b386a921ae4b947198efb1257425c793478b88ca3cec79c84ed085a1e2c7708db1268a369c35681470ed6111c3e4478b9e7210b42328f3b09da040c74f84931256062c7608c69097213a43c589699b621aa49a2492b88ca3cec79c81031d3e2e9480986ab268a36c2232cf39025204440838ee11b623a7c1e08f35268a1ab43b586ab0dda02cc278842d1c021f240a3844781220fc41fc8c451c65068e8768daa8253119409481111dc104a60d187db184a068c3ed8db102523cd479c93450d4a1d1436b92731e6e3cfc2d590d8834736c40948f35028e129c79c81a3190e38ca0d1c98f028e056c760805702f602cc0488db1008e00bc9a281a30d4a1aac19586ed034a111c39a855b84f60aa479344a781223ee2232cf3b02523cd425384651dc1129e0818db11d3e0ec424985c288cb04a479a80910dae3cdc1ab84311b6200bc1d880af00a22d8435284b90e8a288c1ed8f3907e21192246d2611d8104a60208d011a061fa40948c9d2076146449286290ede4c020c3c0d301a20d746808d030ab504a6020835d071a1fa426d848d01e201043f4835d071a009c09480db030e25f45048efb1e76024415280a3192a2da425381ef1899061e1ae8091183248e44b482a4825301043f4835d071a036c0a3892b1d82041c08881871b623a7c77080af02520fbc60c903b096e18a49c143ef815e011c02b809114120d1c7938f3f054a10d413d83ee925701043f4835d071a167c02f80cf1a82482402087e906ba0e342cf84db02b642923b4d3450d5a1daca0b87378dae3cda379d34507e60d5c8e386a68d7f024421b8468852b0a5479045b58b8a3cfa2add00d074107760858e9e81232abc2ad8ee103021bcc79c84f1085a267c05385b508a61da437681a503ba39cc2ad8ee10122024c0a3814b157d16d63798f3907f224ac79a41dd8de63ce42ad8ee109e210b44cf80a70062053c0ee8f3512563a8c0364091897216d435f8ec10e6e38cc0a5814d1dc239cc05d8091007e25f2048c091097216d435f8ec10e6e38cc0a68e7301a22b2a39bc09109721afc76085b5028e02d477081491ce603447f346bf812216d40a3813d170e3cca2dac6bf136e38cc3798f39085a02444cf80a709e206045c38f3321fa3a7c0ee8f350b6a13a439b8b808b6b025c2da41dd87f23a8c0ee4b878cfe421c79f4b818dde06925b2d0b91d812d162798ccf17d92bde2158f36957f324c76040918de63ce404884f10d7f3b842adc0bb1e4d13160818e9e81232abc0488db11e4e02ec35f8f370de63ce4216899f014e025c6808d031dc22afc35586ad0dda1dac22983f107f2406c79a85b1255e335c79f855b1e7613148e5814b1d812afe4cf90d68d7f1bcc79c842d133e2afc3b386a91e4e02dc35f8e32957f267c3798f39014e114c1fa8aae81230244557ce33136f02dc79340918de63ce4216899f014e025c02a80911d3e01240c587350d221d8c39b845307e20fe41fa8f351e6e406c25c84e90b6b124c66b8f3a8123025c04a8091136e3b842da8f26936f01543798f39136e04b4517c0471b6126de4cf80a70d4a4b1c6d8499f8de63ce404b83a7133e3cec1d490e71e69267e04b899f19ae3cd24cfc6f31e72263e1d68db092571bcc79c809707e20fd49a88f36918314d461346f3817e3c9a037c24700dd1afe86b8db08d13420c74f4639991a322c33b45b78a2201e467384430b6d155e0f885771f610dee2dc8f9e848b05d41148d1c845707cc9af41f9a81241742c393ae83ab159422081d483d318a43254131860e508206ed09707d9036e309830100f204c406d90751fea033c06e89b71cd241ec6a48ce917ba027c050822b048a3ba206ec0db20ea0c047fa80cf00be01e406e91a528560e0477f90190f41037606e865b01b641d41808ff5019e017c03c861303d250ac1c08eff0f4246b417592c5214107a606d907506023fd4067805f02624cf40f4925f1a821c3c1c08027047207e20f4d33d05120c0406d8ff501ba196c0988613026e1bcc0f340dd81b641d41808ff5019e017c09885f31d0e03740f48d570e1e18dc1c080270472078467e8e19128e0b4c6e441f9a2060c8a0f4c0dd01b641d41808ff5019e017c03c942b07023bfc3d081e9258a0c8a0f4c0db20ea0c047fa80cf00be50ac6fd863700f23bfc06e8131025e2d9434440dd8be63a1c2fb80db20ea0c047fa80cf00be04c403c91a5230e07e4a15910315ae3bfc64c940f0645036e098807909b60c042d081ad01b649c48ec8f531b9a0e0406e8175265207e4a158133026a0dec96e80a321d6461a06ec5a101b647641c084db1b9a03c42ab40db8376037409888c1131e23040dd80dd20ba036ca0540dd89b6123206dc8c1125606b4098807909b60c042d0861301e205d406a813301ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7a07dd34500721ab479b876b0f9203361f892f8800b001479a84eb1e7236c401c81a51e6d00e69a281d7282d001679a8f3909d636c49a287690d5a0f3c3b594171e6e0d9421e92af0aa23cfc21792850f91000e07d80051e6a00e474f80cd00063ce42238db1040209b2001c00300723a7c06680051e6a058c79d8db107620a52001c43900060e7407d87da8007024407d800308b6311471986ab0dda00e474f84eb02063b8451880d1a1063b0201cc1631e7603ec6808d030072008c06880d3019e3b040bd80fd1e720d440c384aa86a310e41e3900e81fb36c401c80051e6a340468180fd085e157c79f417b81a6034401180051e6a058c79d8d011a060e9c1d483af02f500e60028f3502c63cec01c83b11b6100e601c8ec102c63cec5d290130d5636c414ac0fb21ae09b67f38e32807301240028f3502c63cec249818b04da36c401c8f39085a03f201cc0fb196631a46d882d50972024421c8e1701ea09ec00184eb007200fc7198efb00aa435c05486a50f1a1c0c21a908b052a3cfa136c16301ee047a12fc02f17d900166d88005036b4b2479c4005800a38cc1ae800304020fc41fa8f3700c610f480d81b51e7e171460d8f3c836b110c0488f27051e02940da91028403058c79d83b721ae1ab43b580a9000613ac2168452800b058c79d80fb01224e046228d47081a0fc479c8f37085636c405883b704021d9c3b286a906b64b940288efb000a425c12f83dd24720d1c7a7420181f6351c79c8091188a058c79d800309d602c41db82008347103479b842b074e0f0c6d88f3d016208043b1873504f6068c41741878d4a1b2c5d2417b9e723cf421c900e82c7000c0bd8163030e3cd4020835d0fd2408c26b859f0849061e0c38091000636c40bd8e33005202a402a804709d63404681826d1e7213f421c8ee103020d4479b843106ae0fdc1f78ec100be11949df849f0eaa17a435483cd0d21127e1958f3701f60f6c25c8c93185e3c9a232c0a900520fbc760805f0302011c0488d011a061bac37386a9224a0f3686d827b1e7a02941e68f2687df052c6b9435182c61b5a136c1631b6203f42158736830f05ec7198db1048e09b479c8187074e0f0484c83f91e69061e39b826d1e72091c00180fb1b6205ec719802909d610ac35b80fd074e0ee479a8f3d030e3272136c2470122000c07d8db102f638cc01484eb1a0213f427b84fb08720f147708995030230fc699814b1d821b5c61280cf06ce050a0bdc091000603ec6808d03270231142d1817b1e7247cc1348f2682f7110c001809101f6311426b938102f60d440d2c4b10dad05ee0bd80fb00720d741e08c9d2076061c95c417b81f624aa0b1c4b1000503f607d800309d6111c9a281d70f9103ee00184eb028e03ec719816302b63b84760817b01fa3cd41368f39016606944b486ea84db03f479a80fb1c66058c770815b1d8205ec0b48003028e13ac0488d011a0636c401780af034a1bac3548051074e0ec479d843908ce105c8f940fda59236c407d8e3302c63b840ad8ec102f6000c27581471e7202cc0d286ef0ed61bac354816909b2024468180fd25ca3bec13692d304020aac91c83c3191d08061f8840d15ee114a07ec35d01f638cc0b18ee102b63b040bd800309d6051c79c80b3034a1bb40b4803900ba0e9c1dc8f3d204630640c38ff507de009a07dc00309b2051c275806501f63cd46d880fd1dc2080423283a7232a19941ae90a52045119605490d70d561bb4971420181f64b2479a40fd81f63cd40a3800302ae06c40e08ec1098a060c07e84fd1e762e94366907125ae12e425e8feb1e6d03f66d880a9008e015479c80fd1e7a1194100842b1e6e0f0c36b44659e7236c405486af0d4a434486b80891e6d08060c186cb0b2a1cd43a990c904f60c4416a831f1e6503f60c18029077213a486b83f107ea1a9479b859525ae12e48d885b481f703ec0548db081f7000c07d8f3b01fa3a7c019814709d602446d88c871e7213f47708e010dd61ba4354909b21b601b479e83f1025310e487040fd840203ee07d8e9f01fa36c4760800309d60ec486b86ab0dda28c40818ee081fb1a2407dc4930066051c07d86b500da0fc41fb8f37203612e407e8ec1030616f207ec14702ae3b846d38db081f7051c00184eb20261bb45148e011d82055c770400382520e9c00180fb1e6a03f42328147093e0fc42048e33006636c4274d0d7015231c224fc0030d7e03f2246c49f24a1119607e8003012211942048c4488cb36c40948e33000603f421b846502520e9c00180fd086e024423483f12132091c3f54465874e38cc048846907e242641238f5f1e4e31541ac40fd88ca03f4100c1071e7503f607e848d1c6503f62748f3d1012119407d81291b623cd479b835700060e9c63e90d701520fdc352909923a61d1412385230a4a3bec01f810304023b84790814b01fa3b047938f3f032a022a274c003078e04a2246c0fb1e6a36c4246814702c6369c770448d80723204232c00302520f1c2468f3b08ca00fc6d5448d80060f1409444659d3e124c74f8f3702520e9c6d8846509561a943658a29091912ae6d890d7247236ac84b8e3288cb03ec79a802f02520e9c0a38c7d1c66058c0ad8ee11d82415c5f640fb80060efc09440038f163cd42328f3b1e7204a41d384ed085a156c0a38db10162) (ReplayFast.packedGroup 6 0x10c40598089073a008c01a8f3506ae001477086a50e8a0f6c6c384b91d82063c09f81bb16c102ce0568f390122061a056c0311e6e00d479a8db1268a00e4352874509be4812044c0351e6a36c40188f3708723ce41d693450072170c35284dd282900d66d880051dc20d74964839d1e72028c21480891e760edc2768035037243ac793408986ba02241ce9273000a3b84056810b25923ce42148e9f018a02cc79340c5831636c40588f3f008e00c479b805b000639cc790917918c60a04354911d158e0d6c272844b07bd02ce74f818b1b6202c479f80a10146011c0028ee100623cdc02d80b30d4a1aa42ca921f1e660cec67e831f07c23b02059ce9f031636c405880031ce600ac02380051dc22b1c0598f33050e112c6628045048e08bc71940b381463182044d2c91e7202241a38f3f06ba36c40028ee100623cdc1ce85c3076e3cec056810b1d3e062c8568f27050e31cc19d8f32811306d479e8db10772170a01ac0051dc200c479b80031ce600ac058803900a23cd4356876b08a60fc41fa904f1c65007e1748c20800b28bc00f8f3909e202cc0188f370862060402d80031ce600d4096908f223a2bac3739089212a051c0a481a91d82007c0028e3301123cd404891ff007a01ec01880031ce633fc1ae80c51d3e311c79d8cd701423c9c7f48caf240209a440840c58122007c0028e3301123cd401e807b048e017406a92bb197e009c4b382d505d2072c8808f20806b3c9c0628f3f01123cd401a935c818b09ec00f80051c66022479a803d01223404681828705023ccc790911b04b2106c20c8333054d00d600f8f3909e200c479b803501f63cd201ac3a7003e00147198f3909e206040188f3700b6000c73980911b62011c0bd81a3006902260188f37003e3ce427880fa806b051c669401f81a20f1400f92c91e6a00c479b80031ce600d471980ab07ee47ac3578a2f018100d601a80d1006202446808d03184a0d9c00c80230872021c882841523ee19a40af81431a6601ea043c417132a400201ac03500623cdc9648f3506ae000c7398ec1097a433c36e85e91b0e0dc40444035800639cc9648f35006a00c479b80fd1d8203140a484bd010e03b207ec0fd094e046c74f80d109ee13ac00f80311e6e10c40c0805b1b62011c9c281472576131c23f8c248237034425384f709f613ac0018e7325923cd401a80311e6e024468080c320aa053c0a38e33184a008c00c8367028601f4840807a81a33cec9648f3500623cdc0018e7301a23b04841811a830f10e40cd40d1818a052425e8ae9010f1b64867401f9b6209ec043801f074e000c7398091078a10e41e38f3b1e7a311c4048e9f01a2029200fd2c91e6a3404681801f07663cf421c83a30aa2155479f8dfd050e0a0479982e51e41007e13d8003033a024421c8c25003e029408b80d180623cdc0ca922f01a1021e80986ab21121bac043827b000639cc9648f35006a06040488051074e10e423584eb03520cac64c8f2682f700ac5f690a72491046e001819d0235058e3a686c8829f0fdc61b4103818a3b02002c0031ce6053c00240fd815e36c207dc0391b6103362bb91d2811342e46d8403180623b840818f39085a13c46d88f39019a03ec79a4031806202440448e3302c610dc20480fc82c7033479a803100c6024479c8db1008e02c49a286a50b2a02b421e83650dae0f2479e810b1d3e058c0528e1702f2064c76091371e6610b43f283110a95058e0188f39087a1b5c1e4810b1d3e033479a8db1268a1aa404f8f391b6202c4023809102c63ccc0c48f27085a0d6497b8f2082c73cf479c829b0b6902b60018e7301860772044c0890006033473980ad1d8205346d88f35006a13a41f88162815b02b4081d377006102b6018810b1d3e062c024805501223ce400280ad028e10b421e86d71c2e0e9c1e4827b209212aa066c17b00630f440668f391b6202c401840cd819a38cc204843706ca0faa066c3d11b6202a4018cf3b1e6e000c7398db1005600c479c83b709da10b402886ad0ed6033422940eb9b623cec79c83b7000639cc01580510d4a1b2c6238e9f01a2040c3bc40d1800639cc0c8819516ca3b82018cf3b1b62024421b803108d2000c739802b0122340468183f10812101420184071c663cd41d884e9028e053c0a68ee11d8249741a08f26806336c40488031077e286a018c4eb1e76000c739802b1e6a0ec424380510d561dec2568365244a15f479e4005800639cc00280c31d3e03140684005800639cc0188005011236c406684e8800b001479d8f39000639cc0188f3707ea36c41db84e8800b061c79c80ad000639cc0188db1034a3cdc1fa90d109d21acc1d383b90d8e0d7479e80eb000a30641d0839d096e3bec4be858103e633146399339280e0e2a0d2c17b030f3ce479a8c871b6105ee1e086d682c7000c7398ec1029a36c405480911e6a321c3628f391e7610dc07ec4fd08d10016002835d1e7203f41ce80a102c6040c79e4163800a3ce41ae80fd0dae3cdc0b192731e7e40ec1ce80a3012234046818f2702f6061c1c58e190b02292a0c3c4d7047e10920bdc35d007a42741c684d726f20aa20b1c3f107ea0e3401e8e3281fb3ce46d880b1000639cc01583a707860f040288f3d0d4a1b2c07e8103901202442e28f2704e63cfa07ecf3b000639cc2818c470322)) (q (ReplayFast.packedGroup 6 0x13ee34285af0c1a13de7fc856722b113a62708294878b13a426284f701ce23841e284e111c90f1626284e909ee039c47081c5078a134427288e289ef038453d9307095913a607089ad09c713849838294898b0bfc13981b926f512b627080b2895726cc07388e6894f21845d0449f83de2612234c573011911968f08dce88b7083453844478b5638142504437860219c49a9442b8b56301a20dc629179d02b62b880ac819b03341ef441989b24e2a11ac6651c5608d220acebd1d69103626d81712106045a204c60b20a1101e01484e8825b3be409644058096459a1f9d22728210fbe2b78fdc87c34dbc2bd425f8762097a1efc519284d0f7632b931687b70c0497443cd86ca10f468887d282df0504330865f0cb62f745b590fb02de080a1e2c683096614121e0c4b308bd09ce1688272877f19544309064819b16044ee8dfb019a40e21bcc2fb1f0a4e9a1adc2fb05d907a61a881e90ace183c70c875114da1eec2c0863514d107a61ad8a5f03d20efc06d893f03de0de43048a6c86f31a141bc41e986b6297c0f483bf91be039c8f8847b03d60dbc29f41e986b629242cf80db09b624fc15181ef20ee28d41df85191c3207a490993f6877f0bec06d8a49107a167c6fd860f031e14e49d1911f272a0bb21adca5d06b6237c30787510f76386453683bf0ae229a43148c9714ca11342e685ab14d50efe3a887bb077e19ec221901c877f29748da8a6486b70d6c0738a5e86b7183c3ab87ab0d3240ac3a887f121a60b1c81883af146a07ac156893f1c32168417c8a6d06b629aa1d7c60f0d3207bc953437981b62edc49f8a35049a29aa1add07d256229a21acc2b926b50d465338b590c5a2df44f182af110a240c53e8e9516e50d1e550830b16710d0610685b91e990cce1688a608623174c99242a79776128214ac311144a0a9c4e783330c520a542b387ec852b4fac14a4333944215c49f584a1132626c2153d3eb054d0c462be831117f50c7e759915d07e61e62188c61b14150a9e05993550fe24b344d842958b921eec9aa80b284e71a148a4426d8b4209da12ecdfb2815021e043824504ba2bbc70c8af30b0e1bda12ec40b04ba2bca134c57703e64c24296408784d2021c5798a85215626fa043c08715e209b413489bf147e138c98c426d8afe2b32134cacd0afe26fc0f5826904da2bc428c81ef12a6509c70c8af284db26fc13680b30c1a09a456681ef12a6036c569844b11d909b64df81eb11de09b4579826904e64ac45088268850f3a0c3248e8e84e709a42d081ef12a509b60598a850afa160c4df426995de09a42058af2844f07cc11393430df509a612e8aee84c7478c9cc425d810e2bc44df8791237d021e3148245010e4112122cabd115e02cc11fc60d1fd1021e56f80b308e226fc24a8a3f010e0384995408785a208fc1228adf096a2b3405989bf04ba2bc451f89f7041a021a122cadf047e12d456682d1016626fc122825d8d0a29848b98aef0ace4a3a122c23f137e28fc05982d115e20834043929124560d240dc8e8101ce23ba11fc2d1208628fc578820d137e000c948922b13ee0d240dc88ef1d0208be07380b284174bac48c42018b9612820f4c65705f64b4c03341dd8b0207a20ebc4d72101074e2e3915d0f7a175470141b58e8e222a0d4c291207e09c20d2cf0d00d22f920d1c01d00263c8c0fe419b91b60b1a0cac0e708f5064e1b885c283232bf45b8418f9a0e14e20b3c1672072327a0c3d32f137105ee33a82ed05e20aec3a5416f84c61a547ec4167993e3fbc0b2c51b0a79057e12e911e829f0c7473f414391b224b44948b5511d504fe50f8ce4825b12ec4b5411b85f209e49cb80770472009a081c237063103f62d584db0b4616da07dc60d0c1e26aa076c61326fd03ae106800281ab039c49040d189b60c0403c82452349031626b92d2816729fc4ff82af018a2f1405991bf178502ce0598a7e818b03145e340cd8b4232249588043041503160688b570afe033406289ff0c5229fc5aa8bc30b021fb406240d1819a4fec06240cd94fe03345e180b3816625ec2d080c5178e27fc30787510d321e9c815888b26322f140f592b0819b2c5c53f830b162e29fc81989fe818b2f247148a7e816729fc31989fe815b16a44c94091878640ea044c1f1126900f601e858905460b4c0ff8f011b7a08742ac8002807b00f415182d31ec900f62be8035854607fc50f82d31e0100c62bb8928805719cc3328cb927d9001604a828f03a5000e0448f35006a0efc79c80311e6e000c1fa8e33007a0fc40028ee118863b046d880b1010e12f407540039b6200d41d380031ce600ac0448f35077e3ce405880510d5a1dac0188f370856021c79d84ed08a502260438f3b006a0e9c0018e731b6200ac0028ee100623cdc6808d03090e1bcc79c8439078e3cf41118efb01121a9c86b84ab1c6648e40b28167055605bc8514089800639cc0438f3b090e36c40188f3706ae00d401583a70de63ce41e38f3d04463bec0028ee101221d24829837907e20fdc719930d028e05640818ae8810f00d41d38db100623cdc1e283c907823ce479e8f3501620fcc1ab80cc806b021c0568f39011200d479a8db1000a3b8404883b10e623cea043c0ad1e7202241ce80191b62001477080911a02340c05990d71c663c9c04381670fba4d02059c0311e6e) (ReplayFast.packedGroup 6 0x16c02a80591c72028c05080c880eb014c17080750146028421f8325035a0c6203ac05305c20a4c03a90cb064e406c8c391030646008c06790eb20ea0fa2193c09f20bd0c66029832100aa0a4c02c8e3b0cfe38da03ac05305c2490c03a8d45035b1a24149805700aa19d203ac05305c24b12029c33900a604bc0d6935680a70a4c19c86ab00ae015402c80531c3608dc86a8e23064e19fc70e40538672014c1748479230d014e9f4813305260b8419c86ab01b6136c2088053012a486c8d2924704060e142db405382660a4c1708339060218444ea841100a6476456b8075008208d2029c05302660c6432b86ab09b618444ea8055080616d48c382eb147246b4314863704363622355c41100b6015402c8f531c7236bc11c8237003e430c724869b8cfe395219cc69b00b6015414980591c7208e46d7801f1c920b8419c886b0616211234dd01b05c30a4c180805300ae015402c84d505c204dc6bf8daf02e6386c11c82370d361e740db80f307ce402a34dc4d5060204dc0b983e3036d0b8634d80db24f645fc02b805910b60b84250469b89aa0a4c180805700aa016435a86ab0d5a386c8338e1d0d361b1a356c6b50d5a1aae02b8059048a02cc7f8860d182d1a46433830710a5174e42688b910510a4e14980790ba60ce635984df10f50a4e34884d50d561adc26a807300f2015c02d80591c3e1ad435f86c91daa3b1476782931a8a468c05083388d93113427088788d7f01e435f844d0d8f0c1c42746bf80ae016476282591d911ade82384ca8d6b015c02c884d05c220a2348c0790d561a4435686b38b9648ea356c691026e1a6a355c05b00b221ac4588d6d0f561fd44a488448d37015c02d805500b2343c3ae909f0b96216c7f8886e8d23015c02d805910c621fc6b684df0f6a21ec39781371fe2213a344d2c525ba0c8a33ace1d0cfe388a31ac60d2479171e39586bb049d064e0c985c70c5b12cc0904627828232ea2e3c6270b8e203a313c8c30c4e0c0c02d80591092188c9404627906a064c26c80590c4e217c32b862d01da22ec2bb81f327e6230a316c62710be064c17181c10d0e015402c882103de1d64156896b051232848ca46279172182639585e98f56016402d8d6d11850f7668288948327015c02d805507ba17a40c988ad112a34143c0878720561dc43728835109234b4407926b104218240709069113d18261ee85e9032606e402d8057115a225468287830ebe015483a86088c3722e441a46099a1e220a0c9c19309c222620c9c121103e12d424a86850c22015c02d80550c121e1c372872f0c4e22e430d84e5110e1db469681931fca2002313c4dd1055186e26e88528c13015c02d8d0509ba221a2f4c3dd0ba7228c272889a87bb015c02a85d30c221a1409086090bd20a5425a889b10e602cc40f83dd1762134c402887d1a5a40bc23b45e98c121a1430885e9103e2ec427088008bd3207c1ee84d30bd2186c27088868c37048424a805700aa039c69686df0ee2124483484b50327064c43c46098d0a18443048851104e015c02a8e61103e2ec43fd46098c1217a414a460980ae016417045e989c220aa2e9c05b00b220d446185d310be22e482d872a8ba7230c2e3880f05fe22d403388490c4604dc02b805b00aa01642d585cb2502220c18180790c4e0bc486a8e228b97016c02a80591a1e35746b645c7906a225402b80551cc116f63118d128b6f01e48a191d88b6b02fc23185a3228516ce89582788b2b009c9d193348b07087478c45738cb240c438e82b1058e07bc4aa455ba7d2019a2aacc83190a19da090c2d10241152e0ec91fa8a6712ec17744fb8432028c8ed441f8dae309420f44f7812a44c2271c21b248a27dc94644c5862a06aa24fc5330b1510ae62a814e81130f140448a0c878b07cc24f4269a07637c2090c269024226b413484e109c60a52090c1210b5e4b0c3428ff9041a000c2a9922b1ecd0d2e34685c884d31a1409085af0c1e13da0a2c2fd069609544b541218d0a3fe4961854b024213ec2c3814516ea2f841d092fb0746442c011910f014210ac08084931d5d05160a286851ff213ec2c38a7c828b1a147fc92c3024213ec2b3864f0c2a17cc2fb845109c22a3c0a28d1317d50516181831515c60bdc4b5834b069a0a2405d82a50d361c3a090c121098a0f143428ff90ace4b0c0a2858706de15544cd894d055e09a22aac36f01d247945534145a58640ea090c2fd0a964b0c2aa8121028a15cc8d441458d0a1f6c0dc90ae824315542ad81450241156e2a592c30ae515563428ff92586152c2c385550ab615cea038a428ab74084090455594861a1483d9407229d152e22f84c5078a1a147fc92c309f6161c2a58555151e495448a455588e203a4474936314d1152e0748a8289f713141e286851ff2159c27d81f3233113ee26283c5258603a455344c5a586283c27486852586071426244e3838a1a142828675215d1316272850509a228621e2c0e1078a138c27d43c58a9613ec1e292c3098a1384117454b81c24c1a117c22f124513ee1e292c3176a4b0c1e28a0f01ce131448a43c589f61a1432785f7078a3fe4961814701d6154c10d89f7245625ac2ad88f1062a3d6a27dc4fb0d0a4b0c7fc854b0aaa154c915890d0ab716cc7b3455581d60f122a5c3c50d0a4b0c17f853f81d614b64fb922b0695))) (q (q (ReplayFast.packedGroup 6 0x47c44704529838a141a25dc28f24ad0e1625d813905dd062e0c58384891308344dc444985f239149b48e171fbd07a60f489a6846308c48d5433d867a2c9c547830b1582283a21fc58724810cf604682b5047a0cf215ac43f08920ad4507860f23aa261a224cbe1011a1124a0384df17b111265da8beb1726412c3509358887f18b404642b5941e0abc547408d9c3202320e9c2fb25a503160e98afb08922c6c21f8b1f0c22031458c850f09121a0c29485af056a2c1c26b9081182a2562062c4491636293410680c5160e112458d81d315f645ac3de8797149a18942d7856f0a9103162248b1b018a256452686ff139103162cf843f163e29342248b1b03a62bec34a852905f2031458e81b5016514a62248b1b149a131455b443f889210fc58d44498892386458f44c183ee14a2224c4c10891149630188aa8983122422cc5810c52325a0e9ce19163e2c4c0e986830959074e70c8b1f149a2c4c22c848917ee12bc58d857109ca2c5426885010886074a244c4ad162511662d58b1c88932c6470289c8887f15b458e44298ad61122213d0310bc6354a208d2031349064e0c98dc48807135c34a80ec87ff184c31743fd862a26f2000c00127090fbe0008aea86c700041b143e980021e321eec001243d0e26000878e870b000469a437d80021cd2008c00100210dee000869286e72b14043435b852a30c4043405b889a016a19ec57f0b850a5e14b828b06910ce62c4823d0b150c9e2d587de864b0ba48db43239bee0dcc4f5431d83de4f320dac1b507dd0c66530866525610b86978827885bf454407392b6852707ac8d9426d97f215dc54e8b5517fd092e2ad9002847b12d409041f185f6250a0d6c1a1246d064e7978f7c82c715dc1a8404980920bf434291730a5a000c2dc86f702c615fc90a416384423752024d1710bee04848b9868505fa0124085908306a60d3491581991d3248446d5404985fa1a14024835322e61bdc836837b242a4f1c653404980023ab4024906d0dee04848b9868505fa06cc0888e851ba6030c296800324720cec7c3917b050632dc0c4913f211210a484780b1278e3e620a9cc01041a2a7a0a7c2ff013e0c74097814f02e205cc816912325f903be17e826c80eb16ac496405ba25e1eec2e6405980f2331a02bc2ad06b5015607080d080a7183432c4009a466412c6bc86a10911001e4fc88d900d224e2000ce19000e064c414883b0002205c02a868a800f00040048813000e000400480531036342c371874124d1014e03a86830012000425988150012000403a935f1c0e07cc44881dd1039002603a800903d607bc41281f100b61c2c41892b1112249e425040098012015402c824b0d761cfc20788248013183c91e40078002014c3fc86350ffd0006004800101de001c05988a300ae016c02a8d050f0e1b9469682948003001c02b805b00b2054c00091a1000e016c02c92651149000600380ef00ea1a0c0b187b302a61d843da872f0dca1eac02986270326015c02c81ad10d23fc4000885510f60be47eb41ad82c61ecc3c287a500ae016c26085d70f99058e003805b00b235b40a9c8a709ca2272077c00700a6200c27288008013001c029800909be200a004c0070012137c416888901ce4a6c4214009800e064c26f8868800f001c004805b00b235b43da872f01de064c2e940ef80b601646b687ab0fea1ed439780571fe2252441c40098326001c029805700aa0164405885b10de3fc439686e310ea1282003c07500a6189c17c823d052606b400388b109a2207c969400785f201d4029862700b601646b685ab0f6a1ecc3d587ad0dca1d843fa87bb1292210400088050d0613447ec8bdb100d000600480070002015c02d805500b20ffc82583fd072a49940a9844b06fa058c07741ad85be172c0d687fc85bf202c43f8d0b19f2346a0d6c05b00b2342c37086e50f5606b2149c23d05f2064c43788630326014c03a862700b6015402c8d6d0b961ecc43587610d0613441fe83ff1fb2110c22588710a0108f60c9805b00b208f44378d6d0f560e54414423d80ea134c029862705f2168c969823d0bfe11fc149805b00b235b43d285d924ca1f34181860d12ce3a1c447423d89a6014c31382f900ea168c969805b047a19f42ec880b1162068481a8d0a847b134c263807500a6189c17c85a325a608f4149c8b109c2227211ec3e509a6016c02c8d6d250216ac3d687a506061eec4b385a300ee08f4213838924f61f3211ec4430b9901d6461805b00b248d4307883480a701d435d80532096225203ac05300ea34ec410407580a6015c02a8059047a01d409b88c30526386c6d790d50b56388a149c23d00ea01cc70f407580a622b403a85e90f0508f6029885f00a6182430d407580a6015c02d83dc80a7064c74a805300ce014c03a881b09c2206203ac075010e1384429407580ea015c02c82df0e561aec69d41ad8b3a175432c407580a61a442708074819318a4944407580ae015402c886b048a206c2e38ff080a7032414980751b5e015402d80591c72014c0d68e4918560cf20d6c05b00ea0154149869b0526015402d807500a636bc8c08e4901920b848268e150d22124c7288cd71c9608f40d693390b42322211ec05500b6016422c8e38835b015402d80591c72154472985251c5e08f471f40c985c2014c14980751b5e) (ReplayFast.packedGroup 6 0x4a5a0d9c28f0bce17ac88180d10062184c3088589252e0b4c91140d181a243ac14685ef0cde18441698d4321260bb40a2ce19128d03461a18c2d03720cec1a183a70cda184c2f7866f0cc619ac0688ce50fde07fc9148145243a317c12392070aaa1f1c0a68cb481a307141a1803101760f246a640bb8c2618442468e4103e64a7c5f4403589c22eca018ce19006a19b433180bb063e0a7406880a5006206cc0f4c4b10a0903463098611073607a2018c03501760c7c14e83650c2618449e9907306a20c7c14e80a50bd6179c2f7866f0b7e159481e8291156a4d841588e5b229a2214070845d0062181c308861320e6196439793d30cde03444dd84c51a5609449a74365814a19b42f685bf1b060d940cb84c906ed0d9633f8d6086a3184c30881e8863f184c2f585e70c22315466282a5063e001497940bb874e184c3088093012e02ec05f80b7053e0d4450f831f19e2308c6608c4f25e60e641b292f9098a0fd46764365989e435c353909b0cd60fc467b840723d6051c0a58c791956033c64e4035874e184c308866b18e60ff405f80b703860fdc97c836507e233dc1b78cd7006a10241238c3d213231ba204c6110c2600d483993d3048e06546358577259d0fde336866b084618443098035048e102483993d3098a13d461a8d6f18ce0fdc0ca87c689eb184c308844d0aee3012262c6130c22499a24dc7c7213211be1fc8194881330f46bb8d7121e231ba1fecc732206184c2f585e70c22029400281e9a5e607a21cac6130c22123494f938709350dde309861128490d463099153227e07fa09fc6130c2207fc09f431f8c26184466f41e98c2216e47888d8283a7184ca0c41a78b5630320c8c61303fe069a072c3070fcd01a60c881e90c5a07a4034819106ee0d440e988f501ca2aca0e9c35106ee06440e9831f03d201a41fe80e5072a4d7c46f437786ee0d460e981910c520c7c0f48683072a12cc64b81dd0ace0d4483b911316050dde1bb83fd863e074c1ca8ab326be28d21bbc377063e074c1ca83fd263229221fed02b063e183c34c439580d206440f581f325620d421bbc377063e183c9b38a5e86ef074c18f860f032207a434180690c220e541a8923f26ce065449f83771a66135c52e439583d211640c840e589b203920e9c1d314d2074c5808b5b063e0e5448280e70666170a1cac1e91d2a0642199c30b055e11c416187130e360b343ba848a863f170c4ed81e9063e1344199431f863e2714952860d032207a434184b31ff50c7e0e989e5032218a45d781e983220c7c0f482d1276a0d4470284e90b850cce27289de83d307a453e8afe84a7094c19841e983d20c7c185819100d20cb45dd873b0e2a4f8c1a892b103d64f9a0f4c1e91c0a269a18fc1d314fa2dd215bc5410a7d094e9f1873a83e3195c0f8806683a74ff4a0041638c1e5002072c65703a501a607284a101ca269c0348bbb1389039603480e51c0a0d4433986650cba19c47ec8a490c66255a072ce0503ee07a2040c511063d01a603485a101ca0d42034c0690cca064404080e506a229ac4b786ff06662dfa072ce0501031284034c5ab03220b4403486730ce2199432e819101ca0d440f48fd914c216e46a88081098a01a2072c0690a46058c4d3825301ca24fc9db89f084a7269c03481910092159c889416380d20b540c8812102c6168c02485670c7a444c1fe86231a2613d4129416380d2182c29180e50b7202042b4858b1f3d03960c891730ace155c889893281030adc8b1896c80d301a40408571159e0e5407285a102c50e562cf816281cb25b453489e524d61c6435d819102422d3418e89050966019a040c0690322159c459406981ca07a431183510b3e19cc332865d0ce23f642d581910fa224cc4de89d90b921ef43dc87971fa2222c34089e5060616041ca88d322b201a469b808118d90e562cf86730cca19743388fd9271e019c2838cad069d039607289a7255a1e7c1ca40e581ca16ac2d1924b122d03960c88121092a10242f182af13b203944ed44098c4619c45aa84090b560c8c812440993b20f441eb89df098e11bc191840889eb1a3c0c843059f963c4a129d3c30529064670c8190849f16ac2da4191832227a20fbc60f26cd06462b68b0503220c145604191832215ac483824f0c1e1dfc3ca81f709aa04dc1298b7916a229b43b780e90b1a13d2129c56b120e093c09b8e1f01e6494a127c97103de15ac483856d160a183c32c8e5b1fd23f6c38e8ad1060608a402b82c083ef15ac483856d160a183c43b85c715a219643a1871103ee036c4b88fe906620c0c0ce824f01c20eba127c2fb09b605dc0b891c500ca04cc1278253045207ac9898b6683ef15b43078b050ad6241c32c87110e86171c56882fb06a2172c4b881f7066247a4129819d01c201948fe45cb8c1e15ac483856d160a196438e8743264229b22e3c56b120e15b458283070bf22ccc4b845b58f5e1fcc98f8b848ad72d7c073856a8adb27a430786590e3a29b44f4856d120e45445af456d8ada29f45bc456d93d215b45688b83049a25c42da84198d0e1a5420c45b585620d4490789ee8b3b188c18a87271d6d15b6536856d0c460c0c32b868713d216744b8841906a2483c0f98a9b17051676536863313d115b651681c10d0e13642828517032115ae0748a6c8ab7237407389a48a93)) (q (ReplayFast.packedGroup 6 0x2b40e98e951659074e0ad818b264d056e113815b254602ca0adc15b044e074a0adc25102b6075c0688685015a0bfc03482d1056e29842bf82b482b7056c0eb806906e20fc4068838b05a209b2128c15b03ae01a423b87730d420942136c22702b60fc40eb806908c6112c7c6425182b6075c116d33100d1089e06883c10159056e06880ad078208b411380d1015a1a1417f81b905a209cc2069197040a056c9ab422d800202b4068868513aa089e4a08b9683af034411e818b1642089c0c580d103ae02b421f85f1264629444ae818b0c6627320ebc0d1045a12bc090818b139a2fdc59881d70b222942116c0d1047a062c590822789c22cb20ebc18b01a208f4597418b844e075c068818b142e18a42c08c970c55089e0eb8a1903ae381c4d7418b83ae062a0f4c577021a46420ebc1f701a202b474a81d3917e2a520e1c56f00d10646157830b0d3d03f62bb822681a3386450e826d000203f405680d10b42195c0c890271695064659a8bff0b562e6454e40d180022bb45ff8a1d202203f42d080ad01a22e6c44b8b350b56016c5fa84d90d2a405207ec991153a18cc50e40d181a22fe407e838300d215fc5e0860d107e2ffa07ecbff0b5602b40688bf924be036c4c880fd0a1a180428d851d06f22f04576860d045a44e207ec00101a22fe42cf85370ace2ffc2d580ad01b603f432b8067204e2cd42e487b91fa2252454e40fd95da02b40688bf901b626445ff824d143903462bb80ad01a226442608a1c81a303f45ff40ad9c3202b406840c3889601a2056c0ad018612cc34181910c1e38143a88a970f7607748378a98836b0c2c38a873b1f99030e06181f70323030c70c80ad143a1a0c25989af0322285c0ee8e0714310646061818b935e182c9b34179890a01a2061c0c314a2273415788f9110a031209fc37500d102b60bc813f03160a540618b2d015a2fbc5c69032815b0a540c8931924d607ac4c683df17e602b45f8419181862cb438a873b171a0cb20c5c13f0c5607dc0619326827f04fc06189af14a22a540c0c60f035905e60619011027e386454e8b3517ea0684985413f818623e44718bbb1239047e00081d6821b07cc9a140d1943a2a7448f92551781030e06180d1143a247c08680c301a228740748a9c821b039c5e040d18afa030c808926c8187048425980c301a22f5c11e806901860b449da84e115120cf40da86b081a3030c951823d00d2048424a8526818708f4034829512362a5405982df17a9029e1e787d7072e0e4a030c0fd037900e61d48068805f030c0c5401d89562a02000c10d0cd600043378613014e01840ff935b0396005c068801d0c2234c46148d0d19f634843e780391a72163c34e802f074e09f430981ff048e48a42a080010c22154469f842f00a21a9438186f1080a44048d581790626040469282d319360cdc0be8cc8821b00740008613021a07fc0ed9121048e332c0218d311852316c69483f9075a4262086c0a700c300040308c2881a30004309861101a1029e00086130c22029c068c58925e634e2053c0a70002156469c40bb9c32287a053c001003a34c42e285611a7d01162b48468803b011400e80a70002088c670406199c2000410e8cfa808b000461440318b562f4a00ec0010c2619bc3358031003900e60008044803b00740008039008b08846144039800233ea00ec01d00020f1c69c403183b20a449ad81fe803b184c21c80138af60e72000c01d002600043098611241e30f2009c001006202fc21c8467000200c49a4843925f602fc00985eb0bce00e41528c55000900e63098001006230942bd93490c221b5c03492c901a202ec25b920f19ea19b43358425008a34640e784fd19b602bc0c08d71086201841aa8019004610e4023866f0cc61e8407a86391a32353c0868ca301860dec1c48c6304f616fc6c1403180021b5c336866b007200c42124039803a000436b80690c2618441c58df1096e13ac9078d711aee00e46b440d187760ec46b440bb9ace0ecc6bd4061805e00b467540319c62107200ed34900030004009c01300c2007402e915b22810006018800103864dd2053c4430c0e4072000c0a7000200c43098338814f029c00080bb053e386409f40bb81a2029c0e1866f0002198c1a6803101760e6c64840bb8792047a053c0d10cda198c0f48001066a00c406886130bde19bc3088191012602841e383c30aa20f2405380bb091a094472d840b27ae0e141bb40a79872359c6ba8d5b008e02c49a286a9014d06460e98190863f13846024191800200c41e4839b227e0642128d29f259d074e308848d00020e6c89f839525de18cc96d41c380020344018866d0c2617ac2f385ef0c220254051828905160a3c14e8339025a4a5c85f90e3032202ec2468cd50367396c043400180020a2c30886130cde19ac01e812b05b1029e66c8d751afa05fc1ee4001806206cc64c80d1074e0a8c12382a90256029c0e1825103a6399c3099229000218441698d4a80031844000924f09e20f2c62593c919a1000621682950166000424d8c4a8003011c0c0831f00021f1c629827d18ad0c7e0a380e7243a31ec63f9169080a1a92128c1b305460aa40e1812b048e326406883a704a233046118cf1189e13c484c87c7052a11bc059425183660aa40e186110062184c2c48c730bd6179c05d8edf0b7e) (q (ReplayFast.packedGroup 6 0x11fc0564481890202b2268c4d501590d6626880ac82071954056405f80be040a0d7c2f70a65001604f8004829f06bc0a741a585f60d6204dc2470349001604d80048b87065c5f3437785f23f7a1b2c5fd06c909769f5825d210a1d5c83987be85af11c4310875120963f8c3f887ab055a167212ec25d090a0be42d085170b6a0b5c27280ac85af01541bb8bbb0931097612e8655091a2d242da84d101da170a12ec4771692097426280ad091a412c3bf87ab0f0a0b5a2e1c89709310b5e02a93eb0fb20f2416b8fe084bb4fac2da825d015a100e272851684bb100c24c853f16921d443dd85170c421f7c183848d25fe2e2412e45b5852a138428b457d969240722abc57d00aa12345a484770aae002413384c50b3e3f6c8ac940303d6159c8ef808c8b3b2ddc83c90628aeb15d4034422f845e0a522cccf69097a3b1a122c295048a24dc72d426984d201a2000c001073d11d615882af08450f3642b83cc88db11cc236435985764b4218fc2f906b1029e98a80a6826b099c2cc831f1a79016e09a80ac80ab016c02a84a103ee11d21d4ce190751164670c933e8487386412140319c3200c2133ce1904cd122670c8488800f386400341879c32061a03ace1900e915ce70c85728417386410541a59c3206922c6ce19119d050e70c81428aff3864950457d9c3228522b7ce1927a915b670c93d68ad738645a845699c323c422b1ce1922c9158670c894a8abf386453145559c324dca29fce19106d149e70c880c8a4738645dc451d9c322a4a28dce1915cd145e70c8a128a23386456144f59c322e2a269ce1914f1131e70c8974898b38644fc44c19c322e5225bce19110112ae70c890a8937386449344999c32275a246ce191385121670c89b888ef386450344759c322d1a237ce1914b511a670c8a8688cf38644bf44619c32266222ece1912c9112e70c8822887f386455244319c322552211ce19148d107670c8ada8833386442e440d9c32253a205ce191201102670c88f2880f38644c544059c3224e21fece1911b10fe670c891887ef386447543f59c32243a02ace1900aa0fd41fc80592539016e70c8ab080ab128470c83f71c3201541fa88c500b60fe493f879d07fa1c3c0fd8e1e87fb135409b82fd0fc6132423f859487f338642508ab127ea03a202dce1907ea128402d860f0d3240ac959405b9c32036c9fa40559c32015425093f5229a2be202ace1917a6183457c805b07ea128434c87cd2056427c02a405b9c320fd402c8c0b09aa2f4c3068af9175a11340dc84a10d3240ac1fc8065231a49341b78267065638642d084a122de3c4402d43f987ea0bf496c817687ef381413341bd9c3206f45db826687eb128470c8ab11c3218cc4d043819c3216ac4d041658b3e0e040b243e98e1a02b20d3c5af034d0f76148821713ee4c4a1e9c7171225066e98c873303350d0e26b8342879b508c03443c98b560f5c7ea85df0b2d04ce17d8cbd15b9040e097813300f20c042d191870b66040a1bcc37901590f0626380ac875307cc46c43718afe01a2195c37100d105be32a80ad02de0f6425e86f482df0bfc0b781b90656016446590c70caa045c1688e1916a50cae32f865d0cae4b7c5ee817282df197c17f81b907da09940b7817284872b6c8a68a06810b12bc090405987820ea420c8059010a02ae70c8242810b10641d4805907160f040e084d909d6091c0a3832b241e163c77a8d6b010a09b4374909b0792393c055806b005237821e4c26b1ee90ea6258845e866b15f42bb8266863f386413381f308c10b8e24c806884cf2fa49de831f07522d043438267125219540e282e3133a0e6419a84b121f10cd65e68243032a28aa171caab210a0f3434c426784ce0ea45a042cb8e86014a133c3c91a4613640e0868707a609f40a78c110b560b8c5558a2b055e0c0c165862320c61fd435082670c62117c28b93bc84cf1a1c45e833504ce3bac2e4821f1e250b8e34381c109b20b8c516826b272214121e9caf518220bfc0e08a2b09b2167455543cda05649ac51543cb8c1e1f321e4ca2b133a18cc55543a987520c2c55543a9865a304439c8fd120c618845f443998b46135c136439588660b2472f43859f1612f4765427f9b3212f46ed424d8ce24f720c6c9cb031a3814592418d9652093458480c5031a2c8c226904b0d4216ac2e6418d8726093458480c51396183c594886520961eac350818d08b20cf2126c9cb049a0e1447b424d8b3e2ca41c980db03e2256c1268ab8831b1d443f885ab277649648c4857111da446413f83d316f6113c0c683e8870b0314073838480ab1ccc86981eb00a90e4e70c8b2a87132fdc19e438581d2293a000c0011c190e0e00083cc86f7000489d437980022ec21bbc00126090dd6000900c83cb00040f2436980024f121b2c00126950d6e000902683cf00040f34355800227521a8c00121010d160008dfc868700046fa433b800230ea19cc0010ac503e600080f8866f000484641df8002077a189c0011cd10b7e0008924856b000423a42a580022d3a14fc0011fc909f60008d3284e700041a2426d80024052128c00106d1089e000855e83af000433b41d3800218120c5c42508724e6a0adc8af06b5034626980ac80b3000426c81c10d0e0bf42d1811f00b239a403c9357260a4bb45ee820325bd02b60ad818b01a2) (ReplayFast.packedGroup 6 0x4dc031938908e60552081c00f0ce2022c0998103024a0a8c17d8067228e053c097805505a622ac780860105760ae42e3857f230a412c29d847d1eba1eac350856724c60232081c2fb0116003c033814f0ce219940e081032636359480083d48207022c0338007017e04dc1d7840280c7134c31984c4801f003c03180550cae022c033835b0c1a1f347e8817b09ca040a0bdc4e5072504960928140825f024c0d8812f231d0496092814f01161692092c65706b604920a7c665011606f20a4d03902c902fe04580bf08ba10340fb8404817f050469380550116112c206814109b21a1c0a78443017e0c0c18d8fd306e216f205fc4430116050434381bd098e015432b835b03820bec1a780bf231e0e0409181370b9a1eec39287ad0791018e00784e50a45003e09b800f00c602e2007c08b05f6003c2ff86010be60a92007c0b909a202b40a0814909a2022c17d860308fe405c3e0937107d608ec3609029037e099c0b9800f0a79052632b835b05f6134405081438a4a02b20a0c08b00cd049601e808b84ba022c02e41039292147206ecb0b0999022e06e810300aa036c17d85ab04ba168404583d70c1e1a643bf87cd20561e143d285971fc2177c2f082291faa0b0409181eb05e243fc120410381ba01642aa40f78a663e5206ec4d1026e0bec05c83e9015a018c2ff836b0b421654a1587e30a7902ee05c83d10b3502de12d85ab016e17243dd912f04b902e609b84d1099502de2b391df066902ae081835904d9022e27284c0810b02142c492f301160e642b485b91b09022e0468267000e382c9798267011a02ec83587a30e021224112408584ce021404680071c160972042c08d010a16a402a4085800e099c04692f3017641ac2c4879b0f7607fc6ac85cf1e16172c62a9141198a28f4042808b09620f3a042c08525e6171204dc4850809023e1718cf280ff11d4161407581ae074a02ece0504cd001e03f8007010a01741fa80e108ee2d2434381c508ae13d42588187055e023c702869904ce40ac03a85a105820a4c046408f88ee119c2e3926b0d7a4f3202ec07f000e02140c3805d0b1a026c1fe926b2056023a04dc0070136017430680e7010a14fc17b84b1038a1a1c22985090a0a10ac1818fd30b5a05ea04dc0070136021403f818701ce1234306831508a5026e03f8007010a01742c683fd283e102202ec007010a097402e808f8c1a1a6202ec0e72056001c042807f0962038402e81eb07520afc13385a1236602340c380758e46083431282cf01ee467a02ed319030d001e316808f00ea001c07384f509ae0714343809b0886141a003c62d08ee001c28b8471011e131424a805d015644f4221836f027e099ca0e86d719b902ae316809b86e215f2047c62d1692020e0618371203901d6003849500fe18b41fa83f908e201d404184aa80eb18b403f83fd06e201741cc80750c5a0bdca0e814281070cac89e400780fe18b400383f50106135c255832b01860d641b8805507f61f0c7314083838a1a1c28240758812507c2c6400781c24c1c03f862d06e22d240c3800700ea097407384f50186268c02a407580fe18b41b88b490b1a026c34580b6800f001c316808f00fe071402e80e10d0e167c1cc91dd16c60d0c2c681191a8e32fc70981ef0909001e03a808f038a1a1c29a8ac903d601fc31680ab01ce09742e584c5000e020c1958e4d195a38f2055c07f030e2d247ff847680eb01fc3168187169202ac03a8fff04b901d6055807500fe18b40c38371038a163481c80b90136020c6248e4f0d163964243847681731a1c56440ab80fe18b40c3808f06e22d2402e81eb015616340f780b709ae167c8ee827323be28248e140b78b964072055c055073203b412e933306b2039c28c84f527a20232047c62d04ce132403f862d04ce163c1b8805d030e01d40ff839904ba02ac131407586e207140708edd029202dc75f405d80ba01fc0a081030be203845d781c518ea13941fc405d811e01740e2807f02820f6404286610cbe1a1c367814900ea0c2463b84bb1fa6141a047c07f0cbe17c432e8687011e2ebc0e293cf25c2351c283408f81ba01fe070868709b2331c0e082ff109601640b885070172170c20b86f90e42023c00a807f024a0a341f6441781c2331c22f84b10d0e13640e08507017201641ad841700fe006461245cb818613122e3c47703de119a2e2c0bb0ad23c7a05bd083233d00ae1a981d7016e09ac01545579bd23672299c4bd1d99135613384c983e6097405d446b8af239c423544b98ae215dc5534401838615d4553415588ee11a4319846682a311dc12e8007098a0ef424c840507fa1d5c32c875f0dca05540e2840102a21424195440188864884200832b090e12c47164485a7d6155a0a8c687038a140c283849506b247e43b987770ebe1b9444984bd02a1114e3e68fd1090a188c9f58680877b3fa41858484874f0e9c2294051874e0142034c3bd00d10eb61d68068809b0134034404f809e01a21dcc3b900d10ec61d88068876b0ed403443ab875601a21d9c3b300d111462288068876f0edc03443bb877601a224ec49d00d1128e2518068890712e424140ad899202b2265c4cb0159133626680ac899f133c05643e387c602b209cc13901590f9e1f380ac87cb0f9405644c3898602b209dc13b015904de09b80ac88ff))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac3a887f10f76002401e82f700b600640d884e127f2148c07384df058a07ac00b403d80ca016c30784611ffa00f2032c0650c6611a2032c031075e039c05b405b8012016c17e80070c1e1d443ab86590fe21eac38e81c100fd016e004800723d203a40aa40538c1e0ac402986590e3a0b0c0188009000e1642029c0310562014c270888507f1014e2708522807b00c4233858d20d2101a018c03d001200c402c808b010e138428d403d801200f401880591cb6135406d81b905fe07ac2d084a50c1e196438e87cd213e038402984d102e205dc16e805b00ca01cc18a8d41087e134c387844d2751014e89787f109be10fc311831520c6015201ec009006201640458037a29a02941214031801200dc0a08063017e001c1b881ef058e0d2c38e8053006100de01b8009000e00f42188633084500f6a0f846109c2101a01bcb490ae5004630684710c421792007c4a3027e0372004c0ad0012003c20584990ac6183432c871d075e44b422e81d30a2100260078009015a00f4008860d0779004630680550cb21cbc05d85ab0c1a196438e80e7058e1d5c3d586e501960c1c1868419110a065407182b3097e178401b859706ae1a5c00886db0e12422c8d78d2c819718343ef85dd110902ee02a840909560c1c6aa81310bb2048c06883d1099500f602a85ab015a183400787510f7600242e48371007a02ec1fc84ab09c2300c502856e817702b430687510f7600f42e685c906e2159c39d8009019612dc26084e1065a0cc4186819f017500f60e9803c819728146ff81eb23e216d2056c00900aa003c06283f509ea16ac68a8267169245640d68371140a02ca004c055001216ac05681d308ce003c1fa8b490b8e3b92056c0c5083a157c18888968013015405680cb001218343a8873b0b561eec28d84e1010e08b419885cd09622aea004c0cb0c1a3fa406580550b5618343a887f1259a1a643b8902b061e0c3400485b5080604ca004c1d307e2003c004812301da11c41058e6107f103b6007904b0f5618343a8873b01da183475c844f088a0cc407b80e70a4e0fba07bc48f058617848e84009801e074c20683030c1a002411482f5037a0ab444240cb815a003c288840b03a611740298711063a1262056c00f0c1a1a648158897081644b424c4095812a02b205dc4e706c61d8c1d3400f8196015409780f7001e053c30b805505f602fc30785ab01762eec269851d001213943ef8229026e4db205dc0550b560bec0c6904b09ca1f7c3d5813716de02ea07bc0c5177611a2065c12f08ea03dc0a280cb0206046c520840c823711d40a281f70207183c22e82db00a9032e0a2812f0c1e032c23786230fbe16ac02a40cb828a03dc09783010206032a07bc12f0a2207dc21140ed830208ea06ec57527e102de31983f68157101477283fc814b15b421340958b4217fc240897906c1024e07b8085870a0eb46cb407da2ae03e40f08211048101de9ad81d9272d01763db8116808b062c23140198116093a00bc1d3002e024c0508139035e180c00c8359015900660e980170272024c05081af04ba059402e401783a6022c17c8017012a028c14e8237025a09c435c826f0c0619c403e8019003f0fac1e04017808a02dc055835903a601dc00b83c103a60d64343808b003e09bc8748528803f0d6411c801f0159005e02281d30cae0e6497c81d3008a02dc055807706b21a1c00b90bb087614a200bc0770cae0d6407680850d0e0e6400b80a5038e0d64265850705d24f6200bc5ff0bea0d64045809709960ba4137807d002e084c2b2839b0b1d02ae0e983590d0e02ac89f825b12d6319421c8506816f074c32b83590732037203bc687038a39fa022c65705f2074c12e813b008a01dc0b280b70c064be408d867104e20bac267411b83a604ec022807701bb180c97c83c0816f01542fb8603227e079405b888d0c0217dc2208564816f099c02a84290119011602280190276180c0e9808b016e046c06e80a500fa0f9c112826e81bb074c02a860301160be40b2826701ba4e5c13780b5069e04f405640dd8c0608a417580dc816f0be4338866701a209345d3807d05ca02d473f40458032074c09d81650236099c02a860301160be489f83e7078219c45d382290b5602dc0228134823704ec30181d301a201dc1f283c080ef03441a885a30576180c17c93a3023601dc89f827707c6089617584cc82cb180411281651d0e4e8a112c0550c020ae415d939d0ad64ccc2b3825d0c1e268a09dc25d00aa022c2d5813b00ba183c2d091df233a46cc2b3822522b9093e24d823b89c20fe2112c36f08a2126c0ca80b28277015404582f9011a144c30f82250476099c12785a10c3e16ac17c8567038641746ff91bd070e46145d3813b04520bbc93e93ba849f1f8402a423b811a144c30f8833049d08963dd87b90f5a3f442ce41d384ba089417c81d2844b03140fb846883a7022c30687cd0f4a1d443f8825d037a039c0e0d031036201520dfc137015906f61fb81f7081506c62f082ad0bba16720c3c451052905ee76c84bd1f7d05367238ecd029a3a0a0aac1ef0819054625e8de4826711dc28b847106b22d2423b8133025f04bc24c413387e21a1c0038d53092a141422f819d02a104be5a483bc824b1024073841c820713642aa84d080c7003c02a814f017e022c5a481030246) (ReplayFast.packedGroup 6 0x11640d58a02806b00ac01a804900b2001c00480c509ca0d64157830b0c421a0c2598501036a14142219319033a460c19780ab0e7a1ce4106821d0e9e0b345e58bf700d101660048459000e03146198b988093001c062822b006b00243078e0515021164a008a828033114400c402b800e031453d81f713f5001e00482d1000d003e9158002800f00243168007001e2a2c01a87190d420122007c009005618b40078121092a138421380b2800f002402c802b0c5a001c0078121092a03ac19e84e1265a02ca02cc0090056001c090922b00b2044473c4049801208f4003833d038611448848a90806b13840158035018229ea01aceb5001d00ae004802b000e0124316803505fa1a142968003257a01fc0048049006a0bf434280070a5a00ac3168003257a0adc02dc4e111c10126004803505fa18b400780e70166138400480070d0a0cf415b8a7a806b003c01a80e7009100d6007816300690126004862d016608f41b8805b001d00d6003802b001e233431988e8800f00249da802b006a012403684e1000e003c047c0d501650126702800e806b00243ea808f009200d405684510182024a056c00922e64ed40158121092a3c3c9788286806b00249da800f03e602b401a80c18012003c0908495084d00d60748035016502b6004800f03e64ed4015800700da02b407384ac815b0024015800f03e64ed400380c100d9023e00493b50056003c04781f3015a001c03680d1895a039c060c4e1124102b6004808f015a024c004800f03e64ed4060862d153d0306004800f03e64ed432b87d50242125434282af1d6a1054830871b06561dd4245847101a224dc0608b9c81a3002400781f306b20f149168b90815b00243ea845122e6159c007860f2039023e0078e05001202b43ea808f276a003c163871b0eea00d4004800f0242125434290690f521244546832b0c662e444c280c181a20d42056c009276a00ac0078121092a02b431680b3153e2f7c8868920815b023c00793370012023c0078121092a02b4049c62d0165023e00491730ace4ed43ea802b001e048424a8007011e02cc0738921122204fc0fa91cc811f00249da802b001e1384702806d87a6003a024c0090242012427e8065817a3ee202cc29704310126004862d00121a148f68e9920820bf48e78348805706e4015403389be13440df40318c3e188419e402b8062023c07484630012023c17f868506a600ac0198dcf009a013c02380310556391c777834d051a051c02486d700b2390c7ca91290e5201b40018f9b0d5e0a140604049801200c4015808f009100ce00480310056023c0198049871614d402480f68067002417f868506a600c401582ab011e0d34146814702420164019810708410166004917300924ffa019c6d722521ca4001804b1c8600cc02783ad1dda3e2c7548f93086605f414284f107dd00ce6d28dcb1b16364430c803302fa3102015c00901ee0bfc342835302de0d3402c8259005605840b58117033243f41798e9880b30024047803101ee0bfc342835302de0d3408180e101e2038c077825b25ce057402c93af2161016600482ff0d0a0d4c07b825b01ba023c018805908c605bc1a6828d02420124049863d00ca180c0f340ef8012023c01880f700b2118c1ed82ff0d0a0d4c1a68303001e09dc077931b0716048c0cb913f0a9e110421e83731c864ee456a40e380120bfc342834d01ee040c078808f02de038c13b80ef263604dc173804900ca162a071c00901ee048417f8685069a040c07880e3011e05bc14882e5047236ac31e8368820705dc0b68117064a10da07bc0090c5a019c00482ff0d0a0812049d0370125038e00480150d0a0bfc1a680f326ca045a018c0090d0a0bfc018835318aa18b41aa8e9881bb00243428378801f002411e800901ba038c00789fb065627b206ec00905a203749da862d001e118c14a93c301db40ec7c640dd801218b414a82d1001e0e2c06e93c308c63e3206ec00f019b0c8c6fc408f847a0022018c0090d0a05bc189400f801208f400480dd001e0334018859f256205244ee4031a4f628345008371011e00c480e40cd81ba003c0668a0d09d203a63168008819b033400440dd8012037407189fa81bb002406e80e38c5a13a206ec60d28020cf2007c009047a00243168295001e13844fd40bfa44e07fc65281d9230a45ba05dc0bb017e032c1d981511b35032e7d684bd1da102fe1dc83ab04fd02ee2ab8ed3075a05ea05bc13722d902b64a2852a8157188c157830b0322087c19740a5801218a42c08a6127064a2a04fc219042e027c119409b801240f410983191141023675784931f39022e95783c080ff138419e4075867a13845504065801218a4128848306e9018e8f692a91f91016e3078451203901565538a2703ee2cf2029c0e9153d00f614a8e05124100de004864b0c5209a200cc49d13cd005e8d380748013005c00c8009013500c600381868013005c23b8517006e1314004806305c608b41958ff70f75002600b8477006e131400c851708e210145a4800901561a649aa8031280207ac2b087710f76001c046848f045a0dbc23e4037802e145c23b80090062001c9c9808e8063005c2da401984ba005e018805300b6005c0928036802f016c018860f0cb21c7400b80b30936454421f401780aa183c32c871d0eae)) (q (ReplayFast.packedGroup 6 0x1ac0a3814b1d864b2c26140ed9e82180c1238f25251a073c97b87cb1d8616ec2e08fc081d300242c28587008e48ac987855313ee08647838ea5263a3dec13d802d1de20144352843506f9038e77e922b1e0d031e0638009043a16142c3856701c617443dd879b1c4e1282071d3e11365033e00382a303fe3c1a063c21d01531a342b385d080f708541d240158012076498790b70b4214bc913862907fe0b7c18081a32309002e73d8d8f019e031c132800b00f64f040548051000e002403d80150b0e033c2bd858525323a4c89a8e75018e095473b81d104ca002c63982470d4a1a9c381909b067e1ec49428e8c819f39bc73d8009000e01ec00a85850b0e004c94c81f3034e3a4a063c007054639ea00ac00900f600542578bf71cf6001c03d8c730fad00560158013018e3a442708e7b002a15dc0038b3706662a7a063c0091d2201ec73d8015018e033c73684ef096a3a3a067c0071cf643ac1458d8f044239d2063c57717be15c41c4800880f7031c004807b1d220a1c74583b11b1d01ee03d80c79cf6001c63990e680f73a2c1d98d8e802b001c00480150a3218a474882a318e64ccc0028d8f044240f473a40158012001c00a800f18e61f5c3208647115100560038e911b1e0ecc7458c731fd9004e0038013002a13840c640158026005418584e1135900d600384b906164a544e940158012004c00a801b1d1200d44cb807b0b0e161406084e1090e283476d833c80f7038c7d340358012003c7d28649096a0dc47d340158036004c01a80c709c2420c0038579064239c40cc90a9001e04240cc810111aa43f400a8e2105e601ea063c007006a15e4738819921520c8400982fb01d6405c3018032806b004c0638035000e03ac19040358036004c27080cf000e23540c6803523de479a067c00709d615e490b84950231031e00980cf09c2001c2758579242e0c8416a806911aa068475d8e9b09be031a067c01b0026137c003832105f6134496081428037001c07680cf01d2006c007832105aa043c0898105002613842778e9d1d76031e0c180c681db137c00940cf800e006c190801301d60024003801b001e033c19082e701d239c485a8113002600ac64e84a3079e18fc2c282b481d3001c00d800f06420b540878113020a004c27084df1d623bdc0be80c71dae065c23c8f76818f28a40638ce28183001c8a580c480d3001c0c6401b800e004c0078113020a043c36880e900d2006c75884df018226941648f4705223d6407680ef05ea4a3406787eb12623f9c78d82491cad03be30185f703ca3dda076c2fb026e0bc2060c0071dee13ac18581a11eee234417d813709a20bc40b9921b04b2445200dc009001e01a40368013094603a408781050226006c2c2858701823a6c0768ee324563b9a076c0070592104412989b28037001c27583cf00820d7400d8bbf0495006e1e7835d008203d4930801b275a3ca4148815f116d0306277801280d303a4007811300263e940718fa700d2128c0154069801203042c3803f03fe15ec101915300d103ae26f813681d3003c0878013022601bc9d28fa481c737641dd822101823dac5728f40818303046ec40dd81aa47047a440d5843e46ea060c0091e2a08741118f6b1e823e9c2c2922a8027004c14a40ad8012003c6f686491bd5004e00480130c52325c2b3802b0c1a4072009c0070056004c30680ad1fd2274a056c013035601fa055c4d70a0101fe00389a50fee26d2009c009005618342598683002601fc20d9401136901fe004860d09661a0c250807f136a18a40ee8c971366159c049c13f200d01fe0e1940480270024003802b09661a0c185807f002618a40ee8c9713a2159c09f820080270024003807f005612cc0c682e3002501fe00484b30d06106c015860d000e50044e9406f800e451427c406d800e031418589aa809b0d642804013800e442c1d18fc51ce24afa007c009000e004c0268585001e01bc7cd400f801e3c3c0368009002601342c3858500fe069c7cd407f8012001c009804d0b0a01be94c8f60809b3e640078f0f0446373a007c0090026003c2c28f991b9e08847b08ae50005003e00790830012004c91384b51f2e000c75584930b720cf47cd820d1951003e7b08009000e004c5ae84b5009a003c91380030ca217dc7cc82a3253209548818f9b05e6441c2a1893d1f05003e0048013009a3e645ae8f0f043e003c7b0404d8012013478780130b0e2d742dc8f9b034e01b60f993ea809b0024009858722a615ec91481ff009a165401381cb03b63d44003824700263b346e78f61220609948838e471f0602a401487cb0e0e0142026c009002612d47cb8ecd008600ec01f8dcf1f1a391c0a68e8301521b12009c0070126000c025807f0026028c04b8dcf0dae11047ca8f9b050a39c47c1806d009e01341108f6119de3e6487282a10d5e30647238e4300dd004e0498013014a0e8a009c01300fd01b6036818902fe3aac0858eee812701fc0ec821320fe0a644f0407f88ca000c004807f063248ac7b0407f9e1e373c11184651f32000c2ac858a80db002403687051f2e373c2ac800307623e3460c846480db3e5c6e783b101d901a69d18239251901661b886c28093030c4fa4035800e06349b589ac805700ac256803513560124003860b26ce0312024c009000e031418580351402) (ReplayFast.packedGroup 6 0x552046c09100c7018c01c83b71b95018e7c783ad1ba1016602c8dd1075a3fb47c7405980720edc7f68dca80833e2404681d8806f04cc0cf81df232631940f693ef046500a600783b71b790056171849d01650036306802a8017139426f8069171e030c02c400982d2327c2804001801e002c08781130a06002c0078113001a005401b80290002002429880410b460e2a020c937019d0026007800b02260022000c00f0016044c004800b001e044c0068015006e00042ac8063008208147b84063805202cc006800f0016044c00a80370002040c14a813f00a500a6015800d001e002c0898015006e159c2518deb00523ecc00480010ab23ddc10280628053230478d821d1eee3d1c862922b02062282000c00f001a1b443398665006e0594000849f0ace032c0148063052a37ac6da84a3140608344d540cb8cca00dc24f8e09008100a6006800f0cca00dc054849f02ca159c33986d1000200a401540a98b3e162a000c21b043227dc92282ed01460002014c32b027e018c6f58db51b5a128c0f781530b4225ca004c00d001e002c01480150012077401b81650da20414087807b01e203cc0548b6d000214f410081eb1eee3b9c27791e9052902a60a390370da20b5417d81d702ba02a406580d521223b5c1d88d9a81ab36541d88eb081970e8c1008f770762124c6ca40a985f6075c268815d019501ee3ed83a0801300a40068009026601ec7d98fa10322128c0ed407b826601ec7d283b11bb101ee0c8813f0379018e1d893cb02550026005800f001a1b4400a803702ca00a42c5854d05be156400487db1fce4874020841f003600ac09f832b173a29cc4f9929b1211006e00d80c4808337742c18f42803704fc195813a8013002c36882df002a03cc17d81a103ae0574004859504a20ab4818801a8053003c006800b002a00dc0b286d10052383c1c588a107220cec15e829f0fb500a600a81dd001a40ea00ac00d0016003c014816b06e237b47e183b11f6a0d74707804104d2081c95c400d801a370c031800b001a01ec006820101ee17046f7800b002a069c00d81f3015101ee6da801501aa36b4914807b243904ae0078f1d01ba3c6a031c00b001a00546e1922b01ee0584145930f05220664332866901d204ac13b4007800e018a02ac00700a908e6003846a846b001c120405d800e01720f8c0070489056e003815a801307c40044233800e1122116c0070ab508ae18c8008844f001c8aa41dd83ba0022112c41b0011087e0038234842b001c9544211992e0022105c007068d08261ef800883f307e4004420793ba0022095c0070255081600394128403001c63941f5800e440a0f6c00706ed079e5b4800883cb298400441e3800e44ca0f0c00722ad077e0038e7083b7001c45741d9800e26020e9c007146d073e00393688397001c72241c9800e424a0e3c67b001107169918008838707b400441c1800e082204cc007013106fe3be8008837b001c4a841b9800e24f20dac007127506be00389608347001c94c41a1800e2efa0cfc0070af1066645480088323001c4bb418d991200220c5d0cd0011062600392aa830f001c87541839d2a00220c0c007193105fe329800882fb1c14004417b800e1eda0bbc4b5001105ce259800882df192c004416b8c8a00220b4c6830011059631f800882c318a4004415f800e23ea0aac007167105460038b3e829f001c47f414d800e2d0a0a5c00714b10516003886c818b001c0624143800e2c320a0c007138d04f60038b108277001c5874139800e23f209ac007119104ce00383208263001c0e4412f800e2cda096c0070551049600389d28243001c4e8411b800e2cea088c0071679040e2c0800881ef161400440f5800e295a077c007134903b60038a5481d3001c15140e38b0e002206ec649001103263268008818f193c00440af800e258a03ec00712bd01ae0038a52805b190c00440298c8e0022010c007146500560048587004200a40ec90b70b421b446f683e115ca0052014c0070012370c14582a3025641741ef915e804300242c3802101ba36b2010c0090042161c03d8dc28043002400785870fb6487436884b5079e370c297806b0c760b7a006c0070012002c0068029004200b403e807b25e231cc90e84b5079e1f5c2978227019101ee007811300f501f606e8efd04423c7203dc00f0012001c63987d7079e0d74035863b00824554078851f271a00142df406b8012001c63987c480a3001c62c402d804200a47bc82211e590086014800b005a0024003800d24564314314802103c622a425a86650cd20a8c03e83ce805b00347bc802d0012001c3148f79101234bc00788a90cca19a432383cf00820d742ae82df004e07640f1807d13063c1c4b09367125d00b610392270446038a00ac01522de01ea014c00b018e002400385850b0e003c322863f001a041408780e91e5a3a847718c73054602bc0be802903be038c01680510d4e426c03580d380460e92035c009015e003c322800d00d63f9c0b4816b04d6075a035c009048e161471a806b028e1f6c1d24029800e3cb41518247015e034c07682651c6a00a490e8051028e4302076c0071e5a0a8c12380af18e6440c006804701c600b402886a50d4e1aa4381909b01de3c9407681cf21de0b5488085c105023d2a077c24704b2096c12b8e3503ae))) (q (q (ReplayFast.packedGroup 6 0x7ac33392f9099605a401781b3052900be6df802d89ba0762005c16102de19a4011866504ea0a440ea8519000605840b786690cca008c13c85b30406010c0b482750522199c087822903d605d467e800b079e0e6c9d9805f02b600b401781911b7d00be24b8192805b07646df400b800605840b786690cca008c13c85b30406010c13a82910cce0424087939f03aa17fc0b4819d0b6e4be400583c0804705840b78169033a008c05982950c1a48dc014c06b0c6601f2011c00302c205bc0878041004600a4332802f005901060b486690cce4e8404c402f805e003427081ad00d100be00180230736043c084802f04f606dc270806911c216c45cc402f81d2138421684ed1b8a3a9c73e80b1005d00b60748f791b8608841118f2d017e3c1a014c02302c205bc0b4819d0052072c9be8c0324f6019c0164029804605840b781690cd2199c332819d07364b249d990f522de115493d802905224bd4016c1f109c248dc034402982c205bc33292c922de07fc0748858804705840b7816900ca03a401180291ef20eec6e14029876e0ed46e340239b8a3ddc1dc8f7c801f11340a0400782e60f32001c003005205dc01680030052041c0b0800f0192199c841810b0cd205c432d800702ee02940b9802300820174080400f8052000c0b981772106011408080a123da003c02686d7073a0d9c04284ce809b00a40bb8003008a04040fa8007118225f2022c38f0006035c06c8374800f01142ac804502c200a4001810b020e05cc0bb90830192199c3348171009a0404003805d81421b5c66b80bb09950136001804502c2032432d80d701b20ce2022c09f0005010636b80d701b20e4426783750175008e0018029020e30940118006805b0e841d1802301420402012c0e70055000e0148177000500663348665052201dc1458ae50469000e012800300320104014802d03ca1464081804d0cca14dc0518cd6805b00a40598295092a00b40228463001e030c5c78a7100ba2e72022c4db0b4601e4212402d81d207fc04640258082011400c8003005a044c27b8213004a3092016c0a5005a044a02ec13f0eb64e62016c02908c64f1c1c7897d03fe48e40168312809b08ac81e80a4800700a40bb8002803b11344d440038032010402e8463001e007400189f724560f74026405d8032017410c8217014600941cf405d89b60e3c014805d062601e406d85a3005a36ac2bd918a80bb03a491c897d0b1602a481c853521b90136007845103b63d6a00ec0c308a2116c5cf4019803201141b8801d009a01ec00c8041008a0dc400e804d022e073c1d1404d82c2079428c81030cca196c1ff8e84803b010400c804501c200740f2851902060294332853700ba026a00ec0e1008201140448003003a003c22882950166039c95e401d8082011402640198082011400c802b005212542138029092a018c14a4019808a006402080e10112000c2c5808f00560074200813f1f22309c6d54097936a039c474408f841a0cf4270822e8113010410c805d8396045a022c17700510066014817700520104022802d01120a540158019027e15d47c88391193a01747b24089808202242ba808e811300a424a802b084e03441e9404582c2010401484950192011404484270055023e04780b308a207a2047c1f3027e4022044c0f70052125414a802b00c7006409f84910ee24f9202cc13f08f501160208161019203dc02282950056006409f8567005212549f8401991ae048400c8a0c808b01040228059001e1144047405980820384026404581c201040f98045001e013610a8116808b00a424a845102f202ca020c173005301142b380410052110c68f901c808b010403184fb2471010602080e880530104022816102fa03dc06380e900510116007804500b205fc071804d008207fc07480891e0101360b484e500990166007804101d213ec02c83a5207225f202cc44103be13ec02080e900b2038c91c405980b201040ff830509da24da046c9371e0101060a3808d0082025c0508201020225f491c80e32451025e0208063012e07d40698100812f02340a38063012d01060468063028e01040ef8051012f02741d2404182a602340318097074a01040bf83c7023a071c3ed404180c6025c51e92af011a029c0fa9223023a07240bd83010f42055c89382f10fae010407180f38b5604aa053c063012e0e940468147013b48e44be80e30af5025e046809d012e02841008439072e05740989223023a055c07880f3004e16541af81f901e60234053808d00c64abc1e191d918ba04120aec439040205a40bf818b22ee140c28080e30ce2136408e8c5d05c104c6098922282a7018c2dc41059c8604cc0e98f5a811b018c046404588860112031c16102fa03dc063816900c604120a3c1470522054c27d816103ce031c2a5939682a707d41008d16828f0a441f9816103ce031c332866905b201da095c4a11c0a069a089c451001d04160b0817d01ee031c014c1690052023697d800f008b0234134402982c2031c333866500b2011401440599ec601640be80f700c708049e3800f21ce018a02cc1050b723d8c10080590256003c089818082570cf4221812b01c61f5a095c4e1052a0554600810d13fa3072089c28d15b1016610093c700b2003a082c5b91c49033e0b48ac881971144105409188a2) (ReplayFast.packedGroup 6 0x342d0818d03c20d740148016804f1fdc0d580ee8007407c013803f0076010c0b6800100060f32013c1a1004e400c07886d3034a067c0ef9192806308442f881c4802f07ec2d0818d06ba0e34a158177002d00a66018206802305cc067400d801a15dc008800d005201042b8832d0e7200c47e8932520c64fac0fb8aac808300a4008804100b749ec7f4404182c200348ef866503320dc2014c00d00820194014805a80cb01040b0821100f10106008800d00b615c403b80f480230034008804100ca01ec03e80c5060620241b8857102ee070c1c3837f01ea06e4034836f274611c428a84e5016e053a03ec571022101ee006804100ca00440b08211005201e6039812e80530584108820900e600a2032c57700190106006857706160034008860f06e215c40bb8041033208942fb85f3097206e49998539129a19cc0f7861c808300342b8830b0022183c3328669008212e40dc8a830a722ab419e850d05ad01060b4866523be2a7c27080408023016c18583710aee15c40bb89b3002226d202dc3710aee15c40bb8121024a00468ef866504490036008800d00da183402f4047936a0c2c092400d80220034019c21102c201fc0d58047024900460198011001a08440b0805b037a06e4086850f250d016e0198303001a08442fb816102e6016c94684e3046e216490c812c80b70034074821102c213ec42c403380220034108816100663c5c0f98f6f0346069c7d540338422058402880328023003410885f302c24ccc074801100674ec478140118c1e1d5c350867f0b91003602d8065001a183c157803304124ccc03b830b018a14343e6801100d101de3078623035607dc193814c8067016c00681f70fa238140a8400d801a00cc93d805b0c4601869f587de801b00cc93d805b001a01bc1858121094216ac0308081028100ce14a806500b6188c0068209266616e49f585ff1b021f7c019806e80cb016c311800d00ca019c250813300de16ac6af87de80cb03a402d800d00ce04cc31981b51edd016e02d803d01f6456200ec01d0529016e07d800d00b6036c03b87570d4220fc8da8a7680b703ec033805b107e052a02dc13301d203ec41f8a451edd003602d8295001a01dc03281f702bd01de41f8aa280cb02cc92a829480b7016c01540639c0a03b202dc063001a019403981f700b501ce270806880cb039c0328069092e109a032c0e709c24a6c41f8a9080c7003402fc83f094101762bd85a320ea01e45378ccd049601442d940178a32077432d816105be000408c80ff002d01662bb812080a700040ce927b024a03944e0404f97460cf2026ca270fee0482025c5711a6e5002023c30b1c0e0cb41658a02808b137c05c40419c0a2a3201ec5ab088e2aa201cc169023d00b624b8a808047010c92d4003822a000a005c16b0005001606e80028003000c011800b000a03dc0818541071615442ac8001007200f402080e91fe6089c10091170512091c13d92f9005a375c6dc8de304620b240848d92805b012c1db8fb71f423d547d681d10b2610cc118804f005901066e083b71ee100f67a183b71b6500e60018001000a037407b810300460e2c7b98003000a03dc01181030716154400080dd1f76002c2ac8f45050a3ecc6ef80b1008e10bc2a080e91fe6089c10091171eae091c7d181d125f23ebc2c98231005b0c5c70840018006001406e80f7004615642a8802d00020eb46e28db71be603a47f98289048e36ec97c81d11bce49bc8fa833e8003000c016800501ee008c06e800b0ab215442b380011eee02b47a38fc51fe6089c1009117009e43dc7d292f902123ef41ca80d4805b001407b800b00720004243802a8047001407b80230bf617f41c184fe8047008c00280f70206067493d802d005600f4020829501ce0164029403d807a010622884a3217900b60018005001605ac06e80aa8047000c005800502d6008c0e383548047000c011800502d60c4c00581c701ee040c22881f08047000c002816b0626000c005800501ee040c0b5819d038e49ec1aa802b0ea207c425187928017001405e8129000602f400280f702d6058421c818500160d4409984a706f5002e0018005222203dc221810301ba159c0ce802303fe002c78483b11b51008e0018005020607fc07b91110872110c2b3819d0016439c782400b8d8606ba002c003022a05840b78169004600140e781cb0b7e002c0b0816f02d2008c00c802d000a072c0e7817b0cd219940f0865b0b7e0d942b282330a4202d405e827924520cdc1e78344805f0a548f8803c805b05840b78169000a072c0e780230b7e00b4005c161001500b60168005026605840b7816902f6008c00c8dbe805b05840b78169000a072c0e7802302c216fc020800ba0ba146472e40058006008c0b0816f0cd219940f0810f0212199c005820100a2061c1448005051e180428c928d005a048c0ac821f03d600bc020c1bd1c0a01ba017d28d24f600bc2508fe928520482017c16102de05a401790b309c23814570402f852a076c8598086805b05d403980de801705840b786670cd2008c33281e102d2002c0ac8079005e006414881a9012a0bc497c802d03b61662016c02d0b3100be001810f004605840b786690cca0784084800b02b201cc06f8079273e1594220832902c205bc334866503c2037c0ea82f1272e)) (q (ReplayFast.packedGroup 6 0x18cc0ca80af038a053a002c00503ee001a002c005000e004400181030c1e00640418a74800b004400a80030206001426b801b0292002200fc23f0055006e00a80070022000c0818019007206e456040158022000c08180190036005419e401b8022000c0818005003e006c27b93c70472330c7b6867f1efd007e008800302060064003809101962b0200dc003020600147bb81a300a24afc7e240118002001c30781f70006159c01e91588017002c1124001802600640888001000e006c001856701ee0044307812f08a2268c0a8401b818a04ec07682af000603dc442801b0716030c09c8183025e118c25181be803b176c1df401982c6001a005c00b0005004e702800780320074003800f002e289a003c01d000e000c002800b0046040c00f80210026012436a919b1fad0086010801f803a000c01181030886159c4da8047003d008e00c801d144e0004500800300160014003803b0046142c5b18359019a4d32011c03b00430a542288012803f16f4250401da68e15c433c802a800f000c00e801913660a9c003401d8ace007407d805e803b040c07180070616030417180070616040c013833c8033000c2b3860b00bd005e07b8002801f038c00e4007800e00742b38103024a16bc25085130b921ef43cb8544800f048406284a1000e15d404940078942048407780030ace03dc2d58125000e1722006c0050005001e3a385468007001c001801d001e1bf47028054800f000c00e80f28007001c007800d03d600649af80c50002005c00e81ff05f215ec8a9801f025e00bc001805d026e048c0a1846d0235007e007800d03d600649af80728033005c006801d03fe003c0f5801900a2049c94682ad22e9006600e800f003e381401e8019177a4c9200fc01d00c6003a00cc303003a00f40b0800d03fe005c003800f003e05dc0cc8665003200840128023063e4a32012cf751e5608846e04021800215046d08193004215dc54f802d1519008679882831efa0dbc1e78dc70886097c2e786a50f761bc438a81cd041d007e2bd837124e63e0200ec0170cae001c007800d003e008481c8025003a0c0c01a8177040d007674b9039194a14640b081eb003a01c40c6818f01f24e342d38029065a4c948eb873a805301cc0354025803e0084007800d03d618cc9af80c5002e001c007800d03d6019c8f881348043005c17c8028803f005c003800f001a07ac00f80210c664d7c0d580c5015e05140aa91f1029e03ac06d84df09a20252010c01f001e183c0108fe901e9008600f800f0c1e1a8c93b401f803e16bc2b8917d001d007e00f8303002e003c307800d03d62a0c010894d075e3f6c8ba80970452015a010c00f002e183c00681eb05f22ab43a883cb22ea1fc43d281b0803f0c0c00b8007001e00340f5830b0c66031400f820b015e05142d081fb23e2053c125836d0089007e00692270ae216bc1a04017801e183c00681eb002e196472d87430e3a4c641968020803b183c0f586650ea21fc400e820702ee077200bc007001e076c00b81b50c66507c2708a3a802f001c0078e05037a076c00f860f001a036c18085a103a607842268017037215c4476401f801e183c00681eb200a066a00ed277067a138403a935f02a9001e003835909b2003c00681eb003e0074015401f801e183c423800c803b13942a44007803a08442fb85f10bea05a4007800d03d6001c01282f9023e09f47ec8261245215ec01982f31b46077c965801e804b08440b085f5004a00da003c2110be205a40b08031062615ec86f8006806f066c3898fd124ee0cf4272808a804b064401291f1038100961088161037216bc0c885f102d200c40e38313037a110c4c481d2803b00340f5801d001e060c0cd871d246100760b98169003a009426c81bb0a090096006821102c20c0c00781eb0056009498c82c7045a1fdc04b40258c2a058438987151fa21cec3409063065a062200ec00d0422058481c8041223e07f4989802b001a1fac074821102c2489c00781eb1b1a009400e86330096025a00ec13526be231a007c00d001e0a540b9801d060601b4037860d006600fc01b40418086001a01fc00d001e0a5400e830300de00cc1088161008e16bc2fb85f102d2168494682f903ae16e4093835909ca013a019c2110bee05840ff857b251a008c003401d801e00cc14a400f801e078c15380fa801f2ea4030800f001a01b4037860d003a01040bb803e80830034007806f003a01b4306803705f200a425085b927d6268c2768fc6806f0c0c01a9401008d00d628c81dd0cca19a4038818f223e0bb200ec30310120dc42b8817707c2011c0ee851918061994334818f002e447c254400f801e0164020830b0aee26ca007c03724f613ac01a87510e76003c207801c806b00340f58035026601bc020805b08a205dc7d484f31de600040298d090099016e01a806f008200de93d80368083016c02c4035a4f600d41b8803f88a200de4d184a0806b00340ff82f90b4615ec914915309d605dc01a8023008612a410185952746067c02881df032e43cc01b85b30536104c732927509e6004a01ac00d03fe00d48ec803b888600fa01ac177007600d422183ce806b49ec9f5875122ba1fc425c8035252500fe93d93eb1d7100ee0069229243a05dc0ff8001044a006408c908326ca04048e491b88053) (q (ReplayFast.packedGroup 2 0x400c80130222001c553935f055e188c185832d043a1c7a000c00d000a000400f8007003203f4001800500160c2c5534005801e000e00880030206001c00c8005018a03d41578009002a22140a74015802a00442cf80030206036c0b381c68013004400181030032005400280f5018a001c00e813d0656) (ReplayFast.packedGroup 0 0x18017000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31809 : (runProg 6 (evenMask 217) (s31809,get4 s31809 0) p31809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h47 h54 h56 h63 h64 h68 h76 h84 h90 h91 h99 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31809 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4087 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z5376 u90 90) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5838,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6890 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,Z4545,Z297,Z297⟩,⟨(R u7 Z1145 7),(R (R Z5467 u91 91) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z6128 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7128 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4989,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u126 Z1546 126),Z5593,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2501 u111 111),(R Z6410 u28 28),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3515,(R (R Z7512 u24 24) u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5277 u107 107),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1744,Z5700,Z1744,Z1744⟩,⟨Z2694,Z6709,Z2694,Z2694⟩,⟨Z3737,(R Z7732 u24 24),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),(R Z5398 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1973,(R Z5972 u68 68),Z1973,Z1973⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6927,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4616 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z5489 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,Z6212,Z2250,Z2250⟩,⟨Z3335,Z7222,Z3335,Z3335⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5036,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5617 u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2548 121),(R (R Z6494 u24 24) u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z7568 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z774,(R Z5308 u117 117),Z774,Z774⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z5734 u117 117),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u126 Z2816 126),(R Z6780 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3782,Z7771,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4327 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R Z5425 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6028 u68 68),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3107,(R Z6990 u24 24),Z3107,Z3107⟩⟩,⟨⟨Z387,Z4704,Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),Z5516,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6294,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z649,(R Z5211 u91 91),Z649,Z649⟩,⟨Z1646,Z5641,Z1646,Z1646⟩,⟨Z2613,(R Z6532 u24 24),Z2613,Z2613⟩,⟨Z3618,Z7600,Z3618,Z3618⟩⟩,⟨⟨Z800,(R Z5335 u90 90),Z800,Z800⟩,⟨(R u99 Z1846 99),(R Z5766 u106 106),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6831 u24 24) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3830,Z7836,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4416,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R (R Z5445 u91 91) u107 107),Z1109,Z1109⟩,⟨Z2074,(R Z6064 u28 28),Z2074,Z2074⟩,⟨(R u126 Z3199 126),Z7056,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z440,(R (R Z4957 u91 91) u107 107),Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5553 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z6358 u24 24),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3455,(R Z7413 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z687,Z5241,Z687,Z687⟩,⟨(R u65 Z1694 65),(R Z5672 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2658 99),Z6594,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3677,(R (R Z7692 u24 24) u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R Z5356 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5797 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z6861 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4100,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z919 20),(R (R Z5382 u90 90) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1954,Z5845,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6895,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4559 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R Z5473 u91 91) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),Z6148,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7140,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z578 76),Z5006,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1558,(R Z5599 u107 107),Z1558,Z1558⟩,⟨(R Z2505 u111 111),Z6434,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3524,(R Z7518 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5281 u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R (R Z5713 u106 106) u117 117),Z1757,Z1757⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6720 u24 24) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3750,(R Z7740 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4263 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5404 u90 90) u117 117),Z1023,Z1023⟩,⟨Z1977,(R (R Z5986 u24 24) u68 68),Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z6937,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4636 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5495 u91 91) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2259,Z6236,Z2259,Z2259⟩,⟨Z3353,(R Z7249 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z621,Z5045,Z621,Z621⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5621 u107 107) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2582 u54 54),(R Z6502 u24 24),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3593,(R Z7579 u24 24),Z3593,Z3593⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5316 u90 90) u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1829,(R Z5743 u117 117),Z1829,Z1829⟩,⟨(R u56 Z2826 56),(R (R Z6795 u24 24) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3787,Z7792,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4363 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5431 u91 91),Z1082,Z1082⟩,⟨Z2041,Z6040,Z2041,Z2041⟩,⟨Z3117,Z7003,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z404 1),Z4924,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,(R Z5523 u107 107),Z1358,Z1358⟩,⟨(R Z2344 u111 111),(R Z6306 u24 24),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3420,(R Z7348 u24 24),Z3420,Z3420⟩⟩,⟨⟨Z653,(R Z5215 u91 91),Z653,Z653⟩,⟨Z1653,Z5655,Z1653,Z1653⟩,⟨(R Z2638 u35 35),(R Z6548 u28 28),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3633,Z7625,Z3633,Z3633⟩⟩,⟨⟨Z808,(R (R Z5342 u90 90) u106 106),Z808,Z808⟩,⟨(R u99 Z1852 99),(R Z5772 u106 106),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R Z6839 u28 28) u68 68),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,Z3837⟩⟩,⟨⟨⟨Z267,Z4439,Z267,Z267⟩,⟨Z1116,(R Z5449 u91 91),Z1116,Z1116⟩,⟨(R Z2080 u120 120),Z6084,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),Z7070,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z460,(R Z4961 u91 91),Z460,Z460⟩,⟨Z1487,Z5559,Z1487,Z1487⟩,⟨(R u47 Z2423 47),Z6368,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3470,(R Z7442 u24 24),Z3470,Z3470⟩⟩,⟨⟨Z695,(R Z5249 u107 107),Z695,Z695⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5676 u107 107) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u56 Z2667 56),Z6622,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3692,(R Z7699 u24 24),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z856 65),(R Z5361 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R Z5805 u107 107),Z1919,Z1919⟩,⟨(R u121 Z2950 121),(R Z6872 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,(R (R (R Z5386 u90 90) u107 107) u117 117),Z956,Z956⟩,⟨Z1962,(R Z5858 u117 117),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6900,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4571 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u46 46),Z6172,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3320,Z7165,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z585 76),(R Z5022 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1564,Z5603,Z1564,Z1564⟩,⟨(R u57 Z2512 57),(R Z6456 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z7529 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),Z5290,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u106 106),(R Z5719 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2731,(R (R Z6754 u28 28) u68 68),Z2731,Z2731⟩,⟨Z3757,(R Z7746 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4291 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5413 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z5996 u68 68),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6960 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4659 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R (R Z5504 u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2286 76),Z6248,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3373,Z7283,Z3373,Z3373⟩⟩,⟨⟨Z629,(R Z5195 u90 90),Z629,Z629⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5627,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2598,(R Z6514 u24 24),Z2598,Z2598⟩,⟨Z3609,(R Z7586 u24 24),Z3609,Z3609⟩⟩,⟨⟨Z788,(R (R Z5320 u90 90) u91 91),Z788,Z788⟩,⟨Z1833,(R (R Z5754 u106 106) u107 107),Z1833,Z1833⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6808 u28 28) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3806,Z7806,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4383 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5435 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),Z6048,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3121,Z7023,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4937 u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),Z5530,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2377 126),Z6318,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7372,Z3427,Z3427⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5222,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1657,Z5661,Z1657,Z1657⟩,⟨(R u99 Z2645 99),(R Z6565 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3661,(R Z7647 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),(R Z5346 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5781 u106 106),Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R Z6844 u28 28) u68 68),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,Z3860⟩⟩,⟨⟨⟨Z288,(R Z4475 u106 106),Z288,Z288⟩,⟨Z1124,(R Z5457 u91 91),Z1124,Z1124⟩,⟨(R u57 Z2086 57),Z6100,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R Z7096 u24 24),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4975 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1497,Z5567,Z1497,Z1497⟩,⟨(R u47 Z2463 47),Z6382,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3498,Z7456,Z3498,Z3498⟩⟩,⟨⟨Z701,Z5256,Z701,Z701⟩,⟨Z1723,Z5685,Z1723,Z1723⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6666,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3710,(R Z7707 u24 24),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z877 20),(R Z5366 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,Z5818,Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z6879 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4219 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5392 u90 90),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1968,Z5918,Z1968,Z1968⟩,⟨(R u57 Z3020 57),Z6919,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4591 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5483 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z6188,Z2244,Z2244⟩,⟨Z3325,(R Z7178 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5027 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1574,(R Z5611 u106 106),Z1574,Z1574⟩,⟨(R u121 Z2535 121),Z6486,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7541,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),Z5296,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1794 99),(R Z5728 u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6771 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3775,(R Z7761 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4315 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R (R Z5421 u91 91) u106 106),Z1054,Z1054⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6014 u68 68),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3103,Z6976,Z3103,Z3103⟩⟩,⟨⟨(R u71 Z364 71),(R Z4679 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5512 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩,⟨⟨Z641,(R Z5206 u90 90),Z641,Z641⟩,⟨Z1639,Z5633,Z1639,Z1639⟩,⟨Z2608,(R Z6526 u24 24),Z2608,Z2608⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5325 u90 90) u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1837,(R (R Z5759 u106 106) u107 107),Z1837,Z1837⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6821 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3826,Z7813,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4400,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5439 u91 91) u117 117),Z1105,Z1105⟩,⟨Z2061,Z6056,Z2061,Z2061⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7032,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4950 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5547 u106 106) u117 117),Z1464,Z1464⟩,⟨(R u126 Z2390 126),Z6334,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z7390,Z3445,Z3445⟩⟩,⟨⟨Z680,(R Z5237 u106 106),Z680,Z680⟩,⟨(R u1 Z1677 1),(R Z5666 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u99 Z2649 99),Z6584,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3668,Z7678,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z840 65),(R Z5352 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R Z5791 u107 107),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z6851 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3864⟩⟩,⟨⟨⟨Z293,(R Z4519 u107 107),Z293,Z293⟩,⟨Z1128,(R Z5462 u91 91),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u47 Z3228 47) 63),(R (R Z7118 u24 24) u28 28),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R Z514 u12 12),Z4983,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1535 126),(R Z5582 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2495,Z6404,Z2495,Z2495⟩,⟨Z3505,(R Z7490 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z5269 u106 106),Z705,Z705⟩,⟨Z1734,Z5691,Z1734,Z1734⟩,⟨(R u20 Z2681 20),Z6688,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3725,(R Z7725 u24 24),Z3725,Z3725⟩⟩,⟨⟨Z897,(R Z5371 u90 90),Z897,Z897⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨(R u121 Z2958 121),Z6886,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5377 u90 90) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,(R Z5839 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R Z6891 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,Z4547,Z298,Z298⟩,⟨(R u7 Z1146 7),(R (R Z5468 u91 91) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6130 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3302 126),(R Z7132 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4996,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1553,(R Z5594 u117 117),Z1553,Z1553⟩,⟨(R Z2502 u111 111),(R Z6412 u28 28),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3517,(R Z7513 u24 24),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R Z5278 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5703 u117 117),Z1750,Z1750⟩,⟨Z2695,Z6710,Z2695,Z2695⟩,⟨Z3738,(R Z7736 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z986 20),(R (R Z5399 u90 90) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1974,(R Z5974 u68 68),Z1974,Z1974⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6931,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4623,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5490 u91 91) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2253,Z6226,Z2253,Z2253⟩,⟨Z3341,Z7232,Z3341,Z3341⟩⟩,⟨⟨Z599,Z5037,Z599,Z599⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5618 u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2560,(R (R Z6496 u24 24) u28 28),Z2560,Z2560⟩,⟨Z3575,Z7572,Z3575,Z3575⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5313 u90 90) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z5736,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u126 Z2818 126),(R (R Z6782 u24 24) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3783,Z7772,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4339 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R Z5426 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨Z3114,(R Z6993 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z389 1),(R Z4715 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5519,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2328,Z6296,Z2328,Z2328⟩,⟨Z3390,Z7327,Z3390,Z3390⟩⟩,⟨⟨Z650,(R (R Z5212 u91 91) u106 106),Z650,Z650⟩,⟨Z1649,(R Z5643 u117 117),Z1649,Z1649⟩,⟨Z2620,(R Z6534 u28 28),Z2620,Z2620⟩,⟨Z3619,Z7607,Z3619,Z3619⟩⟩,⟨⟨(R u76 Z802 76),(R Z5338 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 Z1847 99),(R Z5768 u106 106),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6834 u24 24) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3831,Z7844,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4427,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R Z5446 u91 91),Z1113,Z1113⟩,⟨(R Z2077 u120 120),Z6068,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3200 126),Z7059,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z446,(R Z4958 u91 91),Z446,Z446⟩,⟨Z1475,(R Z5554 u107 107),Z1475,Z1475⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6360 u24 24),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3456,Z7418,Z3456,Z3456⟩⟩,⟨⟨Z689,Z5242,Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5673 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2659 99),Z6596,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3689,(R (R Z7693 u24 24) u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R Z5357 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R (R Z5798 u107 107) u117 117),Z1899,Z1899⟩,⟨(R u57 Z2947 57),(R Z6862 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4107 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z922 20),(R (R Z5383 u90 90) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1955,(R Z5848 u117 117),Z1955,Z1955⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6896,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4561 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z5474 u91 91) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),Z6162,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z579 76),Z5010,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u63 Z1560 63),Z5600,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2506,Z6448,Z2506,Z2506⟩,⟨Z3527,(R Z7520 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5283 u107 107),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R Z1759 u106 106),(R Z5715 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6721 u28 28) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3753,(R Z7742 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4279 u90 90) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R Z5406 u90 90),Z1027,Z1027⟩,⟨(R u7 Z1981 7),(R (R Z5988 u24 24) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6941,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4641,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5497 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2267 u12 12),Z6238,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3355,(R Z7252 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z623,Z5049,Z623,Z623⟩,⟨Z1606,(R Z5623 u107 107),Z1606,Z1606⟩,⟨(R Z2585 u54 54),(R Z6504 u24 24),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3594,(R Z7580 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5317 u90 90) u91 91) u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1830,Z5745,Z1830,Z1830⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6796 u28 28) u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3801,Z7796,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4364 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5432 u91 91),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u56 Z2042 56),Z6042,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3118,Z7010,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z405 1),Z4929,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),Z5524,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u111 111),(R Z6308 u24 24),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3422,(R Z7354 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z654,(R Z5216 u91 91),Z654,Z654⟩,⟨Z1654,Z5656,Z1654,Z1654⟩,⟨Z2640,(R Z6550 u28 28),Z2640,Z2640⟩,⟨Z3635,Z7626,Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R Z5343 u90 90) u107 107),Z811,Z811⟩,⟨Z1858,(R Z5774 u106 106),Z1858,Z1858⟩,⟨(R u56 (R (R Z2901 u24 24) u54 54) 56),(R (R Z6840 u28 28) u68 68),(R u56 (R (R Z2901 u24 24) u54 54) 56),(R u56 (R (R Z2901 u24 24) u54 54) 56)⟩,Z3854⟩⟩,⟨⟨⟨Z268,Z4443,Z268,Z268⟩,⟨Z1118,(R (R Z5450 u91 91) u117 117),Z1118,Z1118⟩,⟨(R Z2081 u120 120),Z6086,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3204 126),Z7073,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4964 u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1490,(R Z5562 u117 117),Z1490,Z1490⟩,⟨Z2454,Z6370,Z2454,Z2454⟩,⟨Z3471,(R Z7443 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z696,Z5251,Z696,Z696⟩,⟨(R u65 Z1703 65),(R Z5678 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2670 20),Z6624,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3696,(R Z7700 u24 24),Z3696,Z3696⟩⟩,⟨⟨Z864,(R (R Z5363 u90 90) u106 106),Z864,Z864⟩,⟨(R Z1920 u117 117),(R (R Z5807 u107 107) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6874 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4191 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5388 u90 90) u107 107),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1963,(R Z5864 u117 117),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6901,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4575 u106 106) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z5479 u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u47 Z2196 47),Z6176,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3321,Z7166,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z588 76),(R Z5023 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1565,(R (R Z5608 u106 106) u107 107),Z1565,Z1565⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z7530 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),Z5292,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1763 u106 106),(R Z5720 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2735,(R Z6756 u68 68),Z2735,Z2735⟩,⟨Z3759,(R Z7747 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4299 u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R Z5418 u91 91),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z6008 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6961 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4665,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),Z5509,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2287 76),(R Z6252 u24 24),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3375,Z7293,Z3375,Z3375⟩⟩,⟨⟨Z631,(R Z5196 u90 90),Z631,Z631⟩,⟨Z1634,(R Z5628 u117 117),Z1634,Z1634⟩,⟨Z2599,(R Z6516 u24 24),Z2599,Z2599⟩,⟨Z3610,(R Z7588 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5321 u90 90) u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1834,(R (R Z5755 u106 106) u107 107),Z1834,Z1834⟩,⟨(R u63 Z2836 63),(R Z6810 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3808,Z7808,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z194,(R Z4387 u107 107),Z194,Z194⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5436 u91 91),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨Z3123,Z7025,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z422 65),(R Z4940 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5535,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),Z6328,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7375,Z3428,Z3428⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5228,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1658,(R (R Z5663 u106 106) u107 107),Z1658,Z1658⟩,⟨Z2646,(R Z6568 u28 28),Z2646,Z2646⟩,⟨Z3663,Z7654,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R Z5347 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1874,(R (R Z5784 u106 106) u117 117),Z1874,Z1874⟩,⟨(R u57 Z2933 57),(R (R Z6846 u28 28) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3861⟩⟩,⟨⟨⟨Z290,Z4487,Z290,Z290⟩,⟨Z1125,(R Z5458 u91 91),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z6104,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z7097 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4977,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1498,Z5570,Z1498,Z1498⟩,⟨Z2472,Z6386,Z2472,Z2472⟩,⟨Z3500,Z7459,Z3500,Z3500⟩⟩,⟨⟨Z702,Z5261,Z702,Z702⟩,⟨Z1724,Z5687,Z1724,Z1724⟩,⟨(R u56 Z2677 56),Z6672,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3712,(R Z7708 u24 24),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z879 20),(R Z5367 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1925,(R Z5819 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z6880 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4227,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5393 u90 90) u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1969,Z5950,Z1969,Z1969⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4595 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5484 u91 91) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,(R Z6190 u24 24),Z2245,Z2245⟩,⟨Z3326,Z7197,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z595 76),Z5029,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1581,(R Z5612 u106 106),Z1581,Z1581⟩,⟨(R u121 Z2541 121),Z6488,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z7557,Z3569,Z3569⟩⟩,⟨⟨(R Z754 u111 111),Z5298,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u99 Z1797 99),Z5730,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6774 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3776,(R Z7762 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4319 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1060,(R (R Z5422 u91 91) u107 107),Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R Z6016 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3104,Z6981,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z368 71),Z4687,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),Z5513,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2306 47),Z6272,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3384,Z7302,Z3384,Z3384⟩⟩,⟨⟨Z644,(R Z5208 u91 91),Z644,Z644⟩,⟨Z1640,(R Z5634 u117 117),Z1640,Z1640⟩,⟨Z2610,(R Z6528 u24 24),Z2610,Z2610⟩,⟨Z3615,(R Z7593 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z797 76),(R Z5327 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1838,(R Z5761 u106 106),Z1838,Z1838⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6825 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3827,Z7814,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z5441 u91 91),Z1106,Z1106⟩,⟨Z2067,(R Z6058 u24 24),Z2067,Z2067⟩,⟨(R u126 Z3195 126),Z7037,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4952 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5549 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6342,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,Z7398,Z3446,Z3446⟩⟩,⟨⟨Z683,(R Z5238 u107 107),Z683,Z683⟩,⟨(R u1 Z1678 1),(R Z5667 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u99 Z2651 99),Z6586,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3670,(R (R Z7688 u24 24) u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5353 u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R (R Z5792 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z6857 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3866⟩⟩,⟨⟨⟨Z294,Z4523,Z294,Z294⟩,⟨Z1129,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6118,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 Z3229 63),(R Z7123 u24 24),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4984,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1536 126),(R Z5588 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2497,(R Z6406 u24 24),Z2497,Z2497⟩,⟨Z3509,(R Z7491 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z707 7),(R Z5270 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨(R u56 Z2683 56),Z6694,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3729,(R Z7726 u24 24),Z3729,Z3729⟩⟩,⟨⟨Z909,(R (R (R Z5373 u90 90) u106 106) u107 107),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5828 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6887,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4095,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1952,Z5841,Z1952,Z1952⟩,⟨(R u121 Z2964 121),Z6892,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4548,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R Z6132 u28 28),Z2145,Z2145⟩,⟨(R u126 Z3303 126),(R Z7135 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4997,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,Z5596,Z1554,Z1554⟩,⟨(R Z2503 u111 111),Z6416,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3519,(R Z7514 u24 24),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R Z5279 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R Z5710 u106 106),Z1751,Z1751⟩,⟨Z2700,Z6712,Z2700,Z2700⟩,⟨Z3739,(R Z7737 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4255 u90 90) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z5401 u90 90),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1975,(R Z5980 u68 68),Z1975,Z1975⟩,⟨(R u57 Z3033 57),Z6932,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4627,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5492 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2254,Z6228,Z2254,Z2254⟩,⟨Z3351,(R Z7243 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z609,(R Z5038 u117 117),Z609,Z609⟩,⟨(R Z1603 u127 127),(R Z5619 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2576,(R Z6498 u24 24),Z2576,Z2576⟩,⟨Z3589,Z7573,Z3589,Z3589⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5314 u90 90) u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z5738,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6783 u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3784,Z7787,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4343 u91 91),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1075 u117 117),(R (R Z5427 u91 91) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 Z2033 56),Z6032,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3115,(R Z6995 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),Z5521,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z6300,Z2339,Z2339⟩,⟨Z3413,Z7338,Z3413,Z3413⟩⟩,⟨⟨Z651,(R (R Z5213 u91 91) u107 107),Z651,Z651⟩,⟨Z1650,Z5645,Z1650,Z1650⟩,⟨(R Z2634 u35 35),(R Z6536 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3620,Z7608,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z803 76),(R Z5340 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u99 Z1849 99),(R Z5769 u106 106),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u56 Z2884 56),(R (R Z6835 u24 24) u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3832,Z7845,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z247,(R Z4433 u107 107),Z247,Z247⟩,⟨Z1114,(R Z5447 u91 91),Z1114,Z1114⟩,⟨Z2078,Z6080,Z2078,Z2078⟩,⟨(R u126 Z3201 126),Z7063,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z450,(R Z4959 u91 91),Z450,Z450⟩,⟨Z1484,(R (R Z5555 u107 107) u117 117),Z1484,Z1484⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z6362 u28 28),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3458,Z7421,Z3458,Z3458⟩⟩,⟨⟨Z692,Z5245,Z692,Z692⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5674 u107 107),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2661,Z6600,Z2661,Z2661⟩,⟨Z3690,(R (R Z7695 u24 24) u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),(R Z5358 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R Z5800 u107 107),Z1902,Z1902⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6869 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4113,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R (R Z5384 u90 90) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1957,(R Z5853 u117 117),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6897,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4563 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R Z5475 u91 91) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,Z6164,Z2160,Z2160⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5017 u106 106) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u63 Z1562 63),Z5601,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2507,(R Z6450 u24 24),Z2507,Z2507⟩,⟨Z3528,(R Z7522 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5285,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1760 u106 106),(R Z5717 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6737 u24 24) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3754,(R Z7743 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4283 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5408 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u47 (R u7 Z1986 7) 47),(R (R Z5990 u28 28) u68 68),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z3071,Z6942,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),Z4643,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5499 u91 91) u117 117),Z1235,Z1235⟩,⟨(R Z2268 u12 12),Z6240,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3359,(R Z7255 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z625,(R Z5052 u117 117),Z625,Z625⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5625,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u54 54),(R Z6512 u24 24),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3595,(R Z7583 u24 24),Z3595,Z3595⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1831,(R Z5748 u117 117),Z1831,Z1831⟩,⟨(R u56 Z2829 56),(R Z6801 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3803,Z7803,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4371,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5433 u91 91) u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2044 56),Z6044,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3119,Z7011,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z415 65),Z4932,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z5525,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2346,(R Z6312 u28 28),Z2346,Z2346⟩,⟨Z3424,(R Z7357 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z5217 u91 91),Z657,Z657⟩,⟨Z1655,Z5658,Z1655,Z1655⟩,⟨(R u99 Z2642 99),(R Z6554 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3641,Z7632,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R Z5344 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1861,(R Z5777 u106 106),Z1861,Z1861⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R Z6842 u28 28) u68 68),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z3858⟩⟩,⟨⟨⟨Z269,Z4452,Z269,Z269⟩,⟨Z1121,(R Z5452 u91 91),Z1121,Z1121⟩,⟨(R Z2082 u120 120),Z6093,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3205 126),Z7077,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4966,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1495,Z5564,Z1495,Z1495⟩,⟨(R u47 Z2459 47),Z6378,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3472,(R Z7445 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z699,Z5253,Z699,Z699⟩,⟨(R u65 Z1704 65),Z5680,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2671 56),Z6628,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3707,(R Z7701 u24 24),Z3707,Z3707⟩⟩,⟨⟨Z869,(R (R Z5364 u90 90) u107 107),Z869,Z869⟩,⟨(R Z1921 u117 117),(R (R Z5812 u107 107) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6876 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4195 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5390 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1965,Z5886,Z1965,Z1965⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4583 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5481 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨Z3322,Z7173,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z591 76),(R Z5024 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u63 Z1566 63),(R Z5609 u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2524 57),Z6472,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3564,Z7534,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),Z5293,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u106 106),(R Z5723 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2738,(R Z6759 u68 68),Z2738,Z2738⟩,⟨Z3762,(R Z7754 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4307 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z5419 u91 91),Z1049,Z1049⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6010 u68 68),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6966,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4667,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5510,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2288 76),(R Z6254 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩,⟨⟨Z632,(R (R Z5199 u90 90) u107 107),Z632,Z632⟩,⟨Z1637,Z5630,Z1637,Z1637⟩,⟨Z2602,(R Z6520 u24 24),Z2602,Z2602⟩,⟨Z3611,(R Z7589 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z794,(R (R Z5322 u90 90) u91 91),Z794,Z794⟩,⟨Z1835,(R (R Z5756 u106 106) u107 107),Z1835,Z1835⟩,⟨Z2837,(R Z6813 u68 68),Z2837,Z2837⟩,⟨Z3809,Z7810,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4391,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5437 u91 91),Z1103,Z1103⟩,⟨Z2057,Z6052,Z2057,Z2057⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7026,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4943 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5538 u117 117),Z1447,Z1447⟩,⟨(R u126 Z2384 126),Z6330,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,Z7383,Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5233,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,(R Z5664 u106 106),Z1659,Z1659⟩,⟨(R u99 Z2647 99),Z6572,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3665,Z7662,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5348 u90 90) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1877,(R Z5789 u107 107),Z1877,Z1877⟩,⟨(R u57 Z2935 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3862⟩⟩,⟨⟨⟨Z291,Z4491,Z291,Z291⟩,⟨Z1126,(R Z5459 u91 91),Z1126,Z1126⟩,⟨(R u57 Z2091 57),Z6108,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),Z7102,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4979,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1499,Z5575,Z1499,Z1499⟩,⟨(R (R Z2480 u46 46) u64 64),Z6394,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3501,Z7466,Z3501,Z3501⟩⟩,⟨⟨Z703,Z5266,Z703,Z703⟩,⟨Z1726,Z5688,Z1726,Z1726⟩,⟨(R u56 Z2678 56),Z6674,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3713,(R Z7710 u24 24),Z3713,Z3713⟩⟩,⟨⟨Z881,(R Z5368 u90 90),Z881,Z881⟩,⟨Z1928,Z5821,Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4231,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z973 20),(R Z5395 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1971,(R Z5964 u68 68),Z1971,Z1971⟩,⟨(R u57 Z3022 57),Z6923,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4607 u107 107) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5486 u91 91),Z1210,Z1210⟩,⟨Z2247,(R Z6192 u24 24),Z2247,Z2247⟩,⟨Z3331,Z7198,Z3331,Z3331⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5032 u117 117),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1582,(R (R Z5613 u106 106) u117 117),Z1582,Z1582⟩,⟨(R u121 Z2542 121),Z6492,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,Z7559,Z3570,Z3570⟩⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z5732,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6777 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3778,(R Z7765 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4324 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z5423 u91 91),Z1070,Z1070⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6022 u68 68),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3105,(R Z6984 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z369 71),Z4688,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5514,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u47 Z2310 47),Z6276,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3385,Z7307,Z3385,Z3385⟩⟩,⟨⟨Z646,(R Z5209 u91 91),Z646,Z646⟩,⟨Z1641,Z5638,Z1641,Z1641⟩,⟨Z2611,(R Z6529 u24 24),Z2611,Z2611⟩,⟨Z3616,(R Z7595 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z798,(R Z5328 u90 90),Z798,Z798⟩,⟨(R Z1843 u35 35),(R Z5763 u106 106),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z6829 u24 24) u28 28) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3828,Z7833,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4413,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R Z5443 u91 91),Z1107,Z1107⟩,⟨Z2069,(R Z6060 u24 24),Z2069,Z2069⟩,⟨(R u126 Z3197 126),Z7054,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4953 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5551 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u47 Z2402 47),Z6348,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3449,Z7409,Z3449,Z3449⟩⟩,⟨⟨Z685,Z5239,Z685,Z685⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5668 u106 106) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2655 99),Z6588,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3671,(R (R Z7689 u24 24) u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5354 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R Z5794 u107 107),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z6858 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3868⟩⟩,⟨⟨⟨Z295,Z4527,Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R Z5465 u91 91) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),Z6120,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z7124 u24 24),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R Z518 u12 12),Z4985,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1541 126),(R Z5589 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2498,(R Z6408 u24 24),Z2498,Z2498⟩,⟨Z3510,Z7496,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5273 u106 106) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,Z5696,Z1736,Z1736⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6698,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3733,(R Z7728 u24 24),Z3733,Z3733⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5374 u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5830,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6888,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4099,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5380 u90 90) u106 106),Z917,Z917⟩,⟨Z1953,(R Z5843 u117 117),Z1953,Z1953⟩,⟨Z2965,Z6893,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4555 u106 106) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5471 u91 91) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z6136,Z2151,Z2151⟩,⟨(R u126 Z3306 126),(R Z7136 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z576 76),Z5000,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1557 63),(R Z5598 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2504 u111 111),Z6428,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3521,(R Z7517 u24 24),Z3521,Z3521⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5280 u107 107),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1754,(R Z5712 u106 106),Z1754,Z1754⟩,⟨Z2706,(R Z6713 u68 68),Z2706,Z2706⟩,⟨Z3741,(R Z7739 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4259 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z5403 u90 90),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z1976,(R Z5984 u68 68),Z1976,Z1976⟩,⟨(R u57 Z3034 57),Z6934,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R Z4635 u117 117),Z334,Z334⟩,⟨(R Z1232 u120 120),(R Z5494 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2256,Z6232,Z2256,Z2256⟩,⟨Z3352,(R Z7244 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5620 u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2581 u54 54),(R Z6500 u24 24),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3591,(R (R Z7578 u24 24) u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5315 u90 90) u91 91),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨Z2825,(R Z6791 u68 68),Z2825,Z2825⟩,⟨Z3786,Z7789,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4348 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5429 u91 91),Z1076,Z1076⟩,⟨(R u56 Z2038 56),Z6036,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3116,(R Z6996 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z398 1),(R Z4922 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5522 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2342 u111 111),Z6304,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3415,(R Z7344 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z652,(R Z5214 u91 91),Z652,Z652⟩,⟨Z1652,(R Z5648 u117 117),Z1652,Z1652⟩,⟨Z2635,(R Z6538 u28 28),Z2635,Z2635⟩,⟨Z3632,Z7623,Z3632,Z3632⟩⟩,⟨⟨Z804,(R Z5341 u90 90),Z804,Z804⟩,⟨(R u99 Z1850 99),(R (R Z5770 u106 106) u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z6837 u24 24) u68 68),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨Z3833,Z7851,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z263,(R Z4435 u107 107),Z263,Z263⟩,⟨Z1115,(R Z5448 u91 91),Z1115,Z1115⟩,⟨(R Z2079 u120 120),Z6082,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3202 126),Z7068,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z459,(R Z4960 u91 91),Z459,Z459⟩,⟨Z1485,(R Z5557 u107 107),Z1485,Z1485⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z6364 u28 28),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3469,(R Z7439 u24 24),Z3469,Z3469⟩⟩,⟨⟨Z693,(R Z5248 u106 106),Z693,Z693⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5675 u107 107),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2666,Z6614,Z2666,Z2666⟩,⟨Z3691,(R (R Z7696 u24 24) u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5359 u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R (R Z5803 u107 107) u117 117),Z1908,Z1908⟩,⟨(R u121 Z2949 121),(R Z6870 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4115,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5385 u90 90) u107 107),Z943,Z943⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6899,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4567 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5476 u91 91) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u46 46),Z6168,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z7163,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z584 76),(R Z5019 u106 106),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u63 Z1563 63),Z5602,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2509 57),(R Z6452 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z7526 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z733 71),(R Z5288 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,(R Z5718 u107 107),Z1761,Z1761⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6743 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3756,(R Z7744 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4288 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R Z5410 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R (R Z5992 u28 28) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3092 u64 64),Z6953,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4644,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5501 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,Z6244,Z2285,Z2285⟩,⟨Z3372,(R Z7256 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z628,(R (R Z5193 u90 90) u91 91),Z628,Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z6513 u24 24),Z2596,Z2596⟩,⟨Z3596,(R Z7584 u24 24),Z3596,Z3596⟩⟩,⟨⟨Z787,(R (R Z5319 u90 90) u91 91),Z787,Z787⟩,⟨Z1832,(R (R Z5753 u106 106) u107 107),Z1832,Z1832⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6807 u24 24) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3805,Z7804,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4379,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5434 u91 91) u107 107),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2046 56),Z6046,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3120,Z7014,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z418 65),Z4935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5527,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2347 u111 111),Z6316,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3425,Z7365,Z3425,Z3425⟩⟩,⟨⟨Z663,(R Z5220 u91 91),Z663,Z663⟩,⟨Z1656,(R Z5659 u117 117),Z1656,Z1656⟩,⟨Z2644,(R Z6562 u28 28),Z2644,Z2644⟩,⟨Z3654,(R (R Z7633 u24 24) u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z817 1),(R Z5345 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u68 68),(R (R Z5779 u106 106) u117 117),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R Z6843 u28 28) u68 68),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,Z3859⟩⟩,⟨⟨⟨Z270,(R Z4455 u117 117),Z270,Z270⟩,⟨Z1123,(R Z5456 u91 91),Z1123,Z1123⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z7090,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4972,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1496,Z5566,Z1496,Z1496⟩,⟨(R u47 Z2461 47),Z6380,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3475,(R Z7448 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z700,(R Z5254 u117 117),Z700,Z700⟩,⟨Z1712,(R Z5683 u117 117),Z1712,Z1712⟩,⟨(R u56 Z2672 56),Z6654,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3708,(R Z7703 u24 24),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z875 20),(R Z5365 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1923 u117 117),Z5817,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6877 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4203,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5391 u90 90),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1966,(R Z5910 u24 24),Z1966,Z1966⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6918,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4584 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5482 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z6184,Z2243,Z2243⟩,⟨Z3323,Z7174,Z3323,Z3323⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5025 u107 107) u117 117),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u63 Z1572 63),(R Z5610 u106 106),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u57 Z2525 57),Z6476,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3566,Z7537,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z745 71),(R Z5294 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1792 99),Z5725,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6769 u28 28) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3763,(R Z7759 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4308 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,(R Z5420 u91 91),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R Z6012 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3102,Z6973,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z363 71),Z4668,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5511 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6256 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3380,Z7295,Z3380,Z3380⟩⟩,⟨⟨Z635,(R Z5201 u90 90),Z635,Z635⟩,⟨Z1638,Z5632,Z1638,Z1638⟩,⟨Z2607,(R Z6525 u24 24),Z2607,Z2607⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1836,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1836,Z1836⟩,⟨(R u63 Z2842 63),(R Z6814 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3823,Z7811,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4392,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,(R Z5438 u91 91),Z1104,Z1104⟩,⟨Z2058,Z6054,Z2058,Z2058⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7027,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4946 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5544 u106 106),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6332,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7388,Z3443,Z3443⟩⟩,⟨⟨Z679,Z5235,Z679,Z679⟩,⟨(R u1 Z1666 1),(R Z5665 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z6580,Z2648,Z2648⟩,⟨Z3666,Z7663,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z830 1),(R Z5350 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,(R Z5790 u107 107),Z1879,Z1879⟩,⟨(R u57 Z2936 57),(R Z6848 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3863⟩⟩,⟨⟨⟨Z292,Z4508,Z292,Z292⟩,⟨Z1127,(R (R Z5460 u91 91) u117 117),Z1127,Z1127⟩,⟨(R u57 Z2093 57),Z6112,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3210 126),Z7113,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z493,(R Z4982 u107 107),Z493,Z493⟩,⟨(R u126 Z1530 126),Z5579,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2491,Z6400,Z2491,Z2491⟩,⟨Z3503,Z7479,Z3503,Z3503⟩⟩,⟨⟨Z704,(R (R Z5268 u106 106) u107 107),Z704,Z704⟩,⟨Z1729,(R Z5689 u117 117),Z1729,Z1729⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6682,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3715,(R Z7723 u24 24),Z3715,Z3715⟩⟩,⟨⟨Z882,(R (R Z5369 u90 90) u117 117),Z882,Z882⟩,⟨Z1931,(R Z5824 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4239 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z974 20),(R Z5397 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1972,(R Z5968 u68 68),Z1972,Z1972⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6926,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4615 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5488 u91 91),Z1222,Z1222⟩,⟨Z2248,Z6200,Z2248,Z2248⟩,⟨Z3333,(R Z7217 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5034,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1600 u91 91),(R Z5615 u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2547 121),(R (R Z6493 u24 24) u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7566,Z3572,Z3572⟩⟩,⟨⟨Z772,Z5305,Z772,Z772⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5733,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2815 126),(R Z6779 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,(R Z7768 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4325 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z5424 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6024 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3106,(R Z6986 u24 24),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z370 71),(R Z4695 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1296,Z5515,Z1296,Z1296⟩,⟨Z2313,Z6292,Z2313,Z2313⟩,⟨Z3386,Z7318,Z3386,Z3386⟩⟩,⟨⟨Z647,(R Z5210 u91 91),Z647,Z647⟩,⟨Z1643,(R Z5639 u117 117),Z1643,Z1643⟩,⟨Z2612,(R Z6530 u24 24),Z2612,Z2612⟩,⟨Z3617,(R Z7596 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z799,(R Z5333 u90 90),Z799,Z799⟩,⟨(R u99 Z1845 99),(R (R Z5764 u106 106) u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6830 u24 24) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3829,Z7835,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4415,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5444 u91 91) u106 106),Z1108,Z1108⟩,⟨Z2071,(R Z6062 u28 28),Z2071,Z2071⟩,⟨(R u126 Z3198 126),Z7055,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,(R Z4954 u91 91),Z436,Z436⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5552 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6356,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3454,(R Z7412 u24 24),Z3454,Z3454⟩⟩,⟨⟨Z686,Z5240,Z686,Z686⟩,⟨(R u65 Z1692 65),(R Z5670 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2656 99),Z6593,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3675,(R (R Z7691 u24 24) u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z847 65),(R Z5355 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R Z5796 u107 107),Z1895,Z1895⟩,⟨(R u57 Z2945 57),(R Z6859 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3873⟩⟩,⟨⟨⟨Z296,(R Z4539 u117 117),Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R Z5466 u91 91) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z7126 u24 24),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u76 Z520 76),Z4986,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1542 126),Z5591,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,(R Z6409 u28 28),Z2500,Z2500⟩,⟨Z3512,Z7506,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z713 7),(R Z5275 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,(R Z5698 u117 117),Z1741,Z1741⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6700,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3735,(R Z7729 u24 24),Z3735,Z3735⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5375 u90 90) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5833 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6889,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4083 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31809 ok31809)
