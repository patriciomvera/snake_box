import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s25699 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6711214091) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1117019159478976552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 134700509741082) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 1044949473094860826) (lf 2105595) (lf 2105595))) (node (node (lf 900799099506311300) (lf 1008918473160097803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959873587) (lf 1117009263874179124) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 138001460543550) (lf 122610245066907) (lf 122610245066907)) (lf 3375389)) (node (node (lf 1543675923) (lf 14630469684) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 1116998268758032448) (lf 12953559213) (lf 12953559213)) (node (lf 7047274597) (lf 6125057697579801018376) (lf 7047274597) (lf 7047274597)) (lf 3375437)) (node (node (lf 103914386137229) (lf 9150404801462079504412) (lf 103914386137229) (lf 103914386137229)) (node (lf 954873085387358340) (lf 1103509461182251016) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407411994799) (lf 882782497476739084) (lf 131407411994799) (lf 131407411994799)) (lf 3506559))) (node (node (node (lf 1597573) (lf 1035922481624170540) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 8633977040986658373676) (lf 7046766629) (lf 7046766629)) (node (lf 941365585509941392) (lf 16846028832) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 210014640521278) (lf 855785095276511268) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 81000833945388945089052676) (lf 128649974808587) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65425170161703) (lf 864791190724673590) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967070927) (lf 16443375686) (lf 14967070927) (lf 14967070927)) (lf 3162411)) (node (node (lf 10182981046450943836164) (lf 119859250413626) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7084410014100092207262) (lf 9150639015030982262860) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136355080093896) (lf 855758700152176648) (lf 136355080093896) (lf 136355080093896)) (lf 3342687)) (node (node (lf 6375858207) (lf 9150539909450900865052) (lf 6375858207) (lf 6375858207)) (node (lf 14027399365) (lf 134699570216972) (lf 14027399365) (lf 14027399365)) (node (lf 811091) (lf 855785094202769428) (lf 811091) (lf 811091)) (lf 12482723851))) (node (node (node (lf 4630585349) (lf 128649974415371) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 1116987273641754668) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1531287650685304900) (lf 1103509463061299236) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3416479) (lf 13960151082) (lf 3416479) (lf 3416479))) (node (node (lf 253963) (lf 119857237147676) (lf 253963) (lf 253963)) (node (lf 7010591510958326464662) (lf 9150639002936354357302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 1130534363252768862) (lf 7181492323) (lf 7181492323)) (lf 3506485)) (node (node (lf 12282224791) (lf 13691027532) (lf 12282224791) (lf 12282224791)) (node (lf 1597507) (lf 9150639026026098540640) (lf 1597507) (lf 1597507)) (node (lf 13355938164705535279146) (lf 5682263784414951669772) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506539)) (node (node (lf 10625756967207516225552) (lf 102258474123304) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291233317385855918090) (lf 1130507970007253012) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 101165136347158) (lf 1859763) (lf 1859763)) (lf 1138788))) (node (node (node (lf 73735) (lf 1035930178205564986) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1008911876090232884) (lf 4228243495) (lf 4228243495)) (node (lf 2040033) (lf 16844898346) (lf 2040033) (lf 2040033)) (lf 3244303)) (node (node (lf 1433759) (lf 819240) (lf 1433759) (lf 1433759)) (node (lf 32439015923739) (lf 8634112156672061128762) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273252903) (lf 8559955857719852957704) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505150531) (lf 137997836353544) (lf 55530505150531) (lf 55530505150531)) (node (lf 892973) (lf 693631311247785996) (lf 892973) (lf 892973)) (lf 3506553)) (node (node (lf 55528894308389) (lf 1053947873035026472) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495254455082893380) (lf 134700241305622) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16712130743) (lf 999881586957139990) (lf 16712130743) (lf 16712130743)) (lf 1116978477548142603)))) (node (node (node (node (lf 548871) (lf 136348770959400) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 1053936877918650412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 1130525562596212762) (lf 7449862223) (lf 7449862223)) (node (lf 2105581) (lf 107764488110112) (lf 2105581) (lf 2105581))) (node (node (lf 1138699) (lf 1117004865827602443) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 1053965465221333044) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331868826) (lf 1130525565012131902) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3522845)) (node (node (lf 10403094675) (lf 15704342580) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 9150566955237920948296) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047274537) (lf 936838891573641224) (lf 7047274537) (lf 7047274537)) (lf 3375445)) (node (node (lf 846763051944411276) (lf 8043618171436002656284) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12027628456416746422278) (lf 1103463281961631756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407076245678) (lf 675621312663830548) (lf 131407076245678) (lf 131407076245678)) (lf 10469212167))) (node (node (node (lf 1597575) (lf 100059182432267) (lf 1597575) (lf 1597575)) (node (lf 32438747488291) (lf 9150503889449974857772) (lf 32438747488291) (lf 32438747488291)) (node (lf 1728595) (lf 1103473179177041956) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 114360215715876) (lf 17248821441) (lf 17248821441))) (node (node (lf 95118293049477) (lf 1117019160754192486) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091763) (lf 8633977046484216512566) (lf 105015777091763) (lf 105015777091763)) (node (lf 23623114846) (lf 138004279394374) (lf 23623114846) (lf 23623114846)) (lf 3391789)) (node (node (lf 116558702747794) (lf 136351925076026) (lf 116558702747794) (lf 116558702747794)) (node (lf 864796144030826654) (lf 9150593983432754987092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136355080093896) (lf 101164197134344) (lf 136355080093896) (lf 136355080093896)) (lf 3490145)) (node (node (lf 12819095703) (lf 1008892085149630492) (lf 12819095703) (lf 12819095703)) (node (lf 13490495625) (lf 138002669076492) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 114361558532116) (lf 2023669) (lf 2023669)) (lf 12885426187))) (node (node (node (lf 4630814725) (lf 100062269456395) (lf 4630814725) (lf 4630814725)) (node (lf 129753983254668) (lf 864791188308672564) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916693) (lf 1130507971215212582) (lf 14295916693) (lf 14295916693)) (node (lf 3547567) (lf 107764488126532) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 128653330300956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653868811560468630) (lf 8265006138411358617658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 6124949611188743929864) (lf 15772442819) (lf 15772442819)) (lf 3424567)) (node (node (lf 50031738724379) (lf 14227898452) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570617411) (lf 137997837049864) (lf 5570617411) (lf 5570617411)) (node (lf 9224444023324234498250) (lf 666609713483513868) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408241)) (node (node (lf 6644080675) (lf 128649974415400) (lf 6644080675) (lf 6644080675)) (node (lf 129207314784459) (lf 1103509461987557396) (lf 129207314784459) (lf 129207314784459)) (node (lf 958565) (lf 7231862349700968775702) (lf 958565) (lf 958565)) (lf 16644104312))) (node (node (node (lf 1122439) (lf 918839882200645643) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 981894675969933364) (lf 16040452263) (lf 16040452263)) (node (lf 16711950537) (lf 134705744511018) (lf 16711950537) (lf 16711950537)) (lf 3195157)) (node (node (lf 1187857) (lf 112161729380396) (lf 1187857) (lf 1187857)) (node (lf 1414162721943142426) (lf 8043735284817523802176) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108608643239) (lf 7231799291609604079624) (lf 128108608643239) (lf 128108608643239)) (lf 3506497)) (node (node (lf 8043618171440365453450) (lf 7084324429206577840156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042086981) (lf 137997836435464) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726093) (lf 101164465258508) (lf 15906726093) (lf 15906726093)) (lf 3375485)) (node (node (lf 94569074278532) (lf 1053952271081603112) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 134704134275094) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 101165404782618) (lf 2039929) (lf 2039929)) (lf 94567328481320)))) (node (node (node (node (lf 286739) (lf 864785690750451723) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 7084387488397454164012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 137999849668640) (lf 14966972619) (lf 14966972619)) (node (lf 1941693) (lf 127555697704992) (lf 1941693) (lf 1941693))) (node (node (lf 614411) (lf 1008926169741606923) (lf 614411) (lf 614411)) (node (lf 1387172460461703204) (lf 1117021358502264884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510338139) (lf 134703328313412) (lf 6510338139) (lf 6510338139)) (lf 3277089)) (node (node (lf 12013756563) (lf 116560447045686) (lf 12013756563) (lf 12013756563)) (node (lf 4228341807) (lf 9150639012831959007304) (lf 4228341807) (lf 4228341807)) (node (lf 7047258153) (lf 828753600028393480) (lf 7047258153) (lf 7047258153)) (lf 3539285)) (node (node (lf 2214846487) (lf 7379562406379015110684) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 137998104789004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893033) (lf 101165002129428) (lf 893033) (lf 893033)) (lf 327691))) (node (node (node (lf 1335443) (lf 109960223064116) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 9150539918246993887276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 138001058660388) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 1044936279760633894) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 94568469331996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091735) (lf 954863183272247350) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321425) (lf 1130525565817438282) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 1237015) (lf 12885721152) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 1008926170010091610) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030211084331) (lf 855758700689211400) (lf 61030211084331) (lf 61030211084331)) (lf 3391845)) (node (node (lf 53330676293663) (lf 864785690750451752) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638012041) (lf 1130485979774369812) (lf 15638012041) (lf 15638012041)) (node (lf 2056439) (lf 8560172037099036901396) (lf 2056439) (lf 2056439)) (lf 14228185172))) (node (node (node (lf 13221568645) (lf 864793387331960843) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1053942375476805684) (lf 1433647) (lf 1433647)) (node (lf 1728663) (lf 134704134406182) (lf 1728663) (lf 1728663)) (node (lf 3227913) (lf 1071984267011932264) (lf 3227913) (lf 3227913))) (node (node (lf 1433745) (lf 12214255656) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 8043699252721969889338) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280644) (lf 666607513789169672) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955)) (node (node (lf 85232590831888008332066826) (lf 123159932829786) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 16845283370) (lf 13624713411) (lf 13624713411)) (node (lf 1126030764498763978) (lf 666609715362562060) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3391859)) (node (node (lf 11208532131) (lf 1008908577555300392) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 137998775877654) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 882806692101259286) (lf 2007253) (lf 2007253)) (lf 864776894657298443))) (node (node (node (lf 40134925950981) (lf 105559827677195) (lf 40134925950981) (lf 40134925950981)) (node (lf 368681) (lf 1117002666804314164) (lf 368681) (lf 368681)) (node (lf 52232909905947) (lf 138001461477438) (lf 52232909905947) (lf 52232909905947)) (lf 3227927)) (node (node (lf 2214731785) (lf 128654404042796) (lf 2214731785) (lf 2214731785)) (node (lf 1126004373065261234) (lf 981890278594658368) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 131407143526567) (lf 8191029983444245594120) (lf 131407143526567) (lf 131407143526567)) (lf 3211591)) (node (node (lf 18143888236557) (lf 8633850931400998748188) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 8560027917512914272268) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 94569074278532) (lf 1008922871206674472) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724033677) (lf 1130534358420930582) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130745) (lf 1044919782924877850) (lf 16712130745) (lf 16712130745)) (lf 102263909990440)))) (node (node (node (node (lf 1106053) (lf 981879282806915083) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 8043645201829859950636) (lf 2751782921) (lf 2751782921)) (node (lf 123709085556937) (lf 138001863180320) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986733119) (lf 936839992964333604) (lf 7986733119) (lf 7986733119))) (node (node (lf 1155085) (lf 1117012563684425818) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 837769592960401462) (lf 1499191) (lf 1499191)) (node (lf 12913153249393756454942) (lf 1130525565414785092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943)) (node (node (lf 29139004465171) (lf 128655075131446) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691405471) (lf 1008918473428697164) (lf 106115691405471) (lf 106115691405471)) (node (lf 8121032777) (lf 936839991085285384) (lf 8121032777) (lf 8121032777)) (lf 3473755)) (node (node (lf 4228112411) (lf 8633995046589074866204) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 134699569987596) (lf 57729259986953) (lf 57729259986953)) (node (lf 958547) (lf 936838892378947604) (lf 958547) (lf 958547)) (lf 425991))) (node (node (node (lf 1089541) (lf 6711312395) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 1008900881242652716) (lf 3020251173) (lf 3020251173)) (node (lf 1728659) (lf 1130514568150859812) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 114360349933606) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980775231620) (lf 105563585773596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617327796375) (lf 8634085132875273601078) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 138004280246376) (lf 6913040483) (lf 6913040483)) (lf 3375413)) (node (node (lf 1252030385236402182) (lf 116561655005256) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1153027620231151800) (lf 8634112174264247173210) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61030076604459) (lf 114358336667656) (lf 61030076604459) (lf 61030076604459)) (lf 3359083)) (node (node (lf 53330676293649) (lf 94564711235624) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979639883) (lf 1130494775867523092) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 1044949472692207636) (lf 2056419) (lf 2056419)) (lf 15033491552))) (node (node (node (lf 11074183301) (lf 981886979388424203) (lf 11074183301) (lf 11074183301)) (node (lf 909359) (lf 1116994970222805044) (lf 909359) (lf 909359)) (node (lf 1843413) (lf 1130534359494672422) (lf 1843413) (lf 1843413)) (node (lf 3195149) (lf 1044949475913433156) (lf 3195149) (lf 3195149))) (node (node (lf 1695883) (lf 13690830888) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 8634058113476532584506) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304034852) (lf 7231790284410349322248) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162431)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 7315742797) (lf 8559955859918876213260) (lf 7315742797) (lf 7315742797)) (lf 3408249)) (node (node (lf 15235080355) (lf 954868679756480552) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 138001058545686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974951) (lf 855766397270605846) (lf 974951) (lf 974951)) (lf 1008892084880637959))) (node (node (node (lf 79791760605864921497911300) (lf 1035937874786959432) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 981901273039798324) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 138003608961118) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195163)) (node (node (lf 14026940557) (lf 12885426228) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078618) (lf 1008911876358930496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108013067185963174) (lf 101164196823048) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3342663)) (node (node (lf 1279039888305635340) (lf 981870486713958428) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289221) (lf 1130514566271811592) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927759) (lf 1044912086343565324) (lf 7449927759) (lf 7449927759)) (lf 3383707)) (node (node (lf 56628540153895) (lf 1053965465221333032) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062962225558880396) (lf 137999044395034) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056427) (lf 84667093303322) (lf 2056427) (lf 2056427)) (lf 116553870016523))))) (node (node (node (node (node (lf 155653) (lf 9328951336) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 981879282806980652) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731147) (lf 137999044624410) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 101166075904032) (lf 2056429) (lf 2056429))) (node (node (lf 900799099506311300) (lf 112156897542155) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959840803) (lf 1053962166686400564) (lf 3959840803) (lf 3959840803)) (node (lf 122610245001371) (lf 1130514569895690302) (lf 122610245001371) (lf 122610245001371)) (lf 3391773)) (node (node (lf 1812111379) (lf 15033172020) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 9150639008433912496192) (lf 12953559197) (lf 12953559197)) (node (lf 57731273498665) (lf 738665108498317320) (lf 57731273498665) (lf 57731273498665)) (lf 3391821)) (node (node (lf 86321998758028) (lf 7084387479601361141788) (lf 86321998758028) (lf 86321998758028)) (node (lf 954875284410613892) (lf 1130531058946473992) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407344877774) (lf 1044912086343794700) (lf 131407344877774) (lf 131407344877774)) (lf 3539327))) (node (node (node (lf 1138823) (lf 1053936877918584839) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 9150485875051465343020) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322190992) (lf 138003608223776) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210014103650366) (lf 1044936279626416164) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 81000834017446539126980612) (lf 136347495727115) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 8633941017687197483062) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967070879) (lf 16846028870) (lf 14967070879) (lf 14967070879)) (lf 3195179)) (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144299327662) (lf 981901273710936148) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16644907238) (lf 74771488653320) (lf 16644907238) (lf 16644907238)) (lf 3375457)) (node (node (lf 10671579287) (lf 8265123215508996046876) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035269) (lf 137998105100300) (lf 128107132035269) (lf 128107132035269)) (node (lf 811059) (lf 882806691967041556) (lf 811059) (lf 811059)) (lf 12483387450))) (node (node (node (lf 1409392645) (lf 136347495333899) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 8634112148975479734316) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531287650685304852) (lf 1130534359360454692) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3449251) (lf 882809992917844030) (lf 3449251) (lf 3449251))) (node (node (lf 385035) (lf 123155772080156) (lf 385035) (lf 385035)) (node (lf 9076653869361651925142) (lf 7379562422871689527354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772475619) (lf 1103512766159634536) (lf 15772475619) (lf 15772475619)) (lf 3522869)) (node (node (lf 819742003734659206) (lf 136353133035596) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 1117019159478976612) (lf 4765294659) (lf 4765294659)) (node (lf 13355929156955920744490) (lf 666609712812425228) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539307)) (node (node (lf 1335331) (lf 119852807651368) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 909808496441638932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 882787994900365334) (lf 1728691) (lf 1728691)) (lf 15436144742))) (node (node (node (lf 188423) (lf 1053944574500093963) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 105559827677236) (lf 7449468967) (lf 7449468967)) (node (lf 2040009) (lf 138002265882666) (lf 2040009) (lf 2040009)) (lf 3260687)) (node (node (lf 1695903) (lf 15704342568) (lf 1695903) (lf 1695903)) (node (lf 1414164371814629418) (lf 900825485301841984) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808136231) (lf 5682272789415183171592) (lf 61029808136231) (lf 61029808136231)) (lf 3375425)) (node (node (lf 6862900449933387776138) (lf 774704900767809564) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412161093) (lf 1103472077786349576) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693645) (lf 828747003226963980) (lf 7315693645) (lf 7315693645)) (lf 3539321)) (node (node (lf 55528894341157) (lf 1116998268757737512) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495254455082893324) (lf 137998776188950) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2023655) (lf 1044949472826425366) (lf 2023655) (lf 2023655)) (lf 94560953106439)))) (node (node (node (node (lf 155659) (lf 94561490010123) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 1116987273641361452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 1130531060154433562) (lf 14027448523) (lf 14027448523)) (node (lf 2105533) (lf 12348604448) (lf 2105533) (lf 2105533))) (node (node (lf 106507) (lf 116554944118795) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 1117015860944044084) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331803290) (lf 1103509464806129726) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178785)) (node (node (lf 10403111059) (lf 16643981364) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 1117002666804543560) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755017) (lf 8560027915313891016712) (lf 66527500755017) (lf 66527500755017)) (lf 3391829)) (node (node (lf 103364630315148) (lf 837755299309240348) (lf 103364630315148) (lf 103364630315148)) (node (lf 98531217785703672605851654) (lf 1130484879725854732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1076488969238724782) (lf 828747003763834900) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 10470088732))) (node (node (node (lf 1204363) (lf 102258474123275) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 8265096202707324796972) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 1130494776941264932) (lf 6107603027) (lf 6107603027)) (node (lf 141303889002688) (lf 1044949473765949476) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 112710479093893) (lf 1117021358502264843) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 9150485880549023481910) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818464) (lf 138004682096710) (lf 193520556818464) (lf 193520556818464)) (lf 3457325)) (node (node (lf 116558232961156) (lf 116561118134336) (lf 116558232961156) (lf 116558232961156)) (node (lf 860289795624386718) (lf 1053958868151599188) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16644907208) (lf 114361558433800) (lf 16644907208) (lf 16644907208)) (lf 3514795)) (node (node (lf 14966579351) (lf 1053928081826021404) (lf 14966579351) (lf 14966579351)) (node (lf 15638077641) (lf 1130525561656688652) (lf 15638077641) (lf 15638077641)) (node (lf 2056437) (lf 855765297758978068) (lf 2056437) (lf 2056437)) (lf 13422878792))) (node (node (node (lf 9463472261) (lf 1116992771199516683) (lf 9463472261) (lf 9463472261)) (node (lf 129754989961356) (lf 981884780365135924) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295802005) (lf 1130511269750145062) (lf 14295802005) (lf 14295802005)) (node (lf 3383707) (lf 114362364133444) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 136349911810076) (lf 1187979) (lf 1187979)) (node (lf 136902151184567) (lf 864793389747929146) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442787) (lf 828739306377019400) (lf 15772442787) (lf 15772442787)) (lf 3522871)) (node (node (lf 50031738740763) (lf 126458065109076) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644359235) (lf 137998105485324) (lf 6644359235) (lf 6644359235)) (node (lf 1126030764565946594) (lf 828743704692031500) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3457393)) (node (node (lf 2886000675) (lf 1053942375476805672) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 1130531059751780372) (lf 120410416439491) (lf 120410416439491)) (node (lf 958549) (lf 7231871356900223533078) (lf 958549) (lf 958549)) (lf 16643981323))) (node (node (node (lf 1237127) (lf 954868679756480523) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 1008916274136809524) (lf 16040583343) (lf 16040583343)) (node (lf 136354475966664) (lf 138004279394346) (lf 136354475966664) (lf 136354475966664)) (lf 3227925)) (node (node (lf 1140957193) (lf 116559775957036) (lf 1140957193) (lf 1140957193)) (node (lf 11584834533905444192282) (lf 954868680830386240) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 135805726957799) (lf 675614715594063880) (lf 135805726957799) (lf 135805726957799)) (lf 3522881)) (node (node (lf 8043618172539877081226) (lf 7822194192156302082076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042021381) (lf 134702523547656) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906726061) (lf 76970511826956) (lf 15906726061) (lf 15906726061)) (lf 3391869)) (node (node (lf 11544076450) (lf 1117002666804314152) (lf 11544076450) (lf 11544076450)) (node (lf 112713566560397) (lf 138002669158422) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 84667093221402) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 3489988619)))) (node (node (node (node (lf 548883) (lf 918828887084204043) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 8043618180232095678508) (lf 2751782949) (lf 2751782949)) (node (lf 16040714443) (lf 16844668960) (lf 16040714443) (lf 16040714443)) (node (lf 1153058959936815292) (lf 1044942872669356064) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1155211) (lf 119853479051275) (lf 1155211) (lf 1155211)) (node (lf 1387172460461703188) (lf 7527109351664846848054) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510338127) (lf 138001863196740) (lf 6510338127) (lf 6510338127)) (lf 3195173)) (node (node (lf 14161240211) (lf 119858981978166) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 954875277900152908) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500738633) (lf 7010510420318724866056) (lf 66527500738633) (lf 66527500738633)) (lf 3359067)) (node (node (lf 4228128799) (lf 8043645193033766928412) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 1103472078054785036) (lf 1646665) (lf 1646665)) (node (lf 202317522370664) (lf 81368558338068) (lf 202317522370664) (lf 202317522370664)) (lf 1138728))) (node (node (node (lf 1597587) (lf 112155286732811) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 8265123224305089069100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 1130507971080994852) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 882796791127900198) (lf 3219847) (lf 3219847))) (node (node (lf 7526974222789667537028) (lf 10469408796) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107859607) (lf 9150539923744552026166) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345490641) (lf 1130534361910591562) (lf 141302345490641) (lf 141302345490641)) (lf 3244337)) (node (node (lf 10256632915856606773254) (lf 128655746220096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691421881) (lf 9150593986731289870426) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930564976683) (lf 882780298453483528) (lf 59930564976683) (lf 59930564976683)) (lf 3424613)) (node (node (lf 35736342732817) (lf 900814488306286632) (lf 35736342732817) (lf 35736342732817)) (node (lf 1044949476249731208) (lf 1130488178797658132) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023651) (lf 909808493555925012) (lf 2023651) (lf 2023651)) (lf 14227767307))) (node (node (node (lf 10000375941) (lf 918836583665713163) (lf 10000375941) (lf 10000375941)) (node (lf 385067) (lf 1116992771199516724) (lf 385067) (lf 385067)) (node (lf 1826967) (lf 138002669289510) (lf 1826967) (lf 1826967)) (node (lf 3260681) (lf 1044949475510779966) (lf 3260681) (lf 3260681))) (node (node (lf 1695889) (lf 12482723880) (lf 1695889) (lf 1695889)) (node (lf 16644513974) (lf 918836585276473402) (lf 16644513974) (lf 16644513974)) (node (lf 107598678076773038304280612) (lf 6051198663690790535176) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723)) (node (node (lf 85232590957989897477251082) (lf 14630551642) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 138001460928574) (lf 14161584323) (lf 14161584323)) (node (lf 1941613) (lf 7453151215494289850380) (lf 1941613) (lf 1941613)) (lf 3424627)) (node (node (lf 12013838499) (lf 102261292744744) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 1130493676490096662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 101165136658454) (lf 2023543) (lf 2023543)) (lf 918820090991050763))) (node (node (node (lf 40134926016521) (lf 105562445217856) (lf 40134926016521) (lf 40134926016521)) (node (lf 532525) (lf 981896874993221684) (lf 532525) (lf 532525)) (node (lf 52232909840411) (lf 138002266783818) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 139273) (lf 136350985551916) (lf 139273) (lf 139273)) (node (lf 9224227824150620029082) (lf 8486484164185122619456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135805726941351) (lf 6051225685288554807304) (lf 135805726941351) (lf 135805726941351)) (lf 3227975)) (node (node (lf 15944730714125) (lf 837755296490618908) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 1130511267736879112) (lf 117111747322053) (lf 117111747322053)) (node (lf 909419) (lf 101164465340428) (lf 909419) (lf 909419)) (lf 3506557)) (node (node (lf 11544076420) (lf 1117009263874179112) (lf 11544076420) (lf 11544076420)) (node (lf 130306155323533) (lf 137999044313114) (lf 130306155323533) (lf 130306155323533)) (node (lf 17249018041) (lf 738675005982015514) (lf 17249018041) (lf 17249018041)) (lf 105557411561483)))) (node (node (node (node (lf 1138821) (lf 1008900880973791243) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 864785693166534700) (lf 7046766631) (lf 7046766631)) (node (lf 123709085556881) (lf 16844898336) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449862207) (lf 8560036937906308562980) (lf 7449862207) (lf 7449862207))) (node (node (lf 42334217707533) (lf 123152013983755) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 8633913996089433210934) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321435) (lf 1103509465208782916) (lf 15101321435) (lf 15101321435)) (lf 3260711)) (node (node (lf 46732801122323) (lf 105565599039546) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691372719) (lf 1035940071327170636) (lf 106115691372719) (lf 106115691372719)) (node (lf 8121032745) (lf 8560036922513145774088) (lf 8121032745) (lf 8121032745)) (lf 3490139)) (node (node (lf 6375596059) (lf 9150503880653881835548) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 137998104870924) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 8560027921910960783380) (lf 974947) (lf 974947)) (lf 1105972))) (node (node (node (lf 872488965) (lf 9328951348) (lf 872488965) (lf 872488965)) (node (lf 3020251149) (lf 8634085127377715462188) (lf 3020251149) (lf 3020251149)) (node (lf 14698569923) (lf 134704134389796) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 1044926379994955814) (lf 3285391) (lf 3285391))) (node (node (lf 139275) (lf 109961632350236) (lf 139275) (lf 139275)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 134706148016238) (lf 7181475939) (lf 7181475939)) (lf 3391797)) (node (node (lf 10256632915856606773254) (lf 13422592072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140750441922748) (lf 9150639022727563657306) (lf 140750441922748) (lf 140750441922748)) (node (lf 58830516477995) (lf 1044949471886901256) (lf 58830516477995) (lf 58830516477995)) (lf 3391851)) (node (node (lf 10625612834976808796176) (lf 1035922479140667432) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979607107) (lf 134700106858516) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 693636808805924886) (lf 2056403) (lf 2056403)) (lf 15033171979))) (node (node (node (lf 13221666949) (lf 981886982677020730) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 900825483422728244) (lf 3154468903) (lf 3154468903)) (node (lf 1745097) (lf 16845832234) (lf 1745097) (lf 1745097)) (node (lf 3244301) (lf 127557308317766) (lf 3244301) (lf 3244301))) (node (node (lf 1302663) (lf 14227767336) (lf 1302663) (lf 1302663)) (node (lf 34638576115755) (lf 1008908577824047162) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892455) (lf 666607516339306504) (lf 1892455) (lf 1892455)) (lf 3244351)) (node (node (lf 102814874558611) (lf 15704342628) (lf 102814874558611) (lf 102814874558611)) (node (lf 1017928978064244931) (lf 1130484879457419272) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7315742765) (lf 8781316788803793485836) (lf 7315742765) (lf 7315742765)) (lf 3424633)) (node (node (lf 1351717) (lf 981890277923356712) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1130507970141470742) (lf 1679437) (lf 1679437)) (node (lf 974903) (lf 936856484699471894) (lf 974903) (lf 974903)) (lf 85768618082315))) (node (node (node (lf 9740205152082650513412) (lf 1117002668079775816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 1008922871206674484) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 134705745166440) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244315)) (node (node (lf 14026940553) (lf 13422362676) (lf 14026940553) (lf 14026940553)) (node (lf 12953559227) (lf 8634085138372831739968) (lf 12953559227) (lf 12953559227)) (node (lf 1108016365787996326) (lf 882780298318970888) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457353)) (node (node (lf 1279038238836817932) (lf 1116978477548339228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954875284611965122) (lf 134704134160392) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 909391) (lf 855785093665898508) (lf 909391) (lf 909391)) (lf 3408255)) (node (node (lf 88858040197222780681601030) (lf 126450683117608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027648652) (lf 138001058578458) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056411) (lf 114359544397850) (lf 2056411) (lf 2056411)) (lf 119852807553035))))) (node (node (node (node (node (lf 286725) (lf 126453166161960) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 1008900880973856812) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1130514567479771162) (lf 6375989319) (lf 6375989319)) (node (lf 2056381) (lf 91264163037216) (lf 2056381) (lf 2056381))) (node (node (lf 109960357789828) (lf 1035940073810214988) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550856883) (lf 1117012562409111604) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 134704134602814) (lf 120410684874907) (lf 120410684874907)) (lf 3473693)) (node (node (lf 1812127763) (lf 819252) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 9150503904843137646664) (lf 12684992669) (lf 12684992669)) (node (lf 8121032807) (lf 7010501413119470108680) (lf 8121032807) (lf 8121032807)) (lf 3457357)) (node (node (lf 103364630364308) (lf 7379535384781250838556) (lf 103364630364308) (lf 103364630364308)) (node (lf 954875284611965060) (lf 1130534357481406472) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407344877742) (lf 1044949472155336716) (lf 131407344877742) (lf 131407344877742)) (lf 1105931))) (node (node (node (lf 1204359) (lf 1053936877918584843) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 918828888695078956) (lf 7046766601) (lf 7046766601)) (node (lf 1008921229322158224) (lf 134705744511008) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 936856485638996004) (lf 17249018081) (lf 17249018081))) (node (node (lf 95118293082253) (lf 136348770959460) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578662) (lf 9150449851752004452406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 138003608223814) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244331)) (node (node (lf 117108525670533) (lf 12483067962) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144299327646) (lf 9150566961834990714964) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15638249672) (lf 855785093397463048) (lf 15638249672) (lf 15638249672)) (lf 3408225)) (node (node (lf 12819095707) (lf 8634058096983858167836) (lf 12819095707) (lf 12819095707)) (node (lf 114912455598217) (lf 1130514566540247052) (lf 114912455598217) (lf 114912455598217)) (node (lf 679987) (lf 101165002440724) (lf 679987) (lf 679987)) (lf 12885426183))) (node (node (node (lf 2483134469) (lf 837769590141796363) (lf 2483134469) (lf 2483134469)) (node (lf 103365704188044) (lf 9150638997438796218412) (lf 103365704188044) (lf 103365704188044)) (node (lf 12544308434414017740820) (lf 137999849701414) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3482023) (lf 104465953243198) (lf 3482023) (lf 3482023))) (node (node (lf 647199) (lf 10469802012) (lf 647199) (lf 647199)) (node (lf 9076626847213796245654) (lf 7527136375461634375738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (lf 3359031)) (node (node (lf 1269787) (lf 119860995244116) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1117021358502264932) (lf 5033730115) (lf 5033730115)) (node (lf 131407546245347) (lf 6051198665889813790732) (lf 131407546245347) (lf 131407546245347)) (lf 3285391)) (node (node (lf 2617548835) (lf 123151745187880) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 134704134258708) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 1044917583901622294) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15435874315))) (node (node (node (lf 319495) (lf 1053944576715079738) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1116998268757737524) (lf 7449600047) (lf 7449600047)) (node (lf 16711950549) (lf 16846028842) (lf 16711950549) (lf 16711950549)) (lf 3293455)) (node (node (lf 1695919) (lf 16643981352) (lf 1695919) (lf 1695919)) (node (lf 1414164371814629402) (lf 9150485886046581620800) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 65427854647335) (lf 6124994647185017716744) (lf 65427854647335) (lf 65427854647335)) (lf 3408193)) (node (node (lf 8043492070650799079562) (lf 1116978477548240924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 1103473177297993736) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693613) (lf 693631313126834188) (lf 7315693613) (lf 7315693613)) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 109957874253864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 909809595953266710) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781943) (lf 8560289131788860375062) (lf 16577781943) (lf 16577781943)) (lf 94567060045864)))) (node (node (node (node (lf 286731) (lf 819749693805658123) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 8264961094718503436332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 1130534358689366042) (lf 14966989007) (lf 14966989007)) (node (lf 2007277) (lf 13960151072) (lf 2007277) (lf 2007277))) (node (node (lf 221195) (lf 1053958868151468043) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 128649974808628) (lf 12550824083) (lf 12550824083)) (node (lf 1126020317460381850) (lf 1130531062570352702) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211553)) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 8634112164368642523208) (lf 4362592311) (lf 4362592311)) (node (lf 8121032805) (lf 8781388844198808289288) (lf 8121032805) (lf 8121032805)) (lf 3424597)) (node (node (lf 1302559) (lf 8633913981795782049820) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 1103466580496564236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909421) (lf 693635711173345300) (lf 909421) (lf 909421)) (lf 10469212171))) (node (node (node (lf 1335435) (lf 105557411659787) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 954857685714108460) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704933395) (lf 134701180600356) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 8781695104366632828964) (lf 3162371) (lf 3162371))) (node (node (lf 112711552835717) (lf 1117021359777448042) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 9150503894947532996662) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818464) (lf 134704134701130) (lf 193520556818464) (lf 193520556818464)) (lf 3506477)) (node (node (lf 954848892909928580) (lf 119859653066816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 1117009263874310228) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 999900281473581064) (lf 1925227) (lf 1925227)) (lf 3539297)) (node (node (lf 14966841503) (lf 9150638988642703196188) (lf 14966841503) (lf 14966841503)) (node (lf 14027399305) (lf 1103509461450686476) (lf 14027399305) (lf 14027399305)) (node (lf 2007267) (lf 936856484565254164) (lf 2007267) (lf 2007267)) (lf 13691314252))) (node (node (node (lf 10000343173) (lf 1116992772475125814) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763625100) (lf 1008906378532012084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098995421161226388) (lf 137999849930790) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 13960151110) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 11543085096) (lf 1187975) (lf 1187975)) (node (lf 12886417590) (lf 8633941019886220738618) (lf 12886417590) (lf 12886417590)) (node (lf 1053968771877191842) (lf 7010393326728413020168) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3359035)) (node (node (lf 50031738707987) (lf 128657088397396) (lf 50031738707987) (lf 50031738707987)) (node (lf 5570650179) (lf 137998776573974) (lf 5570650179) (lf 5570650179)) (node (lf 1126030764565946570) (lf 7010429357724455305228) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3482023)) (node (node (lf 3422904355) (lf 864793387331960872) (lf 3422904355) (lf 3422904355)) (node (lf 129207314800843) (lf 1130534358286712852) (lf 129207314800843) (lf 129207314800843)) (node (lf 958517) (lf 747680006213517334) (lf 958517) (lf 958517)) (lf 774704900767711243))) (node (node (node (lf 1368199) (lf 981890277923356683) (lf 1368199) (lf 1368199)) (node (lf 130854635823270) (lf 109957874253876) (lf 130854635823270) (lf 130854635823270)) (node (lf 1794139) (lf 138004682096682) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (node (lf 105016045559963) (lf 8634031095177303195712) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777063) (lf 7453160220494521352200) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 112713432342723) (lf 138001058430984) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906480301) (lf 114358604791820) (lf 15906480301) (lf 15906480301)) (lf 3416479)) (node (node (lf 94569074278532) (lf 1117004865827602472) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886871693) (lf 1130525562327777302) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583272) (lf 909811792090497050) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 9328558120)))) (node (node (node (node (lf 548899) (lf 954857684640038923) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 8633913990591875072044) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 16845832224) (lf 16040845519) (lf 16040845519)) (node (lf 7986864223) (lf 127557308317728) (lf 7986864223) (lf 7986864223))) (node (node (lf 1269899) (lf 1053962166686400523) (lf 1269899) (lf 1269899)) (node (lf 11363716796102272647188) (lf 7822257256844736544822) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6376087631) (lf 134704134651972) (lf 6376087631) (lf 6376087631)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405495) (lf 9150539935839179931724) (lf 106115691405495) (lf 106115691405495)) (node (lf 66527500738601) (lf 747672309632122888) (lf 66527500738601) (lf 66527500738601)) (lf 3391835)) (node (node (lf 6375612447) (lf 864776897073512476) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 1130493675819008012) (lf 57729259987013) (lf 57729259987013)) (node (lf 974965) (lf 114359141662740) (lf 974965) (lf 974965)) (lf 11543830572))) (node (node (node (lf 1597603) (lf 116553870114827) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 8634058105779951190060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794259) (lf 1103489671851704356) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 936856485773213734) (lf 3227907) (lf 3227907))) (node (node (lf 7527046280383705464964) (lf 100066027552796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 9150566945342316298294) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248821457) (lf 138003609157726) (lf 17248821457) (lf 17248821457)) (lf 3260721)) (node (node (lf 1252017190627065862) (lf 136352327729216) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 141300197744825) (lf 1053962166686482522) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076801099) (lf 936856483759947784) (lf 61030076801099) (lf 61030076801099)) (lf 3457381)) (node (node (lf 53328528777233) (lf 981879282806915112) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 137998641659924) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 114359141974036) (lf 2023635) (lf 2023635)) (lf 14630838362))) (node (node (node (lf 11074117765) (lf 954865381221548043) (lf 11074117765) (lf 11074117765)) (node (lf 385063) (lf 864793387331960884) (lf 385063) (lf 385063)) (node (lf 2023575) (lf 1130525563401519142) (lf 2023575) (lf 2023575)) (node (lf 3293449) (lf 114362363199556) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 12885426216) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 8265123232001670463546) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678058756990325784612) (lf 6124985639985762959368) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3506491)) (node (node (lf 85232590957989897410068490) (lf 136354072559706) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 138003608412254) (lf 15235326147) (lf 15235326147)) (node (lf 893035) (lf 936830095748923404) (lf 893035) (lf 893035)) (lf 3252619)) (node (node (lf 15235063971) (lf 1035930175722176552) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478226456714) (lf 1130494776001740822) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 991351) (lf 114361558548502) (lf 991351) (lf 991351)) (lf 981870486713761799))) (node (node (node (lf 9740061023700435124228) (lf 1035933476740448320) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 532521) (lf 1008918473160097844) (lf 532521) (lf 532521)) (node (lf 50033349713947) (lf 16443375800) (lf 50033349713947) (lf 50033349713947)) (lf 3293463)) (node (node (lf 270353) (lf 12214255668) (lf 270353) (lf 270353)) (node (lf 1126004373065261210) (lf 8634058116775067467840) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108016365787996386) (lf 6125012661583527231496) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3260743)) (node (node (lf 18143888187405) (lf 900805692213329948) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342661) (lf 134699301781512) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960527) (lf 909804095509184524) (lf 7449960527) (lf 7449960527)) (lf 3539325)) (node (node (lf 1368103) (lf 1053962166686400552) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 1130493676758532122) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712016057) (lf 747682205236772890) (lf 16712016057) (lf 16712016057)) (lf 105562444922920)))) (node (node (node (node (lf 1204357) (lf 94564711235595) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 8633941012189639344172) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008921229322191048) (lf 111058526748704) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 210014640652382) (lf 101166075953188) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 42334217805837) (lf 1053965465221333003) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 9150422830154240180278) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 1130534361507938372) (lf 123710025195727) (lf 123710025195727)) (lf 3309863)) (node (node (lf 46732801187861) (lf 112162668904506) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911309487) (lf 1053954470105088076) (lf 105015911309487) (lf 105015911309487)) (node (lf 7047028777) (lf 8781397851398063046664) (lf 7047028777) (lf 7047028777)) (lf 3539291)) (node (node (lf 4228112407) (lf 8043735265026314502172) (lf 4228112407) (lf 4228112407)) (node (lf 1477237857281687620) (lf 1130507969470382092) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 974931) (lf 747678906701889556) (lf 974931) (lf 974931)) (lf 12214919222))) (node (node (node (lf 1409359877) (lf 126453166161972) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 138002669273124) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 1044949473900167206) (lf 3318163) (lf 3318163))) (node (node (lf 647185) (lf 112160655638556) (lf 647185) (lf 647185)) (node (lf 135802505322647) (lf 1053942375477182518) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778806339) (lf 138004682899566) (lf 6778806339) (lf 6778806339)) (lf 3424565)) (node (node (lf 100615985488019) (lf 136352864600136) (lf 100615985488019) (lf 100615985488019)) (node (lf 140750441922744) (lf 1053965465221365856) (lf 140750441922744) (lf 140750441922744)) (node (lf 13355938164705535475786) (lf 8781695088973470040072) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3441003)) (node (node (lf 10625756950164884652048) (lf 1053936877918584872) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99739700883462732043010058) (lf 137998641741844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 828747003898052630) (lf 2056371) (lf 2056371)) (lf 819207))) (node (node (node (lf 13221798021) (lf 102261292744715) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 918839882200645684) (lf 4228243499) (lf 4228243499)) (node (lf 2040021) (lf 138001460477994) (lf 2040021) (lf 2040021)) (node (lf 3162383) (lf 1044949476316086346) (lf 3162383) (lf 3162383))) (node (node (lf 1433735) (lf 14630469672) (lf 1433735) (lf 1433735)) (node (lf 34638576115739) (lf 9150593969139103825978) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616135) (lf 936830095480487944) (lf 61029942616135) (lf 61029942616135)) (lf 3277119)) (node (node (lf 120407060603027) (lf 16643981412) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 828744804203675660) (lf 893029) (lf 893029)) (lf 3449251)) (node (node (lf 29140078370853) (lf 1008911876090232872) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 1103489670912180246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 8560172038198548529174) (lf 16712130791) (lf 16712130791)) (lf 1053928081825431559))) (node (node (node (lf 9740205152083120300038) (lf 954875276826345483) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959857203) (lf 116554944118836) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 138004682702958) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277083)) (node (node (lf 114358941221000) (lf 13690830900) (lf 114358941221000) (lf 114358941221000)) (node (lf 12685107373) (lf 9150593972437638709312) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720846502) (lf 74771488571400) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195211)) (node (node (lf 86322065875085) (lf 8264961085922410414108) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 138002669043720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449960551) (lf 101164465569804) (lf 7449960551) (lf 7449960551)) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 136347495727144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1130507970409906202) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 882790194058133530) (lf 2056379) (lf 2056379)) (lf 123154362794024))))) (node (node (node (node (node (lf 548869) (lf 136347495235595) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 94564711301164) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 138002669191194) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 104465953177632) (lf 2105589) (lf 2105589))) (node (node (lf 109960827576454) (lf 1053954470104891403) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388643) (lf 123152013983796) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868874) (lf 138002669486142) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3490077)) (node (node (lf 10134659219) (lf 15435874356) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 9150539933640156676168) (lf 1564735) (lf 1564735)) (node (lf 7047274569) (lf 738665110377365512) (lf 7047274569) (lf 7047274569)) (lf 3490125)) (node (node (lf 103364630364300) (lf 7527109337371195686940) (lf 103364630364300) (lf 103364630364300)) (node (lf 56630151028807) (lf 666609718516678668) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407344681134) (lf 7231799298206673846292) (lf 131407344681134) (lf 131407344681134)) (lf 100064618266635))) (node (node (node (lf 1335431) (lf 1116987273641295883) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 8633995055385167888428) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229187940496) (lf 138004682096672) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018049) (lf 8560172045895129923620) (lf 17249018049) (lf 17249018049))) (node (node (lf 112711552868493) (lf 1053968765970890854) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578646) (lf 8265042165009354391606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 134705744511046) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 85771907383428) (lf 128655343566906) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144299262110) (lf 1008922871475208276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355080093896) (lf 882806691161735176) (lf 136355080093896) (lf 136355080093896)) (lf 3440993)) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 15638012101) (lf 134704134193164) (lf 15638012101) (lf 15638012101)) (node (lf 13651122103079349665842) (lf 909828289731313684) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 12886007872))) (node (node (node (lf 4630618117) (lf 1008906378532012043) (lf 4630618117) (lf 4630618117)) (node (lf 129754989961380) (lf 837769590141796404) (lf 129754989961380) (lf 129754989961380)) (node (lf 14295916741) (lf 138001058676774) (lf 14295916741) (lf 14295916741)) (node (lf 3514795) (lf 114361961480254) (lf 3514795) (lf 3514795))) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (node (lf 9076653869361651826838) (lf 8043645209526441345082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 5534653800828964536328) (lf 15504007331) (lf 15504007331)) (lf 3408183)) (node (node (lf 32437539397651) (lf 123159530176596) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033746499) (lf 9150639029324633423974) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962059) (lf 6124985642184786214924) (lf 131407411962059) (lf 131407411962059)) (lf 3375473)) (node (node (lf 2885984291) (lf 6711312424) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 138002669142036) (lf 129206375243971) (lf 129206375243971)) (node (lf 991349) (lf 6125057705276382412822) (lf 991349) (lf 991349)) (lf 15704342539))) (node (node (node (lf 581639) (lf 1116994970222805003) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 918844280247222324) (lf 12819226791) (lf 12819226791)) (node (lf 16711852233) (lf 138003608223786) (lf 16711852233) (lf 16711852233)) (lf 3326223)) (node (node (lf 7600842271574581133446) (lf 11543150636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1414164371814563866) (lf 918839883811356736) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 131407277777123) (lf 828744803935240200) (lf 131407277777123) (lf 131407277777123)) (lf 3440961)) (node (node (lf 8043618172539944263818) (lf 6862963500321660567580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042054213) (lf 1130494775062216712) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315497005) (lf 936833394283855884) (lf 7315497005) (lf 7315497005)) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 1035937872303685672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323595) (lf 1130514567211335702) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023607) (lf 84665214173210) (lf 2023607) (lf 2023607)) (lf 94560953106443)))) (node (node (node (node (lf 548875) (lf 837764092583575563) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 8633895976193365557292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 137999715434528) (lf 16040730831) (lf 16040730831)) (node (lf 2007229) (lf 122058139484192) (lf 2007229) (lf 2007229))) (node (node (lf 352267) (lf 1117009263874179083) (lf 352267) (lf 352267)) (node (lf 837769598262853778) (lf 136347495727156) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 1130534361105285182) (lf 1826911) (lf 1826911)) (lf 3244321)) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 9150620998433449492552) (lf 4228341815) (lf 4228341815)) (node (lf 7047258185) (lf 747672307753074696) (lf 7047258185) (lf 7047258185)) (lf 3490133)) (node (node (lf 2214846491) (lf 9150422815860589019164) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347334) (lf 1130488178260787212) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 909417) (lf 936833394820726804) (lf 909417) (lf 909417)) (lf 1105960))) (node (node (node (lf 1597579) (lf 105562444922932) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 8634031084182186917932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 137999715483684) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 101166210400294) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 10469310492) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 8265096208204882935862) (lf 105015777091751) (lf 105015777091751)) (node (lf 23623114784) (lf 138002669584458) (lf 23623114784) (lf 23623114784)) (lf 3522861)) (node (node (lf 116558702747780) (lf 123158187999296) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362592289) (lf 9150639019429028773972) (lf 4362592289) (lf 4362592289)) (node (lf 61030211084387) (lf 1071957875511640072) (lf 61030211084387) (lf 61030211084387)) (lf 3375461)) (node (node (lf 53328528793629) (lf 837764092583575592) (lf 53328528793629) (lf 53328528793629)) (node (lf 128107132035209) (lf 1130534357749841932) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007219) (lf 8191237155624174780436) (lf 2007219) (lf 2007219)) (lf 13690830859))) (node (node (node (lf 11074084997) (lf 864793387331960839) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 100062269456436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827027) (lf 1130514568285077542) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 127557308973160) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 426024) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 9150449853951027707962) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731139018789) (lf 630578719320277000) (lf 57731139018789) (lf 57731139018789)) (lf 3391803)) (node (node (lf 85231410240267290920763402) (lf 136353669906516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 137999716098084) (lf 6644392003) (lf 6644392003)) (node (lf 1126029664987136202) (lf 7231790286609372577804) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3359091)) (node (node (lf 6644129827) (lf 981886979388424232) (lf 6644129827) (lf 6644129827)) (node (lf 129207314768067) (lf 1130488178931875862) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040053) (lf 855785094336987158) (lf 2040053) (lf 2040053)) (lf 837755296490422283))) (node (node (node (lf 1122313) (lf 1008911876090232843) (lf 1122313) (lf 1122313)) (node (lf 4362444841) (lf 1053952271081603124) (lf 4362444841) (lf 4362444841)) (node (lf 52232909905995) (lf 104465953628222) (lf 52232909905995) (lf 52232909905995)) (lf 3211543)) (node (node (lf 139277) (lf 11543543852) (lf 139277) (lf 139277)) (node (lf 105015911276699) (lf 9150539929242110165056) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288167) (lf 936831194992132104) (lf 135805324288167) (lf 135805324288167)) (lf 3162439)) (node (node (lf 18143888236565) (lf 774704904525938716) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 1130507969201946632) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307833036972) (lf 828752500785184780) (lf 130307833036972) (lf 130307833036972)) (lf 3441021)) (node (node (lf 11074289796) (lf 981901273039798312) (lf 11074289796) (lf 11074289796)) (node (lf 130306155323589) (lf 1103509462121775126) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307161204) (lf 114359544315930) (lf 206716307161204) (lf 206716307161204)) (lf 102258474024971)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879282806915079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 7822284272944942678060) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085573325) (lf 138001460477984) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986864191) (lf 828753601907441700) (lf 7986864191) (lf 7986864191))) (node (node (lf 1663115) (lf 1117012562409111563) (lf 1663115) (lf 1663115)) (node (lf 1387172460461588500) (lf 8043618185729653817398) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6376087583) (lf 138002669535300) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 1220629) (lf 12214632502) (lf 1220629) (lf 1220629)) (node (lf 106115691405487) (lf 9150566957436944203852) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731139051561) (lf 7453232278088559411208) (lf 57731139051561) (lf 57731139051561)) (lf 3440987)) (node (node (lf 2080595991) (lf 8633941003393546321948) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 1130494775330652172) (lf 40136939708425) (lf 40136939708425)) (node (lf 958563) (lf 828752501322055700) (lf 958563) (lf 958563)) (lf 11543085067))) (node (node (node (lf 7158066364012550996100) (lf 119852807651339) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 1130511269615927332) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 8191237165519779430438) (lf 3252619) (lf 3252619))) (node (node (lf 7527046286980976582794) (lf 102265050841116) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642841255) (lf 1008906378800791606) (lf 105015642841255) (lf 105015642841255)) (node (lf 140752589668560) (lf 134705745363048) (lf 140752589668560) (lf 140752589668560)) (lf 3309873)) (node (node (lf 1252030384766599174) (lf 112163608428616) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 106115624304824) (lf 1117012562409193562) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030076801067) (lf 909801896486158344) (lf 61030076801067) (lf 61030076801067)) (lf 3506533)) (node (node (lf 53330676293661) (lf 1008900880973791272) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 1103472078591655956) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 999880487445512212) (lf 2023603) (lf 2023603)) (lf 14630469643))) (node (node (node (lf 13221601413) (lf 981886982408585274) (lf 13221601413) (lf 13221601413)) (node (lf 516143) (lf 1008908577555300404) (lf 516143) (lf 516143)) (node (lf 135254830104726) (lf 1103509463195516966) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178765) (lf 1044942872669372484) (lf 3178765) (lf 3178765))) (node (node (lf 1433739) (lf 13422362664) (lf 1433739) (lf 1433739)) (node (lf 16644571321) (lf 8486484160886587736122) (lf 16644571321) (lf 16644571321)) (node (lf 107598678076771388835266596) (lf 828743704423596040) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522875)) (node (node (lf 102815008792731) (lf 15033204832) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 1130480481410842632) (lf 14161633475) (lf 14161633475)) (node (lf 7315742821) (lf 8191020978444014092300) (lf 7315742821) (lf 7315742821)) (lf 3375481)) (node (node (lf 12013854883) (lf 1053944574500093992) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 137998775959574) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 999900282413105174) (lf 8121147447) (lf 8121147447)) (lf 981870486713761803))) (node (node (node (lf 9740205138888510980100) (lf 1053947873035026443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215908652483279650832) (lf 112156897542196) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1558297154224275530) (lf 16846028984) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326231)) (node (node (lf 9731940489) (lf 12482723892) (lf 9731940489) (lf 9731940489)) (node (lf 1126003273486450842) (lf 9150566950839874437184) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1071984270166999206) (lf 693629114103578632) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3293511)) (node (node (lf 1279039888305635348) (lf 918820090991247388) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111478853765) (lf 137997836664840) (lf 117111478853765) (lf 117111478853765)) (node (lf 909415) (lf 114358604873740) (lf 909415) (lf 909415)) (lf 3359103)) (node (node (lf 30239724216359) (lf 123152013983784) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062963875027697804) (lf 1130494776270176282) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445854497302812360888) (lf 882790193923702810) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 112155286634507)))) (node (node (node (node (lf 1335429) (lf 94567328940076) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 9150449846254446313516) (lf 2751766537) (lf 2751766537)) (node (lf 8265082710607389065360) (lf 138002265882656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 210014640652350) (lf 1044925280483098660) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 80999653353768227677749252) (lf 126453166162020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 8043645207327418089526) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 138002265882694) (lf 123710025195679) (lf 123710025195679)) (lf 3326247)) (node (node (lf 46732801122309) (lf 116560715481146) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911309471) (lf 1117004865827799116) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904835915977) (lf 101164196904968) (lf 136904835915977) (lf 136904835915977)) (lf 3318163)) (node (node (lf 6375596055) (lf 954848889621086236) (lf 6375596055) (lf 6375596055)) (node (lf 1477237857281671176) (lf 1130511268005314572) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 974899) (lf 936839991890591764) (lf 974899) (lf 974899)) (lf 12483354682))) (node (node (node (lf 2483101701) (lf 128649974415367) (lf 2483101701) (lf 2483101701)) (node (lf 3020201997) (lf 1053936877919043628) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 1130525563267301412) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 111063023042602) (lf 3350935) (lf 3350935))) (node (node (lf 90119) (lf 116558702215196) (lf 90119) (lf 90119)) (node (lf 135801968320663) (lf 1116992771199893558) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778806307) (lf 1103509466953613406) (lf 6778806307) (lf 6778806307)) (lf 3473717)) (node (node (lf 12282159251) (lf 116561923440716) (lf 12282159251) (lf 12282159251)) (node (lf 140750441906360) (lf 1117015860944076896) (lf 140750441906360) (lf 140750441906360)) (node (lf 13355938164705535475754) (lf 5534689831825006821388) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3457387)) (node (node (lf 87046201075363972919820304) (lf 1116987273641295912) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291179273090748661770) (lf 134702523645972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 693636810684973078) (lf 1859795) (lf 1859795)) (lf 1106020))) (node (node (node (lf 1105927) (lf 102263910334522) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 954868679756480564) (lf 7449468971) (lf 7449468971)) (node (lf 1843401) (lf 138001863180330) (lf 1843401) (lf 1843401)) (node (lf 3211535) (lf 1071984268622545000) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 15033172008) (lf 1695879) (lf 1695879)) (node (lf 34638576050203) (lf 1035930175722520634) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 8191020976244990836744) (lf 61029942616103) (lf 61029942616103)) (lf 3309887)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734143692867) (lf 1130488177992351752) (lf 46734143692867) (lf 46734143692867)) (node (lf 893005) (lf 8559964867118130970636) (lf 893005) (lf 893005)) (lf 3473785)) (node (node (lf 55528357437477) (lf 105559827677224) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928551710733) (lf 1130511268676403222) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040055) (lf 114359276191766) (lf 2040055) (lf 2040055)) (lf 1053928081825431563))) (node (node (node (lf 79174032212100) (lf 981896874993221643) (lf 79174032212100) (lf 79174032212100)) (node (lf 3557187603) (lf 1053958868151468084) (lf 3557187603) (lf 3557187603)) (node (lf 12765570287405265141786) (lf 1130511271360757822) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293467)) (node (node (lf 1204243) (lf 14227767348) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 1053947873035321408) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 1044909887320227848) (lf 1908841) (lf 1908841)) (lf 3260747)) (node (node (lf 103914386186381) (lf 819740900799725596) (lf 103914386186381) (lf 103914386186381)) (node (lf 918844288368394372) (lf 1130525561388253192) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449960527) (lf 855760899712466956) (lf 7449960527) (lf 7449960527)) (lf 3473791)) (node (node (lf 88859811120685952419553286) (lf 1053968763756265512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 1130511268944838682) (lf 5302214727) (lf 5302214727)) (node (lf 25502318700) (lf 909811792090808346) (lf 25502318700) (lf 25502318700)) (lf 123151745089547))))))
set_option maxRecDepth 524288 in
private def p25699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c0c681ad03520f6c0b683d90c822f5c5e88bed17a62f3c5f38259011e03d420484730472205c76846418c0a180c12385f900c63b5477285390c82272a772c25f011e30e460f8cb1047203d42048ed08c8317f42fd85f90a7226f44eb89f50502176c15286c70c821b3c1728473047230fa76acc1317f2319c63180f504b202340828009881211cc004414789b60e42011c147004618143018246828f3c1477f8023046e17f402a8c6d011e094c0a380db031a06b40d48cc117e2309c765806301ea032433086370d323c3462c8ed51da23b5c196829906453b5610c8ee4828f3c346138f0500463c4c5c280f318da31640e580651e0e3bac0b68ecd181a015477f80930166094c04782370bfa3b54191832d04ee1ac465e862f07e20fa431686a1193a32cc1178041068a051c00b46698cd21a52789cf0500aa3bfc73f4f079e0a015477f8f0d18b208647834f11832e04ca787c26705893bae7758c269e1b3c14785c0551def07440f74eeb9dee03747758f0b17093bb6317866d02693bae6368ef704ce31640e58253011e17f476a8323065a3bb276ac21918da072c12982991dd63b52785cf0500aa3bfc03f4f098eca1a5277bcf0518da015477f86050c0217f4193833f1dee3c1e73f8b849e0b3c040114f038ece19e2780c6050c06092a77fc0230c0a180c12580f919793ba61f48cbc8ddf1d9437746ff8cf218ee3b3865e8013054433c867d0c6618ec32f86ff019200241de4023804631f276dc0f503760324767868a9d9b17f42fd8167812a059a742cecd02e2024c5d741f3867e0c8a011cc6d03e6008c0128069019a036c06e8eb5170a30346138ecd1ded07ce63681f30472310c11d8baf00aa024c1298ee90bfa17ec6138edb1dea2e1477b816d0162033c764816705320ac41578c0d17e2316408281cb1d093bde03080f51db6094c0478ef7035a06a40d28cc117e230347658efd820a3bee06486611df318dc33881349def094c04785fd06560c9c157832d18b2072c7764ef580aa3bce07b807e9de3069475a4ee983e631b404785fd01a2035c128826718b2072c11c823b18862ebc02a80b102da3ba4191832d184e3bb47724eef820e050a776c21901ea3b6c03281bb0d161a3c31786370cba1a5432880c903fa01f41c38caa9dd3034463681f30472310c11d8baf04ce31640e5825101c20a641588ee917e13bae03281fb0d2a18bc32680f31db63a1400180749dd301540f480311d6a30340cb81051d0a3b9603f8b849d0b019410c813303f619cc3a2869a8fcb04cc03a87e38cda19a63b2864c84571a343b3866883e731f411581f30bfa07ac621821318b21f8c157832a8fc707cc1338c59042607ac62146b587d20f52192c0971d0908b631e869c845716ec2d881ad0352115a0f9c5bb0b620c940f981ad08ad07ce2fc89bd0bfa26bc636822b045a23bc2ab84bb0fc61f943f385fb136a07cc18386b506460c9c14c80d104ce31640fd86990c6e198477280c901de03cc5d78b851dcf012c03f4ee59d960ee4311853d1dc71dec3b6873a8d6b0cb42fc89bd0bfa26bc3f48c6d04561f8c3f385fb136a07cc61380f5197a3b441fe8ecb07721ad46608cb3094a106c1ea43258bfa26bc3f487e50bf626d4302860103523b4c606814912c606140838325067e3b8615881429dbf1a74064863d0cc90c962fe832506453b4e2fe85fb1da507ce76d8c2683d707ac00f81f29dbb0ea475f4edb831a17f42fd818f032230345f88ed9812a3b4a76bc1cb03f53b561928bf09da7042c0b54ed184ee03243588ecf8eca197235ac5fd0bf603d413b86b10d6a18bc31d865d0d2203247658cc1094a129c0df816d1d9a059c6064ecd82da05bc0b88bcd175e014c0584ecb880a32aa764c5fd1d8f033c762c0d106553b0e03682671d8307441044ebf80d202123a5c44b02551916322874a9d7b0cfc1934ebb8baa187c75cce670bd53ade0288e768c971ddc32587698ed217fa75ac5fd0bf639ae04a816a8e4f17547354325856231f2191c32501c20c8a365c5190e4d192632486ca9d670b9436686cf0c96190435c87570d8e0a442f6821705493a9675286cc83af075c0ec85c48c8f191c3b04eb1829205da757c5d50c413ab63ac86bb8eda1aea35ec5ff095a1af43b54eab8dd20cc2754c1d5006d3a9e2ed86208dc7192c37183308d8b1de436246bd8eda1c92321c6bd0662190c3734ea58ef21ae2751c2931d0f17fc74386bc8bdf171c2f747538ea6169a386c75d0e193a8638d872b0da93a7e38487138ef21c4a74ec6430d920a9a17ac5fd05e93a6e3ae86bc9d3315a41e483f48e4f17ac213c4a90eb61d74393441d883a034c2134e978bb60c341524e95824e00c40f74e938eca1ac217bc5fd05fa0bda748c5fd05ed1b663b286d89d1f0c043094e8d8e8a19ca745c0d901be00da744c5ff0e663a1e3ae876e83ab074c0ea85c49d0b10441ec4e838bea11aa740c41501cd39fe034807e9cfb287c17e8ace9cf701a41d78082896712cc3094e7996f211cc5bf4e75812e0d4473a4e7780d203ec1d280809ceb0f9420583d09ce70c143094e718ef21da2737c5c70bda134c3ac87318eda1cc223fc49508fe100c30e4e6d876e11f2735c5ed1cd3187c733c7571ccb1de43bb4e638b8e175c2f74e6185020c2417143e18abe0f822f5c5c70bd5) (q (ReplayFast.packedGroup 6 0xac41954f3984d63b862fc8586976b04247784b8f976a3b845c5816f171d3b860ba817117652ed65da8bf302e62e423c8c5cd0f2132a603581a91dc130de2fc8584972b038c2c34a4387fa161a4b1cc1f03222f9a3c8c27d1e8d19060c68c13031e06445fc896d17ad18ee1188633819218ec351462f8eca1a8226fc0230fba019412c80090b7216c44b180f50c661e4426f809101921974317865709fa290c01c804b009e01447808c0f0c82084c5ca8c3707ba028a607cc0f1e762e6a521c633004601a403f808501f60ec465444df8c6601a43ee80090046180c2fd85f90b7216c427e8f5909be32bc04b83d907aa00841a88ef307f5137e03486030bfa17ec2fc80d301b2038c072807f06560c9c010804b009e01441658f0107f6148c1eb84df1e72290a7acc0090b6216e427e8069004617ec2fc80fb00fe021c00d80210096013c1d78f0109be290c79c840b07b11e462fd83fd0812101c6528ca3035a18de25884a48c67258c01187dd0c6e18cc2038b768c67008c3ee89630c6e03d4032825900122da404780c91eae197c31986a30f2209c42dc85b116ee138c27e8a428f23072c0478259046e3c04118853916f21ad45be4637843217e43c886370afe238a31bc21901ea019412c85f901921974330862f0c6e193434c807511c600142be81fc9eaf019412c80c90cc218dc34c85771da5258e3ee8023001217e42dc85b112c62d8410c84fd1836138c4ffc57313fd3d562fd85f907aa3cfc1ed8f53807602827a8c0651dae07fc2718c609e8b1d5434c4f43820a3c1a79ccf451871303e11f823b185d258e034896300fe03ec61049638c0a0074025804f009a3bc47808b91030e303c5da8bf302e608fc10989629dcf1a3c5dcc7550ca1269603282191e711f760118259001217f47738f511e8601ac0d482b106460cac19680d701ca31140a1896d17ee30440c78f490c0a17ec2fc8033020e0f645dc8185189e05bc29c87dd134a0324239865d18aa18bc252868b094e06fa7a1c0091ea23b9c5ea8f43032230427a8c08f18893b9e07480f316ce01a47734f4380122f5403180231e92096406486610c6e19c47a14f4f85323c1a7a1cf431e9b018c09a4f4b8a72313a7a4c40718993c1e0318f069dcf03cc0778b671dce2e5a7a1c0ff020a3d0a7a3c2911d4a0b9265cc7790d9932a62c78cb889bf137c2718ca89e8b08e46314f439de22fda7a0c0e306553cfe2fd85f9012e0f545d183e919453cf607a80f316c13cee11c8b949e7300f403a4f378ece196279ac2991dad3cce5fb84e3180539c62d385ff1ce21d3a798c64b0c413cbe2e3864b1d5d3cb6732872e9e5703e402a80b09e531d9c3514f0b9e161a62793c0651da5290e2fc857314853c960c7817101920284791c65d0eca195a790c093009602c278fc5fd0bf215cc5704f1d80d6020478dc605009601340c446b588161ad25e9c403080e327a31fc6f9019218fc333463d8d2a1a74317863d0c9a1bdc5e94f198c6e3c5e33080c89e2b032432e86610c5e18dc32686f317a72f4c03c4f1381920e2c3308f0d8eaa1bca769c1cb03f91ad604985fb0bf21ad20f9c6050c0217f42de85b1058a07ca5ecc347072125b604a8ed280130024011896d17b2316a782c0ff020a3bc45fc4bd9804600244b682670c0a18042fe808f067e0c8c1938299057606340d681a517b13bfe0828f069dcb01d400181329cf7013c73d4ed5809a01fa764c0970816039a4b6cf0104ce01b42fe85fb0bf20abc1918ec90656082419680d501c606340d681a5003e00d40e181d107b23b54031896d1dca3bfc11c823b17293b960318c391e0a3b924b6c605030e17ec5cd8c2f17f2304c6318c67047e05c4239896c9dab06a406a8ed517ad3bae78680c8982b1d5433849e18bf215cc4f04bd984b22f6460a8bfb00c6041407a81331dd63c363388f0b8eaa1982004cf0b00113c1e0648661187f18dc338813a8d6f18f435b4bd3800e0e2a4e5c08d011e2fe2004c2670c0a18042fe8009064e0cac157833e83eb1d9433640098012008c0c681ad035206940fa808f04be272c5e98bf5181e30fc07a84091dfb018c77e4ecf80c600fc0788c7780ea0324767864c9397008c133800903ea071c0d281a9035a063407186050c06091c0368239139631da775cbd918f2018c20480c898ef024c2fd85f917b231dc0318eff0d6a31ca618c26700da272e157820883eb099c0368209055e316a004c6050c06024c12380230bf617e400f8031006a3bc40fa8c31019e038c0c681ad016a02c41ec83db02da00240d489ca801300c477881c3003e1814301824700da023c12f8eeb00c63c14004467d8e8a19f2782c21f04723bfc03f8b789dff097c04785fb0bf2100c29c8a3504621a8c319865f019203d45f98473184500265fa8c0f187e30e408280f5001130c6133806d0bfa0cac1578ebd00fe30c410f8b6c9dd718143018267048e17f476a832b055e0aec5ec4ed580623bc401a85fb0bf2038c0d681a907b22f4c5e78be717da08e429c84731469272e76a8bd683eb18143018247004607d415782050c82272c40b8c5a9d7b181430085fd019e3af24e5c5f90aee27fa40bc5fd044e15f44ea46418bf226f42be89ba83eb00c47788035003e181430182670126091c0fa85fd0bf617e418383231d920cac19680b50162) (ReplayFast.packedGroup 6 0x63403085fb0bf217f40fc8be708e614e456c861505c22f4407880c90cbe1d9c35186fd04620f041e1834d8ace0d341a78e7083f33eac5e7808d031a038c06a80610bf617e41ec8be306820d442718bdf072e0e2c37987550cc203240788bd083e704ec7d585bd0b6217e42fe81ad03560b245ed8bcf17aa07cc5eb82df1f0a2fc454f81f90afa2a6a54fc13b03563e147d58bcf035a2f6c5eb82df153e16e42d885f90bfa13f45704a9f835604ec7c2857317e107ce09d81ab17aa1ac40d68bdb04c2038c07080610bf207cc0fe84db0b162fc42718be28d63072c5eb41f3835604ec5e880f11f562f3c0468bd5035a2f6c130818d00c21a7438f866501921a643aa86a501c603842fc8bd703960b7c11a857f1efd04ee0f986b102762a7a776c40718352ece0708586953f07cc54f8c230d6208647d58bf3011a063407180e10bf203cc7cd84091eae304a54fc1ad182d1d463b687510b4d04ee7d58bf3053e0984082818d00c204ec33987450d3608647d146b183e63042328c30d1f3d15e62fd85fd153e0c3c56341f39dda3be42bc813101c603842fc81f30b0e1f722bcc0f100c215e434787550ca219c4358821900e91ac60c68061000604d22bcc0f1031a01840dd816d176619b433987650e8a193435886630d36086403a80390002001401d818d01c6033c07080d50bf2095413b80c903fa08dc2bc80b10b0e2eba5d9c18d01e206ec0b68fb91f5601847db8bf5026a03fc0808bb300b2049a7dcc0f11f56018410a8fb30c9a19443b287550cda1acc7db825504ee08e45fc4fb7831a041409a4fb380c2085401f80749ddb06347768faf1dda3eac77c818d00c22fdc6248f7d0ce21d5436d8c4504ba3ec616f83129ddb04c42de85b105923be47768c490c0a180419d8aa31f0a15cc62c4f8581c603847704f5397721aca776cfab01e20634030829f17fa04147768f3b82da3e12776c29f1dd93be62fe832d1e760a641918fb1053e3be4776cc871ea63eac5fe810501e206340308fb300ee3bb43264fb3819e035401c803b00822e747d98c7e9f6b072c62e4f538726321c7a98c7f072e32027a9cfab17fa041404680f1031a038c0678061026a19b43b286570d163ed40de84a7083e0f6c1f88f5317393ed606780d502de05c45e08b9d00a63ece1f880b29df33eac2fe829906460a7c5fe810501e20634030816d1f663be40de4fb38c0a3eac0c385fd05320c8c14f8bfd020a063407180cf00c2129c09a866d0eca19347d9839319020e5c63f8c8707e2107a7d9c0f100c2086403e4fb1865a17f479d829906460c346244f3b81e23eac0c680611f622fdc0468f7d0ce61d143318f3b1eb2032279dcf3b18aa06b41978c489f6306347d7c0f1043209543f24fad84ca31b2617cec1185d3eae0d38fa992da3e9e2d885bb08ad3b0607080db1d813e961cb838a9f473b5c60947e580c23b9438f869d03f6004400287e49dcb018432a86751dc93e862048eca9e173c2c0ff4f9f8bf617f41858a969f3b018409c4f9b8b0e309a7ccc40517c53e5e20080c89f2b305433d46a78e3e1a9a7c9cf93181930e61ec8c389f270b7c6364f91820e32a27c7c33b05ad1be637086f89e473c8c0644f8d8cbe032237fc2df01921bfc0a74f8b9dce06ea618c1d118613df608281329ef70b7c1174e939efa0322493c5c71ef51b3e3b686ce919301840788191037604cc60a868e8f2323242fc89090bfa249c74986050c020cec10f83070f212fee3028601067d232674985f9043e3e3448446cd80b207ba2d5c6cd1d26181430085ab16be08645fd8bf7055e2ff419d88c88b5716ac5d98069009a01fc07d8c069def016477b48c98bf217f44644f818eb61b9a2d5cf8b0b563e047c6c5f90bfa249c499830b0f2116ae7c08e931f162fec16b85ab043e2d7a464c927061624ca2d5c1170b5617e42dd80691f1a2324226846700a202127c6c0690c0a062478d8ef29f1717e44844f818bf224242fc85fd124e3e2c3c883071f013e2e74985f903c2256a464c94d023a23227c4c39717fd17b62f68f878bfe1d643b6876a9f0b06ec77ccef90d1d3e0e00e804b031605a27bec7450cc51b367be86cd0bf20c3c48c4ed5819e036c76a4f818c0a180419d4f7f8b0e2fc2323c6470e1d1b363668f7d8bf217f449346cd8bf21b3448c4f7b8baa17b2759c031003a07ba59ac77b0e2b1db438a46cd85023a4c2fc8eb31ef6173417286cd0dae1de437686b90f060a440f08b451d4e17ec2fc8b350922118459e4f7b9d6617e45488f7b1d4e3df43bd4f7b8bf617e4541849108c22a22759c5db1d26171c7598f7b0bda1d647bec76d0d9e3d9a7bdc5f90a2a2a32759c5c705023aca371c6e30d991d6e3ae875a9ef319940644f7797fa25b45ed470b8eda1c2a7bac5cd04fa0a4a749c5f911c51a863508e9304ed2a8e2fc85fd154528762fc85fd142a0c2c50e4aa3959a0c3c2fc830b15453dce11a86a50eaa1a647b8ced31edf136c2c14f6d84fa0a427b5cc830806323a4b6c1a312d93da604a85fb0bfa04240be81689ecf0a0418782e49ecb17e41358f63881e161a3bbc7790eee3aba7b0cbf90a72301273cce7916bd3d7e0a5849718113d7620a85869eb7103c0734f5984a609546224f47882a1292782c06318ce3c140cf813a972b2e541954f3b880a3132158c5fd0352))) (q (ReplayFast.packedGroup 6 0x103c03085f917493df66398efe9e2b03cc1ff89cc9dff08a465a4c7985763df476f422998f208a4134825101ca035c239819b011a17ec2fc8f1507aa0f941ec83411d7a03cc03085f90b06136c7b08eff18993d8603084051e32312e03086f30d320e2c1cb8c4b039608640fe4ebd833602340308eed18c2311462f80eb0076101410c8ebc9e2b09a412880e500c2318c62780f31dff08640e585f90b06136c24a834e98f308a4134825101ca035c23985fb0bf232bc1ec83511ede31e275ec3971dfe032263cc19b011a314c6518c97043203cc20283970c7d2e967b7834e845317e47b182288cb32e94125863584762d32114c5f91eaa11cc657413b82920534114813b0cb209ac31a8c888cb32fb403885fd0c6a3224195832705320cb44648c22827705240a5808d00c23c5432c825104d62d4c62e813b01d600ec11d8f23013d31ce2078ee08cb317e47aa8f1508e608a40a6814900e217f476f8c8304d60cac1938299065a232460f4229845218d4644826b056231e231ac2df18cd08a678a8229190209ac7b042299e2a11cc0a681490296023403085fb0bf2101475e8c73081e3d945a98c8301d600ec04b83d507b20f6c1a080a10cb619643aa87670c6a197c00b8229019131ce2398f150bf6180c2fc8c73012e104c1ea83d906a20fec04c8f6104d62d4a7b0c5f908e631cc7aac4130b0d31ce641826b18e53c9613585869d7b01ac0388c63012e104c62e826b05623af40734c73856231ca78ac2df18c20b7c2028473011a01842fd85f91e2a103c6318c131dda025c1ea80f100760f6c7928f4384a2161a78ac4730bf6180c2fc8c63012e104c1ea83d906a20fec04c8eec9dff19845dc80789df32eac35a8cb496a732246438b9d08e62d4a776cc671736319423986b518c501c6079807096ab2fc4647810505be0552333c66701912a7e16f853908e611d41dd8233046a0efc5aa8617153d3b7e5f6847317cd3b2e60c8c5d04be323a760c44b08d53a161ed83d498fb018409a4c3f8f2230e67b08c0c985f14e41e14c1984ba3eb25efc48f1f4d2f6e14c8208930b05c44c24a9f839e07342b38e708777097416f8013002a05541dd823480e3038c07085f90b0e01c24e6c225073218fe0308f148af718fc1c740718af601c40048c17139a01c400486150af63eac4e5818d00c2181430085f90bfa309c77680c90cc22fcc609833b0eaa0b7c56686f30a722a7a4e6c57b139a309a5e9c389072e32724e6c0611f5601c42bd80090c2a305c4e5818d139a304c29c8eed019219843aa86f3153d2f3e1a083511f120e2254fceed01c6035403085fb0bf215f460f83d918360d041a8838b072e30624e6c9cb0b56273460949e19e862f5a4e6c18d05be273435187670cbe3bb406449cd8bf217f4119826f13ad15ee03880e301c2035430285fb0c02180c2fc858700120cec30a89cd0af60cbc13a8c8f18ba31c44f0803503a20f641238c830a7226f24f0c0711f562ff44e5818d01c2036c030820905320acc6408bdb080e3bfa2bdc07101c617e4070858700121804302833b139a18547d586030bfa27842bd8c0d18da2d3412381d100e23eac7c98c0d031a038406d8061041231f414c82b306262fc436d8105187d15ee7d580711396063407180e101b6035403085fb0bf215ec768821f153e08246178aa3006a074429c8c38953f3eac4e5818d00c215ec06486630e8a1b7432e87650d1617ec2fc8299062615cc2d58af5029206ea4f0cfab00e2272c0c6806117fa323c2bd80c9153e3b424e6c0e30bf203842c3827304e227344f08c8e939b09c413985fd139a09c413980e30bf203842c38fab13c23e4a54fc21f0cc230cc54f87551d822f6c33882991ef92e8e5e98cab07fe32ca5cfc65d01912d4e35a8c82969b0cbc16f8a10953f30cc63882b31d811856129825718b901c607180e10bf2161c038434d93962fe40e5834e83f31014601413b880a3202038c13b035201c40f9c1f304c6099462441f398b20984647407183f204ec0d481f300e231646138c8f198231b47d58c0d011a06340308ecb0192197c3b386a30cf2038c06780d50bf617e416f81cb045e08dc742814f02a6000c2398cb307aa0f6c79282e1975e1ad465e407183f204ec0d481f31f5601c462a8c891812319c16f82e1080e3292170cc6703963eac604808d031a038c06a80610bf617e4064865f0cc21d9c3aa86a30de608d429c8cb107b232941a0835109c63e9464c4071881207e47d5818d01c6035403085fb0bf201c43c889cb1ec203241ec86611e66300c1a083510eaa2ffc3798fa480e301c409d81a90c363172038c40903f20634030808d019219843aa86990de6197c3b386fd0d4619743b28657027606a407180d50bf617e417083d507b20f6c1a0834d06a21ad430a86b100e22e8c0b88f548d6302346258b97008205c40504071811a01842718ed3071601c41cb8f25173d18560308c11183630641e0c4e31f490d3609d81a90c36321a170c08d081217ec2fc85fd0c3631247da8b53190611cc29c8ad904620f041e182e10c2a0d320fcc13b035207cc7d585fb0bf217f407880eb17e6305c6118c271722308435a8c13183e0b7c29c847315b104ee09d81f917ad0d3e76f81fc83f304ec07180e10bf23dfc09d8bd504b607cc5f68f990d623eac5e7808d169a) (q (ReplayFast.packedGroup 6 0x17e479283418962321a119c5fb00e212944c28341068e08cc570c5fb0bf227fe04b83d8930b101c2fd8071094a01841c884e316a5259e09d8535017204ec20a8c8f081a16e42d885f9190e002462984fd09c608644ff48658aee3c7a358c539153514d62068ca2817303cc05c42e1995e32f429c85b90b6217e42fe86b118a502e629a82df01720b8409d8411028a181430185fd1e7e026411d824b1836061c0b8896685c3219409d80b9082214d416f85f9080e0b84570862d812e17ec2fc841107b20d441a08033005201c425284b104ba0234038806118a6325c0e5821900820e5c03c864d0eca18b434a80171dae041414c814317d50b8604b85fb0bf204ec20883d906a201c425283d5028a18142fe8c9d1dd20b8465e83970832309c0c3898490cb17ec09d80710172104425280970bf20f641a8834107aa0f6c29a825d0332023403080c90cba19843b287550cae1bcc4328c9300823cfc11d80a290cb01841c483970962325a05cc13b0172073c64f813b0a6a02e40e782df07720c1c30286010bf217f460d833b077f0cbc56641cf8bf601c41fe84a507fe08ca05cc53504ba066404680610192197c3b386790d461bf40e783bf0172327a1dfc1cf02760efc6558865169717e4570486582760efc29a825d011a06642fc8c4d039632ac272c5830983018426d8bd28783066404683c0877f105465541cf8a6a0974046819900c2032432f87670dfa1a8c33c813b00e217ec26080b9039e1294119c4b1195d073e29a825d011a066403080c90cbe1d9c33c86a30dfa130405c813b081a32ba05cc2df04ba066404685f90bfa11d41dd8539077e08d4432823307b6159c00881c7039e073411b8617029e05b404e8e7116962d3c02a80b8898304ec2fc84c109ca32cc20a8ae089cb04ec03885fb1d7a03941348c7f0949130629a825d011a066403080c90cc21d5434c865f0ece1a8c16f813b091e312c62781cb043208d41178ed30ab6130429e84e50e771cec3b6877b0c39312e29a825d011a066403080c90cc21d54379865f0ece1a8c33c8307027617e41dd8c4b1d0a09b47b783909d7b14d412e808d0332018406486610eaa1bcc32f87670d4619e409d83bb1d0b01c403085fb0bf2312c252839109b6162c63fc4b11979312e20684151979264604b85fb0bf210441ec835100e212941ea8307028a18143008c6118be0e5c63286b508322e6c0c38c13067605c419789908a6b04ec62580710bf614d2625c40d18c9311e1978c1a96a712c46294ae184d2161a54fc2190fcb0a7c3f249d787fe318a29ac4a5096231921e0c10504530a7c783413b827608a41e08ca5153e2d4c5708c890a6a33044eb825f080e023403081cb09c62f4e10c834e95c32d4c046819915c12d4e0758ef895c3330412f85f90bf63294203809700c2032432e87650cae32d435a840b0d4a2eaa54fc22918cd0f0611483c101e2308a358c4fd09c62b821e0c13b0452330465884030782322463385390d62275e0048c548d6304ec1148cc118ce02340a285f90bfa08647ab8f5f13ad14d60c78c22878304ec1148cc108060234030819904ca032432f87670cf21a8c37e8a9f18cd0ac629a8e70845304ec11482b107822f4c35880eb00122d4a358c2b1027608a41e08bd3191e097c04b8fa10336023403085fb0bf2032432e87650cae002464386b116a51a9611d86a497a7066c0468c470c363e8412e8061019219743b28657012e17ec2fc82e1197a1ac611d840b0d4b3a1463c43c181e604ec11482b10d622f4c64780970bf617e407283d906a20d041288fa10336023403080c90cc21d5437983c10d4a3d8427187dc878304ec6478061190231241e08c7e97a7025c2fd85f901ca0f641a8834104a23e840cd808d00c22f4c0648c4781d6186c1704bd38c3619843aa86f31f4201845e98caa8d6303cc158813b1d7a323c12f85f90bf608a404b8fa10336023403080c90cba19843b287550cae1a643528eed0d6a39d420583d507b20f6c1a08c4b09c61ac460847dd8fba311a352cc8f0d4a3132776c25f00e201842fe8c53190e072c271832b0532080275ec13b04520ac40cd808d05be186c75e80eb05c13af662c81cb04ba17e42fd80971f420184064865d0cbe1d943b3864d0d4608bc7b9823b06a22ebc1f583d6856301c42d885fd0b763bfc1588c5d04ce0cac15d8456991f008c64742b19dfe04ec7d0819b011a01846368c4518ba098c75e8eed1e320ac275ec13b18da31141318229012e17ec2fc80e507b20d4475e42b18ce201c42fe832b05323c145eb82b118b53dce0308c591956327410c8041072e01e2776c0eb1dd93bfe09d861b18d931e601d80a2845311cc09d8fa103360234659822918c63bfc641826718f2326277fc13b08e63b82114c13b08e632cc631825f1f42066c04680610452032463cc0f1183d08a609d84731966318c12f819b00e201842fe86610eaa19c434c8ee119060cac14c822918f2313a770c61b1965326662786a584323d5a114c06104323b5a09dc08d00c217ec2fc813b04523bfc04b841307b232946338351193201041cb8cb50d6a2eac0758ee104a209a462a823b03960864117807917721a92770c4131dc13bfe114813b011a01842fc8cb11dfe103c7be825104d209ac62a8c8918ce03cc0e5821903323dfc1dc8f729eff) (ReplayFast.packedGroup 6 0x23c77d41f38dfa2d2c3ee857f12da26443ee857f012a25b403880f30bf617f40b580ff04ae01840f98c4517aa313c04781350ce61d14331858b019107ce37e85f90b0617ec03887dd0afe02544b680f30bfa05ac07f825700c2136c10c89cd1da6023c0e5869d09821c7c33a81f30b1716f42d882c901721e4430286010772162a4e7c7e517c527363f28bd690b711bc73847dd8dfa2d2c3ee896d132203cc12b885b189e2a7c5f34991833a064c5e8485b868e0ffc04882570bf617f404a807102d603fc4b680610192197432f86610eca1d9c3aa864d0c6219c434c885710b604d45ea485b8bf617f404a807102d6042407f896d00c2072c00b803d1762086414f8ed690af17ec2fe809500e205ac0848bbd134a31123eec6fd017230145a580b900e217ec3ee84a50962301a3eec0b917ee08645fc81cb07fe024412b80f300c217e409d8ba48dfb10547d480b90d4b103c6034665811e3c1a328cbd71192304a316c0b9187d07ce0f98be68aff02e460144e5833a2fc45f383418a722f5a0f9c29f0265073e377864c827706740d08bed12da302205cc0f3017204ec0e781f3004600247a4821909c907ce0e7813b07fa3ce20e7c13b017218142fd86010bf217f40f981cf06820b7c56c857f0676309c2bcc32f158d0d0609d81cf1f42323c64484070681073e09d81cf04d217e452141cf839e32040e781f3017218142fd86010bfa0b7c19d8c47158d073e2bc81f302760ff403885fb080a073c31b8c88839f04ec20283ff01720b7c328862d039d194630285fb0c0617f465886b504962eac11d8a128af307cc6438ca302760ff45a583ff080a32bc3168cb48a6b19442bc41f382763174630840513ae2644633413b817204ec0f9802300121f74272c5fb0bf215cc4fa41f38bf204ec13580710bfa0cac0f9825309ca3d8c14c808d18a60aec5f58105032e3c1a272c1f304a601c409d85fd04d60cac14c808d00c217e410c8ed70d3a1c7c33280c90336312c2c341f382763d94632413b8172023403089cf0c2a032432f87670cf21a8c0f9813b0d4a320429a8615139e02342fd85f90bfa0b7c56c885b02aa054c2728011020605b41178237047608e479f8c2f10ad1a9609d81f3139e023403086150192197c3b386fd0cba1d9432b80b90bf617e44e68c87191e306c64180970d6a102c3528b9c939b04ec0f989cf011a018430a80c90cc21d54379865f0ece1a8c33c80b90bf617e42fe82df15b2216c0aa815300260044081816d045e08dc11d823909ca215c2bec57d0721215e5e68baf1886016459c44e58bfa17ec2fc8ad90ae632f209dcc5b027631744e786150172181430084e50b17194419d857889cb023414c82b313c107ce4e7808d00c204ec30a80c90cbe1d9c35186790bf209a40f984e5190e103c2c584db09da32044e68c8c89cb09a405c808d0bf617f416f885b02aa054c008810302da08bc11b823b047231cc5e38ba9187a2d2c02c80d3016107ce13485f918ca103c2c584db09da31844e68c6a8277273c0468061027607cc064865f0cc21d9c3aa86790d461a6427289d5190202e429a81f3139e02342fd85f90bfa0b7c56c8155002208bc11d8f3f10ae3d2c62c4857939e023405c82df02aa03fc2fe85fb10ae01c403082191dae3b4c14c857702862d524eacc6109cb273c0468061027607cc06486610eaa1a6432f87670d4619e432e87650c9a02e427289d515ae0b7c6248c8f0432138c7694ad78b6216e427e80b9011a17ec2fc85fd15b2216c0aa815315ae0044081816d0afa08bc5e68f73046e08ec02d8baf167303e405849d58b6204ec2dc84fd017217ec2fc89d5167231224eacc45017204ec2d885b909fa273c046806103e6032433087550d3208642fd85fd18da3d44271830f15ad13962d885b909fa17ec2fc8c5313aa32f209dc9cf011a17e409d8c7f169e094c62f84e5193a3122272c08d00c2032432f87670d4619e463f80b90bf617f416f885b02aa054c008816d045e08dc11d8239185617e42724c5f939e02345a78253027631fc2fc8c9d18a52d3e4e7813b18c1273e0cc818f182d04ee09d89cf04a602e404680610bf617f4064865f0ece19e43518b4f18920b7c42d815502a600440b6822f046e08ec11c8c2b972e3cac6154b4f8cc21d5434c840f00c217e410c8f70939f02e42fd85fd18a6273c643413b8172023403085fb0bf231942078b4f18ba06640648c970cbe0e4c1cb876718be19e437e8e750276161c63180d1077a0f6c21049cf8432273a3eec2190fb932760e584e4992f02342fc8c4504323dbc4b34c9383e6096401149cf85be273a29ac5351926320430d8ca4992732ac63fc40f1945312e20a840f196930be29c8c9e98370d1c6174bd39e1603225a9c25b1dad2ce64ea8c8e868317ec1fe807106812756271857316711bc637887670df90f5604b83d492cf0184064865d0eca193403c8005069d04ee0cc80b9011a004c1a3815505be318a05cc0f3017217ec09d807112ce0d0625284b1194508ce79c8c8e817304ec2fd807112ce129405c8233169600241a049858192197433087650eaa19343798077000e0e22119c967017204ec04680610b7216c42fe8985191e13f4203823304b21bcc3aa86610192063c0a58c1109c608644ea4b4f8bf23d0a4c2c13b0bf601c44b384a50172)))) (q (q (ReplayFast.packedGroup 6 0x19412a80c90cc21d5434c8c5d02a6095403285f904ea3dc20a9cc5d00122dbc07d825500ca18142fd86030bf217f45638af5044e28647688247043639ec646407182a618142de85b10c020cec03882331966307c1978ee1196206ac1648573154508ce03881530b5606ac2de85b105921804302833b04ae17e42fe826d1822304c6138bd1053e08ca136c5350332023419780f515460ee41a080630192198c3a286dd04da14e41e08c4484db066462c8c6d053e3ec20dfc5fb0bf217f45638acd08e614e4660407182a601c460f832f19661804302833b0bf217f463182df0ae62b32038c6010c0a0cec0a9826d0b560efc03481bf012603dc073840d00e231920dfc1530c02181419d86030bfa092c0c382dd07b216ac30086050676095c2fd82db081a129425381be85bb1814301824b0bf617e42fe8c6d16a2304c5cd832f02e2264c4b48983132e11d42ad82dd0c2e0ac21dfc0090bf217f45c28b6916c214e416f83be82a717e40a980e317650f666088635172d054e0a98c6305be00245bc86050bf6180419d8c1f065e08bc07b804b0afe1054252806907b115fe2fd85fd158e00245bc8069196212441ec8ac8845f318c30286030bfa19620a9c153081e17ec31b85aa837f01940cc808d0c0a180c2fc85fd0496061c0df82df039615fc3208b91047603bc50a822f077218ca320c64105be15fc30185f90bfa0cbc5a68acd181e0edc0278ac51cee0fe2320c0090bfa2d8431a8b56837f066404685fb0bf22e6c609817101de0cbc0df899713261a441dc8e928c5b198c06445ab8c02181419d84e50aea15e630286030bfa092c0c3857905be15fc2398c230c6a2eaa2bfc5fb0bfa2b1c509832f04762e422bcc5fb1736304c6338171065e11cc4c944e5801217ec2fe8b6916c239e416f857882a7054c62282df004601a430285fb0c0217f419d82db182203dc025832f158e11cc2728c5481030e4c0404575809601a47794153804601a412b85fb05b603dc025815309cb105425283d988be02020a9c0f700ca06640468c6505be072c260865f0ece19e4351822f046e3c841ec816d02a6053c0828ede8983308465a80f51f2d0f6602580f70126180c79080b51e3a0ea41fa42db8c02181419d85bd0b62180c1fb818707b2114c16482da87b31814301824b0bf618042fe84b718ca0b7c65a847313122b4456a8ac7142602740db8b9085c3186c65e42db8c060fdc63282df05b62fac14f8c5285b717ec2fc85fd15362a5c1db8a9284670b7c35841f3881a039a0b5c027003e01fa09dcf23014504d630c82db10b502e661c85aa80e30b7c1708ca280472df4004c13b0046002409a4023826a01c42fd85f90bfa04ec04b802302d600cc1ec80e508220c9c195832d053208ca011c0b917f202e45fb8219027604d43c885b90b6207cc01184fd1e66205c4dd8f010d6a301a0f9c1350bf209ac7aa413b83e625b409a84c1004604ec05c87910c8214e44b144c1826a01c42fc85fd04d60c9c195832d05323d74119c5fb0bfa0254038816b01fe3b340b6896d027608cc464819f184508ce5e8819517d907ce05c81350bf218b413586a50b0d04ee09a813b01e607cc004c695001107ce09d809700e217ec2fc85fd046605ac01983d901ca0ff42098c9303e508ce09d8135017201845fb8c03043209542608023080e138c1a6413b826a04ec03885fd04ce0cac1578bfb064d04ee0798f59027604d405c8791046615d4011423382760ff479c8134827704ec047809118c504ee05c8791026a04ec0f9826b00460184064865d0eca193442b8539193107ce2fd85fd012a01c40b580ff1d9a05b44b6813500c20c9c195832d0532194404780c90cba19843b287550d1619c40dd813317a104ee09a8307017230145fb813b07fa100c119413b843202e46028091026a01c403085fd019219843168bf90eaa09ac34c8f35065504d605c807100c217ec2fc85fd02762ff47bb809512da05ac079803301fe07cc64183d907fa104c205841118ba3b2c644808f033e04d406441f3817204ec7bb8bfd0bf617f404a807102d603fc012803101e61e4404881f31892317430a8539191e09a42bf84e5033e32242c5c4151695139603084e5019115fe1ff8c8089cb018433087550ce22f6c09941f3817204ec7bb81f30322305a0f9c13b01723ddc5fe85fb0bfa0254038816b02122f0407989a50c9a1d9433680ff18f904ee05c81f30afe185434a813b0bf217ec04b80b900e216c42fe85bb09ca19cc60144e58bf217ec04b80710b6217f42dd869d0b16139209ac0610cc21d54338813517d5139605c806109c91a7605c806112da13964e58c0d01e6101c06486610eaa1bcc2728bcf15c11a562098b4a8aff02e42bf813b8276114c4c8457f84ae02e42bf8c03189a03cc4b68219139d15fe0f985f90bf6025c03885b10bfa16ec2bf867392da162e0b5803307b2104422b457f84ae130405c8061181a2fdc799840701e608642728ae106a22ffc1cb89670c7a00340fe44e58172102c60344c18bf202e4038806108262b8401983511d6a2ffc6018bf717f201041cb80f3043201e432687650d2a3dc20f9c1f301721e44316896d01e6139460c862d0bf617f404a807102d603fc4b68ba301721e4403084c10122032433087550ce231f41a0c34117e113060308c6317ce) (q (ReplayFast.packedGroup 6 0x8e40e383408e07196c37ecc151e991bee2ff869306610d4e1aa83530b891bce03a87e30afd1bb613583288dd701d432681f51e991b86325861c8dbf19cc25446dd8cc618ca163c5e705910b0616085b7058d0d0612983408277022c09d434f80ca0d3a36bc06517a51b260488f148c7b019c31e46c383223b3a35ac08f1ef50f0613083c08d63016474a41478322051a357c19118f91aae0c88fae8d53022c63c407980c201e203ac06100e901ee030807a80ef018403b407d80c201f226ac5c909a9135e2e484d6829f02340a741fb80ca07ea051c08b014508c6047823082a302340a84155811a05521c6c06707190e2e033838a813f022c04f438980ce0e221c8c06707210e3e033838e8403019410041fd80ca07f20ffc06503fd04de03181368273018c09c413380c604ca1dec0910779028604580a0852b173414a42938b9a0a4a14bc5cd052d11162e584448887172c22142918b9a0a4211ac08f04690f0e04883c28883172c22044d98b921362268c5c909a1134e2e484d28d4b1d743a946a38eba1b22350c75d0e6518c63b686308d3b1db438146998eda1aa2341c76d0d0519ae3aa866a8d2b1d945cf46938dda1baa348c6ed0dad1a2637686c28d0f1bb435746798dda1a22339c72b0e5119c6395871a8cdb1cac38746638e561c1a330c72b0d0d197e3a6873e8cbb1d3438246598e9a1bea328c74d0e69169e3bc85a68c831de439c46398dc21c8231bc7450d2117de3b385f68c6b1d9c34945ff8eea17fa319c7730bfd18c63b585fe8c2f1dc42ff46158ede17fa2d3c74f0b4d005e31c80168bef18c400b433781e2018419b45ab85be066412e83128b1701945a9457f820a018c788426d831e09b22bec5cd1ed90f4604b83d0816b024c05a420980da08221e9c09707a50f5e04b83d68a9717e42a5421180da0842106c06d0419082e036820a841f01b410742f38bfa0bca244c5fb0911153e2fc854e891717ec245448d8bf61232243c5fb090d050e0358142810f01a404340b3812602ca058c093016102de04980b6889b1744226454d8bf215322a8c5f90aa115262fc8548810701a404145798b9e17da17cc5fd05f10bc62fe82f082cb02540b24163812a058a0b4c09502d114ee07d8e7a8a6b00245bc453380122dda272c00916e513060048b6688eb00245b043d980122d721dfc00916b50eee0048b5e877300245c1434d84d63d6a1a0c6a104610cf60ea81f0866f3e2c03a42e1846e07a216ec06b1ddd09b6046810302de053a117c4c9006d089e1f8842083f31d3435541ed81e626920dfc56d048d054e12b80f5065e09da09ac4a5086a1232042c71f0dbd020619e860b066d01fe04580ef047e011404f407180e2002404280710012020430a86010c0a0cec038807f012225b40048f3d16ba2d84031819d065e04d45ad810102a6069c5bf84011df5054e004896d16ba018c79d8ecc826b00245b48b490c0a17ec30185fd1ed204245ab824b1d6a08ec50e8a19034e2844299853b026a2dfa042c07f16dd02065bc807f82a60214034860500fe3bcc067808082a7042476a8eb4828f040409940c980660e0a05cc00916d9021602680950c0a17ec2fe8f828103062c766407180e2020460280b918060ffc1a389cb17fa2fcc0c98c0300ce2fe412e80f5019219843aa86f3065e1804302833b04d201b404281d1028e082a042c26917f218143018bf5048e08e44d88c37044213b4605408180e201b400486050c0617e40408b6f190631740428c8f0a72054c07d81bf01060134027804b1e36091c6078b8f12e106fe647800916de0ebc11341538102321a042c5f904d23d8c64340818c02181419d8071001217e42fe808116f2307c631822f065e0b7c02580f7159a15fc2c585731965020603886010c0a0cec16e8081010a06fc16f815303da0b7416f815300da3bca0f6c6050c06092c16f80fb00da16e42d88083075e13d40f688650c0a180c12585fd184e303c5a641ed83a207b20dfc6010c0a0cec30a8c6d01f601b463081bf009609b20dfc4031396066460980f500ce032433087550de60d1c19786050bf2061c5cd81710afa265a042c0710c02181419d82dd0102319416f8153037e01b403f85fb019e034c252845f010906fe63282e105be308c19781be810301c42fc82691ec602020a9c5fb0c0617e42fe804d00963c6c0288b8f07f226244c683b7130d020603882690c02181419d82dd033218544e585f91696034c20a857918ca054c02584c10cbe19843b387550cf21a8c37983bb0b0a054c03684db010207e41c58ca285bb13942c583be84db0eb404141f987fe328a0a9c067194501c60388c0517fa095c5f9815301722ff45fb81f907fe300a0fcc0f50326019404880c90cc21d5437984150bf2160c26d8bd91805054e0388bfd17ee095c5f980f5032630240fc8c0702a602e403285f9081e160c26d834c82a700245af80fb0426086c5fa8e7b181501c60388c83011a305c0c781531ed6305c07a8c4900ca0954064865f0ece1a8c647826d18b90b6e2ed8e7084db09540048b6f00d2072c29c8231047208ec6198ef51739089e2c78c8c82a731c4624822702a508ce034804f0105089e20a86010c0a0cec2fc8bb30bf616f42d884a508c2114c16482d482a7305c0c786010c0a0cec0468c89080211cc643840f01ea) (ReplayFast.packedGroup 6 0x330635d82908cd702843358120995f005400289ba988f19343778388987300a400c8380934b17841658c388f4f0d0c4d2476589f21d9427d479d80d233e2391c025003204aa36fc6df0f72176439146df8dbe1f0c28f845d188d1b7e6578cc10dbe177c61c46df8f3a1ee43d3830d0dbe3a9a660c0dd01b601b403582c10bc20b1461c8285064d1c8e25487231cca32f62bb861c995f17cc65746df8dbe1e02657c78f0f3632f43d382cb0f3a09ec2ed8caf1d4e1dec3be86bb0d460a4410982a4995f0c1c1878caf0f3d32f613a878e996b0064013856d03e12dfe1828b7e99671aec1494cb188ba0e02657c2fb067532966cd822519a5300e6018f74993f01b40348c9f194a32ae70c821d1a11329603680691947085c1118d18993f01b40348c9d9a7638f410a8e2a993301b40348d11043e385a64bc34f192700541c84c478f561ee43df8c470f61323e00c802703dd311e6238af4991b037c0668424991339fc00f82088627064c1894c8784aa0d3a31ec63d03f931ce13181fc8097012c6394c8380a23b72240c4811cd532060eb820898ff0bfc3094c7d88e605521acc43706b2171263cc19d02651ca60cb810502de1ca2639c0f7010531b630b865f0a7931ae32f871897070bec5c14c65920a2314630c11d1291317e2fe82fb0c2531762178c5b8bce1712625c563189531663148e8e98ab013475f4c5386ce313e25d84d0980b16742cf8c04989b10d422b4c4b86ca144c2684c498aaa124462485a10b3a1cec29e4c49892215545c28476988f1574287836716b931161e483f888ef124423b43e18dba0f82621c3050ada02bc12540c9803a03223b7c0970edd303e2e68c0e987f202428888a4987b177461cc6270af130de30a8c339d360a42617c23f1ae530ae04b854d01b2035c04b8770984f035c01682089847399430f4c218cda110260fcd911b1605c46a54c1b86e6109260cc2930d121d8c2f74c178126006c0168bfc8d7f194435f47c18a1a1f02609c27b0525304608b81888e4f171c187872682f705ec2ff4c0f9d0e15f241dc7590d7615f2401c83b03ba078c401483b90761fb2605c5c71815303625d84d298173e1c28d85ea9077077c41d4c098a22134a603c42b08853016221829318071a2438844e789ce17125ffc6170c8a164a5fec1ef04992fee32f86d297f3185c32884d0939b0ffc4e64bf7803600b40f74bf5948614fa153c5d7054d2fce74e877c97e3157c31942a7854e17bc324876297db10941fb4beb84fa3a8a5f3c49108f12f8e04b809517b710d42464bd982ea05bc6b34ad595aa18525b0cb6108812f563f1813297a707441054bd196d20c1405943c387fe0d1c1c886f10785100e201834709c60e425e7c4e3071d2f362ec861e96fb15745be47778eee1d5a5e3c42b08f12f0625d84d6977b02547484997932e0e225d9c5510ad20f425d8c05902552ebe3398632975704040828d4097531b941984ba580c63bea5d1c05d03dd2e7e02e8036973b13142f285c4972f034c06885869723094c0e3823904612e3e0c88eeb02712e1633887810e32197c2b9853d0b361872373ce9b0dcd2e0e18a828505e12dfe057818a96fb12e42694b798ce61e025bbc6270c2504be0848162825304bc00e812896e715743b44b6f8cbe15025b6c0f9084505ee33c817a870b173430b437b86f600841c24b6981f202d25b3c27b0d120a425b0c66d0c652d7e2ab89d696bb1c2c39884d10b4211022a0c5550a812d6e218844c96af0c2c1734b558abe18525a9c55f14292d462f38456969f179c1614b4d84f60c341534b4b8c2e197c2a145418ae615025a4c3c9090d2ce6320870095eb1c942544ad982be122223dc49108f52b5e046809113aa10ac38b8ad58e1a110a568c5d50bdd2b363ac85ee958b157c1f14aa382be2a7e21a848895370bf43094a979f020cc2549c11d02f5290e32f8616943b19c423e42e98ed209f465c82e8943309f41744a158122022c1f149d78122023c4eb4a138eb61cf2508cf870bdd27d6046808b02f306dc0bc49e18eb617ba4ebc4bb0a850bae140830f05d52756215847c8def1974342400d80ca1bdc786822d1e2e00340fe49cf80ae02ca4e6c347073226ee1c581cf00f10c4e12b832f062526c612b832f1ef2021418949a580820e5c1c58997839e01da4c8c4a1086a121a4c6c1a30216058a4c4c56d07f11cae06980d10e561d962618586813f027c3b281bc9307068c0a14971833a0a7c0994969886a126c243496782c6059c089848692c70eb404348c9807e01e2117c4cb045d219626685c48dff023c12e86fe90b70b64195485780d606a407348178356050a3eec5690a9d1e4600e8e7e8ef30c9c19482ff0eeb0a1474843198632039a3a9c1ad0ea51dce0de8637002d1dc62c485870edf130c2a7476d86860e223b5c56b04990d360d4806b06991d9e0de80a10ecb3cdc346475d86a60e023aac4150e551d4e1358e808cd719ac32d474f898613e23a6c44b07011d1601a81ee8e7f07540f747398bea14aa19ac3350c251cd665c87688e1f1c3c32647338d3e1be41c6472b84d61622394cf4d1f2a05420f4c02703d11c86067832a8cd301e4334858a85bb15ac123424983520b72122c2490c22091238fc55d0c611c6e32d8bb900e91c3e0fa86ae8e0f03e41f880b48e0b15ac1254341811e))) (q (ReplayFast.packedGroup 6 0xe4c0358d2919d6040467e81911e9a305434783211a7203d4253806900d633ac0c88b750a6606f40a3817507ce333a190c0690726323469c40a182ea0282136c08f039617da050c0ed0141051e034806b19d60644080806d1a2a037406d805f073a06f4347868d182a3c0c0a38971053234c4199832105b20bb41368cf6873b01a40ba8ccf01b603340348025003205b40b78e35016106060ba8766808f010c076866a80130e4c06f80cd008e1094004403b885e1132004c00900d234ac01d8009030201a469c829d9a6a34ea0c0c29d091e01ac00487b5008e0e4c2fa8e8308921d2a023c00900760a740348047030233f40348cfb00d233441ca844519fd060602380090f39011e1ce800900760a741c98069032a011c05c8b6b19ae34a46938405068634ac20084fb199606041f344fb80d2017c04580ed0cce096c68f440180d234a420280df01ba1be41c884db09c616246974047873a002401d829d00d21eb43918d33008e336a1f3c4b517a2184a023c0690a660e4c69c84b5008e333c5e88613030338940c0404780d234e425a8533032a0e4c076804707ce1e1430943e781be0334034805f08420f6c1f38d371a46100427d472388b21c8a5e8c0df019a0fcc2104723807600241c980690e4633641ca8ce108c214aa5acc06d12cf178c27c47b580d233723d6c069004a00642e8812b16b11e1673c87ad0e450e76004806d00d2337c66a4009853a123c1c9806d00120e741cd842d1c5e36743c28e3a8f5b119470c4787853e1aaa3c2c5f500d6009400c812b089214a42f1845689f7096c27d442d84321e3a051c23f01450e7601d800900da38cc1ce821d0f1d0e7601d80091c92395c1ce85f50cb21f243af892680131e141cc8397053a00ec1c980df019a00243c38c99084a10142164787853a0e4c01d839707321e14004840501be033421684251b5a00ec1cb839901be03341c9829d080a1e14004842d084a3964222c48f0f0e259a216c19f094e118422c87c90f62249c3ac870b088a10b42158f4d0f3f126431c86768f0f01ac2f1845708921c8a004c00901be0334036806b004a00646e88bdd1bb6361c6e58ddd0bea1f242128927094e12d43ac8dc30d7603c40ca81270f3605b47ba81bd0f3e1a3c17f8bb90c263ecc65a8dc88f0b0e5c01d83930f0a037c06684211b591e1614e848f0f6a0e5c01d839300d61eb472585f519be11ac22484570bc6259a131c05f01e21e143e4878704c5259e2fa8c388f5b037c06687ac8f6b0e641cb803b0726037c0668db11cb21eb666f841e8e97115c2f382d28077009400c874b054600ec3da83930f5a0e643ca80df019a366a3d6c06901be03346dc403b807636646da47958bea1ff22d9c06b030716fc2d98456826715dc1868bcc80771ed414e83930cae366403485331b6e367c25a861301b6033401480250032364c01d8bd106fa354423281830f5a38643c58163013a0bf43ca403b80d2336c0358d8901e2067c0368d9d094e123c06d805f07b60f941f88db31aa20244200803b026636346c5896702da1d9a6c5c06919b603c40358d8900da367402f82d905da36ac14f89b0826703c409947b58f6a3b0439147b59d7a0e4c01480191d820df41f2829d01be03346d3842512d236bc3da84731b153b0675e839301be033422c84249d7b36646d44e9d8b8616dc22b46478c8e1102099c10502653a562f58e939d5a0a4a747c695174a1934001807484c7098c75d4e8583960d3a712c02500323892740c6bf09b11c6e079803b0e36028a73dc25b1e4d367e06f80cd1b3d39e60128019024d39de3bb89269c6b33dc714c2fd02c506060668019030138961828126990f084c6434db7805200642e883809b3f0fbc21044fb847604ea14ec29d19be13ea6ccc44b0e45337e22c872298730e4c29447fd872614aa27dc4fb0f710a7614e8db5053a36dc2588656830736346c9818319be354214ec29d09f60e4c61c8c8d0ffa323c6cc47fd80da367c10a87fc98730e4c14e8397187136be06f80db019a0094735816505fe089c0c5413382e204ca61cc4591c4a30e46d74e2588b212c461c8dac99bf05c43c5429d80d20a7466f4db9884a3372151c39308b230e214ec069053a12c466e429d80d23892131c4e304c63c5c786839100260d2c1a48f0705460a742f585a70ead13ee03484a709f636e4712c65719b936e625384fb0726037c06680691b72109469c4d35872a34d26f5c7c9124e144c3df4db989f60e4c06f80cd084a36e268dc2131a3536e603483930dbe3b0469a83950a5634ea6b5c483094913ee1c986df00da13ec7608d6b1bd60e5c6468db91c69386618182d69bd7037c066806d084a38e46dcc2150f1d35ae27d8393004e35ac1cb86cd01be03342128e289ad713ec1c986df1d82037c0668d6b09f6009c3664d6b884a38923f2c2610fc913ee1c980df019a35ac27d83991b3710946dc43bd877a0e4227dc39301be03346cd44f789f616cc27b4d9b884a36d26b5c3930dbe14aa64cce4d0cb70e5c7254657872632320fbc219193106060c080b08267022c01d80a10cb6195c5dc8c150d2a01d40fb81328cd705d43354d659aca37ac0b98d6a9acb05d40b78d649acf175430e4d19853e09845c746f18ada02bc1fd43bd8de20ef2684c1971df91e1e02f829f04c21e1c5c74cd38eb2) (q (ReplayFast.packedGroup 6 0x398a4f2c5410ae6197c3bf861e93af2a5c73149978b8e172c54049858aee2f324c1c1db052d20c6286878a8ffb018c5c747f7823a230a3f3c00910611f0e2ae85d518151ee62a0855514851ed63ac85ea8f63284c2a0479d8b921e723a5c50f0e9505de0db81768f3b155c3ce47ad88861694149479d89762d2a0bdc5cb023a05ea3cac5d514211e2e7c389268f0b06dc1a246ff83321bfa021c0ed008518f62ae863c896b155c25a40a3808a028a136c06504d91d9e1cc8d348ec315cc624475f833631f23a5c55718a51cf62e88c5c8e4715545c2470f880e2f3a35ac25d0d691c0e0988bde83db069c0f64227834e089a37ec55717811aa62808b7c8d1f0c347534535835a1bb2260c10b130503ae07586a881bf17ec2fe8169006617e40b380e313fe069403840298bfa17e406e802501b63ad44e5806b00d20f641dd81050a6600a42fd80df13fe14d41ff806d098209540cb80711e7a3d3c1954447834e111a346c3d507a610c41a8844c8cd7168423e4647811a023c50c43e387c6191c2a98a150cba17342a986168cb3078c120465783a20822323c6470b9a154c44185691142290c048808f0a81191e2a986570c8e15ac2b6888713ae12ec39e86a10c7a1fda32bc553011e022c0f182410d0e17342ff46478aa6204c2b4882513ae12ec39e86a10fce18f60f08c0887c70f8c419856d0c790f8e41c85530122022c1f187010c82275c420856b0c7b202c13887ea8c731d6c49345f1930a000400789968b67074410645858b8213e22c1cbb30a95142e1a1838c82a708e40a94507995e18f227dc415098f06b425244b586d22f02224c50f089112ce28785070a322d0a24cc5770ae62c32242c4850a0a146c4f3448593d61424587448188922c2c28d89e48893147428c89fc888f044c240444588621222216c1a7025d10062e28353073f131c01b429d8baa3ae430e426386560ca417d8e9083ef044c2428e6a83db10446b541e9821632a20bfc5e309e903362c180e50b0902867ca8154813f158c268405f89c631ca004c00900d60334050805f0726027c1cc8c8d0e72378a04fc069019a01ac004865719dd002606680a100be00240bf839f073212c41c9806b013e07a40ca87391bc907a603581e8813f0e640358393013e07a639c8dc4813f0e641cb839300d6027c0f487391bb907a603581f70e72357a04fc0f1007a129c035806d02ea06f404f868f046e2ee403a81e90432087c6e3417f80d603340348cef00be033403580a10732378c2fa80cd00be0e6403587fd1bc50336050805f053a0e5c1cc8263019a1e5472c40cd8726037c066842500120a7402f8399072e098c050839300da12c4200819102fe07b471b417f894e002414e805f07320e5c0808405073a116433b84610f6218e43e4817f0931100639c8e12853b098c050805f00120e4c1cf8401053a11aa200c11700750a761c980690bea323414e439f873e11843e4439f8a32249c3af865908b21ec41cf83670f7d098e050879504c50a8e215844084c70a8c22e80a1054617c4131835d00d61ec423087b90dbe123c22b842908821c2c39284ae85470e4c01480190702098c22c87b91bd61d8433984ae84c70d7400481010726037c0668019004e064415184a7080211ac3e48deb0ebe3d3432c8e8d0ca6098c3df8513073e00f4078807503de306c64f4263854610046f587610ce61d7c32c87c90b8e129c1c9846b088e06441ae805f01be0334036806b083e12a424784050b66115c5ac85e70f86142c1cf82631c7910061c98029003232c2151c2a30f71060630e8e670bdd010e021818086fb07146434345975e12ba113c48302c905fe493842b0c8d02860bf80691a5601a40bf806d1a22017c0508d270686089c33b865709621004696422780d205fc004806b19ce040467c81911e99028611383db001201a40bf839303ee332c021806b19ce040467c81910e060282113c39301be03340148019068907de06f80cd044d05fe0bf80730f1d05fe004803d02fe01d464781f682ff0df40bf800900d619340fa8e0d1baa0f9e0c8824382023d320bfc3931b6e037c0668d9f084a194c31b80690172002403584a7096a12c430982431b82375c0ca81bd02ea05bc6ae817f1b79090e004864d03ea04041218e0f073b067c7a64243848600221bec64d03ea017c1cb800900d6374408086af1c110d1620f845906f90c8672a839b1cb5051e1cd8c9080bf051c02f806d085a3812176c55d0bfd017e02f8147001201b40358e391bbe07b608081ec8487040438741ed8e1e07b20bfc0db019a009400c817f1c5202c202fc0dd01b601ac02f8191031e064c6e98dbf1bb2090c19982ed064d090e02f819100d606546f08be1001201a429981170726195c259824317a2062c3c5405f8726037c0668425028e002402f868f177201b403581ed1b9a040437e41e9803207a202fc4a7028e002407880db004a06f40e0816d02ea017c6b2816304860bb41978d7e848700240a3805f02ea35f41c982431b3e36041cd87391b05090e5d080690a6612d4309405f82de05b406d80cd004a006405983f107d2017c121896902c9090e0348533072630041f3405f819a05b400c80b102de03c401e80db00da01ac02f802504860bf40b18dff1be637e46fe8df51b7e0d147d9810104da193a0a3c0690012) (ReplayFast.packedGroup 6 0x291229fc5731b0e3b8c29f472f87da2cbc3978b2905fe1dd43118b248eeb0fb454082ff02be28c40f1872f197a1dd455949dd8b8205fa31ec63d137d271e5488c7d1581270e2b285c9150a3a1c67549b78aca17243b48c5d0c8208e46da494d8bae2b32397c5650aae28ba37ecb4b0df90fb61f6872f167a28e42ad894d17062adc54385cd04f6185474d8d3113ed25361f6872f15f209cc51c474798461d1a397c3ed0e5e2a244a68b83157228ec0f1856504f6172461b494d87da1cbc57d827314751cbe6d884bb0b920fb44db8b8308ba270c5028a33141a28ac2ed827b0856169c397894c9387240c0f185570b9218546478c330a1e09ec2318aa6936f0fb44e18a050976155c2e489b693870fb413985c914c2323c28889dc936f185c328894d8c7a26da26bc2ff1abd0fb626b895b09ae25345c186270b9e36cc1f6845d138e1734318877b05fe254c24889d91b0e2ac2489c31705e9135e4a68b830c4e173c1f684d7122636cc2e48b830c2a3a6c53749138aae172417f86150c46337c619827b1225135e1f685c9129a2e0c31385cf05fe135c5418d7d14a236cc2ed8f31060e270c22e8a7e93871da43898c9117cd135e2ab83ed0b920bfc22e86170ca2188c5018a7909ae077c4e144d78976155c26b836708c629a21f6c94d0c4e173c17f815f154610d462f84a1091a3a441468bdd07da061a66fc1e119bd36ce2a98c7e938f281c13889c697bb36cc1e94aff89220bc47488307028a3cc4576c59d08f127662b989b4929b36c451f894d13b2285e13988ee93b30bfc57f8af10ae626d422e8aea936b172c50b46238b9218c43b4877b0e26188a4a6c9b513b2172417f8a3f0c621da43bd87130c46124451f86310ef61a3c3b4871308ba25345f38145163a0a1448c4623892215cc3118bdd0c3926d62e48a3f1b622bb45018a350976185c328863d13692f3630a8d370e1a2f32576c27313b324cc6d882ff147e24b44ec85c90ae6285e24886310ed21dec389862317ce0c1c64849d993b2117457649d988ba285c28889d8947f155451f4db786ba135a608c1e3182136d625d853e9b630bfc0af8db1154610d4250848d1d220f4c1468db38042061422e812a9b63057c17f8be3154610d4247848d0dbe0f147488d5d0156061a6c6c1df119d2f1e1b3850f085632c2373c6e705252c7617f8e90955336345e34a6f91e231f448c4a219552288458e8a6e9b5f0d9c64f4dad876e0da45bb81451d21285e5758a5f142e17246474dab8b92317225ac5cb1d1212d26d3c185030e014c0954d9f9cd217ba6cec43706b5366e2e387949b3310441ea4d9388160f526c6c7170e1a0a8a6c5c057031136262b98bce9b0f15cc2ed861c9b07176c2b986e097db10441e9414f84f634da00bc14f0cfa005a213c4270bdd2f9e2158be696672ccc2158b288f57024c04b80cb01b22fb2004c0090f5536066ae82f09aff0ca417a4d7d89222a0a6b5c5c70c611e2e2e3878a9acb025417a4d5f82b63a426aec28b051a00da69bc5cd1d452fae1ea8beb08ad302e60583f8845703e421241bd86b600da090c121045606f269ac7690e2639b2699c35107a530662ea8c1897bb16741838c9108f1289e2aa8a26885310a42d28bdc9a6307741484d2f876e185c3b4865f1cca0bc41838d289307045c4c14cdd8ed21c4c248847b08ee05142ce8cdd1e612f765ee844c9a5b051423e4d298ae614f42cd861e9823173430a86171d3607e414a824101323042693c1dd18e52a362eb8a8c9a3f28fc51d8b3d03c6143468ac5d519fd34461a883d6947f15842ae8a3e99ff249c73787590b46330267ec4911e612c760f18b1c99f706dc2554cf783c607844db4ceb946e31f455a4ce783c632f2670c1e303c226fa508c5c71421337e0f189b49967045c65945ed8b8e17b266ec30705e9336e2e082f099a7185474d86a1052a334c26b4cd980b60dfa66ac1dd13ed334e1ae8117089933463308eaa999710c402e8059089932f62e68b1c996b0a1417c4cb1989e30866108736995f3a246274c7f8bfa31fa64fc42b16c12b3613d8751159932660ef8e6e976706dc5d94c91828a0bd2647c1e318b932362d485ad09e9321e2ea8a8c96c3172c5b04c7d83c631ce13d829096cf0bec50a4b1d96ce17fa513cb1d0aca158c5134b1d947e159c58e4c6d823a1eb237dc1b70df5301618686fa8f5b30143d64bb3861a2eca546c5cd142127265468515139131ae17881a502c9317625d85571d12134a629c4bb0aae31b2624c5e30b892a6e2fe8a9a9873102c2124c1b836e255a605c9ff08160fea4f0c6d10baa2782604c301142930062e385c9151d2fae071814297c3069419348318aba20c25efc033004204aa5eec11705252f462e786250c252f3e2ed830d0c3d2e3e2e68bea969719b439b477d9eea3ab4493466b8cd6165c2cc854318d611f2335c76916961c4c33546398a0a2e3c31c877c8f5b17bc3ac86bb0e161eb25e6c5a508852f0666989269767190c6094baf8aaa2d2a5d0c7490b252e3e2ec8cbc970b0d5c01985cf0bfa177c22b8359050a050a5bec4390b892dde21589d51d3e11025b5c5bf08ad2d6621c813f16a12c3e08e88b8961b16fc09f8114961704fc54bc4390229290e2488e76943300840f74a158b9e2dda509ca191d4a15f23bbc7770bdd279e13d811d1d26))))) (q (q (q (ReplayFast.packedGroup 6 0x265e6178e1c907f025c41f494d86160b9218cc15d063123b621a8c5a826b04d42454841834a39aa014c029030e062c04a882302122ed402d8071107f0d4401b4823806a00c42fd8e6b1de2038c3a8cae100e10d5e1ab83d08c87190c14844718d9e1d4423882e48eeb17344cb474b84ce082a397c5db16991c3618583308e0f10f40ae870717da1232383c48709120f4c0ae8e8a8dfb056424444b58bca03742e2441b883612d231ec03d00ed15be0c88ba481bb0a1c2b7406b80da0374035462380ae1c1a2f8c2ad0b8915be14480368a7f09a410544d78baa367a0c0c5d5030112fe16b80b8896b2b3c1878aa4858f13ec25281ab058d0ba62e682e8893f0a3c1a9449d80ce17c2237c05b0255106e186830b153905060a08b50882f20ec49343f58212061a160c30b130901ae03580db064e0b021f9c0a5030d0c6621e8488862f0c5c18c43ed8ad617e462c436b860a029412542f39d020a4216dc15f091902d605a8459002d0ac62878a70816b28f41f6836b0eea0a142d782790b92005c17f85fd056215bc3098629016a0fcc25f842b193e0da45908aad09760b6a05ac0170c520a142e182ff02be2b64246849f093a0f4c0c38d7f0042034405a42b18eea0a1413c80170c460bcc1f9845f0562106c59d42b18eea005c311845f056214fa1f9c7750b922cbc5598b2509760b6c2b985c90c62314c3bd846f1b0d0bce00b86230eea0a142d785c905fe17f425a84bf0856327c319835d06ce19b43388443022e06140c5814508f2275424783b507e618241fa841914460bcc139841687e7184c1f984b6897f2bdc1398a36896b1dd45188a8119ce2aca1f6c5c9002e0fb426b86230c7a12d45908b3b06d20a8c3868a270c2912d631e83ed09ae0bfc39784b51b5a28a458283670dfa12fa25ac63d07da135c00b8623144e12d2397c45f002d1bf60ef89ec896b28dc25a8b168c7b0fb426b8017144e2cbc58a8623164a172417f8d2e8c47126c55144d7802e0bfc2fe856f17a10fb61b583ed12c1106e6d78b1087db0fb45068775002e12ec20d84d70832188c158c42b0562288c4fb89ea8c472e0c29f44d7802e18a450684d705fe12dc247845f1b4e2e0c0a289550b9210ac23c87170e1a0a8c1b38aab0d4a29c220dc0170eea2e0c20d453f956a15cc29f841916121d2c287855b8e622e8229fc629096e123c22f8d8716121dec398874a883728c4559857308361064583850f136d106e25d8629096e123c22f853f1b0e2c1c3bd850f0e6208e460643ed8eea005c50683ed08362cec64f836708be2c4225fc6fd0545106e25d87750b92106c50586170ca218f220dca0d07da1dd400b827308be105e57b8bc715c90fb6577827513e50dae230801685e717245b0836714410ac61b3850f1961046e20d841701cd005e00b8957002e256c08d80171b36156c477411b802e0fb45208a8f0b9a156c08d85c304f20a1455f82b1166e12446c142b1802e0fb415882ff02be2b644e3848d09421dec65986228237005c1f68a41151e17342ad82ff141a276459b4017802e1cbc54483ed11d9005e179872f0236005c1428279147e17242ff86890522078c53c40178236005c39782f30b860fb43ba89c31489046e39785c907da2a445288a08802f0bcc14282b10e5e17542e4816d05b220fc5018a53146a20944118a2f141e10ac248894d0bde12f425f87590eae1c2c38a8e650546110c5f38eaf06d6046c00b483f85e60ac439785d504f217240b682d9108220fc5048a7f0aca280c5418d7d0856272449387590eae1c2c38a875116ba39942218be7097a12fc1b58eaf0206005e0cc80168e5f27e43974a2b9b322faa501ca2b05e527e62ab87948e5f0ac417982790b860fb43978ce10976155c2e48cd28e5f0fb44854623889a06241f5868c85e70fb417986230e5e23b668f8b408e5f0bcc476872f085e155c4e18622936b178c2e2839f898a0e7a397c62305e61cbc51d81e30aca0ac42ea8cff0a2a27e2397c62314660ac2311c2f315120bcc50286230baa1cbc4e248f186e21132311c2f307da2a2a179c2ff136a280c5378623092223c42ea85c90aca078c79886150c660c1c74d867105e60a440a28a8d8b4a11e253cca8d141d1cbe25d85570e5d29be48486238aae280c17f8622947b172441847778baa1dda501c9b5141a280c51e8a538aca1e562e48794940717245018a518aca1e5251eca351467155c64349c38b92078c4e18614936b26d41f6877505fe17244ecc6330ce22bfa4e1c6a11d360a5c14881170b4636dc22649b587da0bfc748815f12a91cbe28a8c9885630fb417f872f167e29045968b450ab6172c4e185c304f20a1455f85db0c621dec4e38b370856337415889b4938f2afc5a28ad9091e361a4e1c72f07da2cfc5968b451482156c17f8a0d13b22cda397c3ed0eea1cbc51e8a8b1386078c1428cbd1575270e4e183ed0e5e2a2c5a084bb0eea17245068b330c2a1a945c18aba93870fb43978a3d04e62bf2352c27b0bb61a92397c3ed11e628cc1f6872f0eea17242ff868914a209e414289c7138617243b4871317ce051421582ff097639c466e89b50bb614e46088a5294a30fb43978775146617243b48713163a05145f38954896b12d40f18a8494672834515c15f05fe0a346d34a0d82be2c724fbc5730a2226da3bac5650aae) (q (ReplayFast.packedGroup 6 0x14ec6aa480587ca2b32034c3ff1aa6355404b806890070f946a741a1834206646ab84831a811fd66a1818f098235023f6c087075e3552275c4e30686101c1c844e789d6139a3f4c175183d1f063e08aa1061e2b2a3e0c30d06162a620ddc0f103751e8e06e8b4e8f2723ac458811d11cd04b6029812c8ecb015c2e887648edf016c096476586a22cb237fc1e1115d1b9e2e782d7177d177646788db023a22ba2dac2d7169d0e2600983888b0b2724487455991be23540db88ae8a2f129409a80e688d304440b1409d960e11a4112809c88e703ec504446984422c1a211c01f006a0e021eec5591a690ef60db8eb0864310bc624423d823a34da10bc3b71bd9006e3e0801a826b17ec06c80d5012e025409a41f38ad61dba0f8c56d1ce504c613e86e6820b13fc1cc83208037006c112879281970a145de409b8b6e1612016cd45099e353a00dc02d0196006c73f402d813604c406b80d509fe04140f888a910c2269419388750616035c00d802d041620140f78d13042e34120f8c105013604c45b684ff09c207c4281880901ae035401689a5064e082c3f8823d1a2507c606b80d5005a229442f89a5064e21cc185820b1a25041604d813116da035c00d802d012a0a1417b81f1020a13840f9881f1006082c68041f396da138400d802d03e204c428180d7005a082c3f687e903c63402082c01b005a025414282f703e2035c44f883d1042078c1058805013b086c680409b82622db404d84e1077a22a204dc0d701b2162406b802d0422025c68b83ff0126332404a8cf51a1e019c06a81f31a3a1374453854d0aa215ac2b485c1104222141318105013a026c37f8d12877b138444f846310f2145c4024105812a33d406a802b020a050c67241f39a1e14e468e413181ae035404a81f3026216dc2f28262826311a41ee83bd026213fc2118b6b09e9108e27f847303e6035c0168b11084511ce06c80d70ec911a60f98097012a13fc24685b50b7e170c27a84f908472df406c80d7012e13fc3b886090af230fa1dec3bd17c60f765b680d901aa00bc00d84a50bba116422f84b107021d9c43d43bd877a13fc0f980d50056050c06c80d70bca0aec3b243bd89b62db404b809519c633c46768473080a0d1c1de8cf1012e33b404a8ce308e633bc1ee8ba111310f7604b8ced0126331c06c80cb005e006c1ed83dd19d20dfc234842283e707cc61f45dd81b2035423084a483e713fc0f985dd01b2035c613876483e7025465a84ff134a07cc3d1823d803600b40f78095061621cc41787f503c22f9a0f9c01b005a07bc0498ccd1a42341411e81f3044234125f3ccf305be340a5eec09505fa0bd25e3c2fb05e92e8604b809509152df606b80d5012a0abc1314b6d8126006c01681ef1a0e09140498ccf1a4608f411087e896bb00cc21d8abb891a2aec2434b4b814e0bf45a1c56d04992c2628a8b0896830bf46c04a878aaa2842528c30b14a21c32502ccc10b46135209bc101026d27164e28a8703be28123a2c05d0e8a0e0259fccf719aa28e259ec5a305212cee2e7852a8f87233c3e18904966f0714599c25503f92cbe0e7807a965b0fac1c149cf87e2273a594c557195d2c9648581e312b92c865908b250a1a2382592cb210b9e2392590c5110b9e146c4ae4b1d8b9e140258bc4c30a952c560f08416885b123421684868f6b2d743da4b11856e0822584c1e11a290d5e21a8356960f2c1c68d8d0a960f086410f8e1a960b094c3164027806a00b4013801f05fe3602577cad9043e2bba576c5fb0c25192e2488d66824304040c881208c3f1d441a880708a130c3c14082e28a0b105479244bd8b96173447f417582ea14142844361847e005400386971e6e18d405181e70aba12f41b08bf882eb05d4284453d8aaa187c32f853d1a52165c325461f8efe185c2ca861e9403280471182131c612806110821b1c2d27f62488e650e262bb430e49fb8b9618c23a7c5870e9e1622284cd6902de358a282c1731bd11406282850913fa140450045058a36143428289fa8a1314442848b4295b300fc56c4aff844a01f2505c21914152bee1818186946f064451b4aef9ea609da572c4e90b892b6610f8074959f0d1c1ff838a959b102c6994ac182c62ad600e8ab4957f0a041724abb834e058a55cc08f011a35821a0cd450682352255ac03306fd127e01a8033093d258e07d89629567013c0f7404d809a04aa555c00d07160d3e0078015069d2a9e1a88bec954b10242544a9187921232547c05d03e1131626284f8951317e42b48a14930b2b6c1878ab6879f0f3c24346a9930a3cb43544a8387d22db2540c5db17e63a9a0f9c093048a1fa2034c0fb00d206b40f94a5194a21b9253fc4c314510f862af83e094f309f460c4a6f861228ea2a4c3b50a9129463678a3b84fa0b9251bc0f103763b9c03b4a35828a3d9a519c3971cb128c617e82f0945f336c514c56b0a9526260578988944f155c6274a2385fa0b72051c0ef014528862b48c44941f173460048238bfa208a506c0651a3126c60c989b094171a6c3298075000a07f2504c04d01051b9e373870c94071244753405180a23afa4fcc093012e0fe24fbc095012e12324f9c13f058927b62da85b7022913ce27985c493b30c0c0c549c9861624324c8c487091a26440d380e6938f126c54f49c384fa25324dbc5e316f9) (ReplayFast.packedGroup 6 0x6660858d4101fe06ac0ec867d033210542098d571aa61d7c16f8d488333076433e81ab031a042c6a0813d1a8e043c0868b8b1712079c26d84e71aa2356410d8d490332004c07f803303960b7c4108e7b02aa0ffc34b846d1aa63ca44ff852d0469079e2c481aa83b306ac0858d4103320234009813d1a8e01940c6862d0056009400583fd01ce1a6c6aa80fb198a08642c484db1cf635220c6c0250056002c074818d01cd06ae012802b0016356c0d580e901ce355420681d88357356c0858d41033204f46a38065011a004c5c381ab13923de478b822d1e1a354427184eb0e1e0e446a78393002a0d2c1a4820105420a6c0288d4b0b4e33143ab83990bd635642fa895e8357178c6ad810b1a82066409e8d4700ca0234087810d002603fc0198b8b171217142618d4903960b7c0d582350a72354c4e4862d0cfa0554236832503b3186c6ab41ab811a004c79489c91f1904f641e813c83532e245c581391ab6101c26d808d0bc617142748d5907321fd431f417f9aaa03ec662839915fd04f601882088027004c12880310412004c09e8d5b04ca05fa09ec13d031b103c6aa413d80260944012802b0062002c0738d4904ba353410581e7113104e627884f281c3216c3af4003832203fc0018bab10f20cda06dc21900f501f634f8f090df219341c5800700f501d607d808680e701046a7400b80163552009c8751a8d002e03e8d59002633146a1800b1a8e063410d825501ea01d41c983a51aa2353c270834315561ccc0394075802601d4662407d802633141d78075819e021a009cd51002635340d28d41011a350c07881ad1aae06a469f800b1a8e101443a8d088027350c07880131ab2063407180cf065e01d40e084a70756109203ac0751a7e350c07881a31a8202340d58d570016351c1308065031a1a2c54c869480eb002c6a3829f031a04e40058d470cea08b410c800b1a8e0a7c2c58d488027004c0788d42802701d40058d47043a06346a884e107322aac1308d4d00261f8c03e40758016351c10e807481ab0f942104075817a01d454c8d5680eb002c6a3818d035606b469f87e51a9901ce063800b1a8e138420281ff1aae06ac0d68d3f053e3532016c0f51a85004e0c681a9034a01cc69f400f81e62b62005c00b001e331441e8012801f00b40058d4301e206a46a6800f01c201d432a86b701aa08240e88d4902a6351206ac83d001500b600580e101b603545c58b89007e01046a28d4f03a2082c10485e5057204f4439400b8016354400982991a8600b46ad8d3f01ea1ff40bfc82f1a99002e69f800b1a8500b6007802d019e007c73f86ea82d735246a28245047226ba005ccc5001e03c40058d5b005a07446a28d49007e01d4326865503ea1adc0b581531a9905ae0c6816a80e72eac7a6400b998a03c4007818d13921b0c005800100061bd2005c00f0d8603c40c6807300ea002c5ea407380c2003c0c680f10d861bcc63b8d4104ca06946a64013819e0384644400f80e6004c007407381c208240e88d45041e01cc27682211ab105ae7a681a5175501ce0708209003e033c007808303b205fc1074013802601cc06787ec80e708146ac822115663512009c0cf01c205ac105400f81c233140078bd3041e351410a8d3f1a960abc009400f844635646628061031a038426d84ed09de356c6a88407001e34fc0d481a31a9a35046a18265011a03c43d38f8d1a9e3ca403982090386352413886b480e7036c06a8b8b1712081410a82b9027a21cc6a2400f844635642768d5b1aa2101c662800f198a03844d940139162350a007cd511ab6136c0c68299027219dc37c838f072201cc00780130deb229c7834223998a03841118d451a96195c15982af115100b6070820b09da35646a882090532136c0c680cf005a33141cc8aa11aae101441e8d3f0dea0e3a550c1ab035a22a669f88a91a8500b66ac8e7f1906013c01688e08dd733140c681d11a8a00fc4758aa11a9a06a40d28d431a7e2eac07886ea9543350c6a48cc503a223ac6a2803f01e201d432a86b702a52a662028d508d870a646a4825f011e038410481d11a8a076400f820f0ae2033c361808302ff35541d7817e8d87331436189c9880e35424d9c65711d522c666288b111d7087c6a247fd84ca101c40f87fc916322a46ac8cc501e203840e88bd31aa2136c2768d5b080e1e9c5d18d4e915333140788d4d031a0384112825705323b9404283131a920b7c6a88d411152069c6ab4257998a3534197825701e2217e32b8d4510be2bba454c0f1031a0e64202849d04ba3522453c25f1a91229614c82088deb229437a457b89b60e4c6a880670af5229674681388c5f091411c821f13650aee19786950d163de4042829905660c4c2d58d3f05b2350478381bb01fe21e20c9c191032634fc15d8d4c83cf079c66280fb1aa9079e0e381db1aa213b46ac84db01d2034c01f8399044601e44e6864d0c9e354c317863504722e440f3852d005a0d446aa83e507a5227e0ca8d429133352c6188d44910b12c46aa487b85b221e60b6816290eb096c6a44215842a352c1598d4690e70d4c5cf486180da2e2c5c48ad900ea351401c81d1008200dc1a98d4e90bf08e46a44069880a01a46ab483d8566352a417c2af1a9520860478e84903f023c6a448098b1e356229dc21b042608646ac8d45198a))) (q (ReplayFast.packedGroup 6 0x136c203802d00723314030801300162e2c5c4821f1a8a352c5d18d4f072e0e2c78680731e2e067469f40a180da002c6aa8ec91aa635446aa806d001602846ab840d01ce006c03140a19aaa01b40318039198a002c00d80e7081e356c26e8259113e1b22042c421084a15b462c40778746035203ac1d7041501a61cc85068073258c6aa400384ba023c0c980f1053201b403080130016000c10f8d4b1a8a0aec0e88075007201dc0428d4f00ba01a201cc06d002600e40208d4f00d320fc0344075865e193403a86d905b20c4a042c3971aa101d6009800b0c9a194c36c86370b5606ec43c8d408007064c14c802d0026002c4178d4d065e021403a8d4b05660ad41558d3f10c2000c5ea40859a9a352404a8d41196a0b7c3f8407583260a64016801305b20a1418986db010a2ee47728861057e34fa039c14308a211542f840639ab2352c1d58738804b350c66280631a8e01cc6a6802509620a646a1832f198a031403a8d411f3a19d404285ab1a9100966a6832f198a009405e80c710bd01ce6a18cc500c6351c258807300eb07b40344073801600945d58d4100e60b64417832a80c7009405e80c5018e002c35587870532353429a832b065a0b640318bab1a8201cc25381c10eaa18dc26d8a0a80e7031427d846d01421aba031c01300c601a66a983ff1aa1018e4ec8226804b09a41358d470f0e3532009c00b0056009401980731a7e35440348d4100260ff4203840507fe356c6ab8d531aaa120c1e881ed1a86046c20c826904d6351c6a680750f0e3312009cd4300c6207c0708d57021601cc69f801301fe15ba031c0631a8e354407d802d021a356c2718d490a7639ec6aa869f0df2100c2758d531cea353a086c0631a8e01cc69f801301fe09ac6a68d49033a0a7c33240fb80c6351c0708d5700d235040398d3f002603fc2418d53012200b407d8d5b04d635340ce822881f701a46a080e11aae120c6a9846d00c6351c6a884e3078614e46a440639a8603ec0868d49011e004c01680731a7e018c1338d4d033a3c5c60a80ff003a1abc662857b1d7d043607d802d00e634fc1338d4d033a3524047810e81f703846ab810b00e634fc012802b001635542068d4301ce064407d8cc501c2355c0348d411aa201cc69f801301fe2e9424e8091072e354c6a784831ce9042e012802b001603a4073840d1aa903860398d3f033e004c07f802d103e2e92006c00d069e0e42034c10d1a9a00ac07080250016042c6a38073028a354469f8033003a05540348cc51a861aac14c813c82ab04346a6802b01c200940058073028a00cc00e815505320cac6ae8a9682ab02340398d3f032e00b40bf413d86563574131410d81c200b40858d4700e634fc1e080731a7e0094015800b07fa039c6aa80fb198a1e1c6a140e1805a04346ad810b1a8e01cc69f81971aa2004c07f800b04d635346a4829f05be03840c68155080a11b46ab8d5509623d1a086c02d1aa2101c0858d4709c601cc69f8197011a018c0098f790cce08b437c853b0331042e0168145027a042c018810d0319042e6a880730062101c6ad82690216084209ec031027a099c4178208827b00b426d8d4d027a356427484ed02d635446ad8407031b01cc69f808d032e05fe07f80131e0d05ae6a88d5b080e01cc69f8197011a018c00980ff006600c414c802d04123e3433380e51a923c0c37c82df02aa11b42c189ff1aa60d1c1c8413d828a35440398d3f004a00ac00584ff02d609a40c6813d07fa039c6aa817f01f6350c32681f50afe0a6412b413d80e6051427f816b04d2063469f8197011a018c009862d1d1a04f42bf416b93da277427a85bf022904f601888a4821f004c07f80311e0e043614c820c82170a2454b40e18cfe0214353867b1e8a072c14f86b503f609bc2d540739aa203840878d5b04d2351c6a481cb003a03440d4810b1a8209ac6a682df021a0be409e80ff006205ac03981550cfe1a9c0d54073803a0384068810f1ab609a46a381a91a92066c0e5801303fa39fc6628065005a04f40858d41011a11b40ec864f1f1a0ffc1c38d531aaa036c73a807283b303840878d5b04d6043408582f91a8235346a482df003a03441348d47035205ac0e580311e5206ae17086b48353086473f8cc4833703840878d5b04d2351c032810b1a8209ac6a68d4905be072c016813d01ca023400980ff00661a5c7a28f291e063c5c11a815507fe14b423689ff1aa5043e6a8819b1a8e00b40d58cc50062043408781d91a96042c6a0810d021e004c01882b3035208320eccb8b171208946ac8d4b056608342778ae4835703840688790833714ec01684531aae102409e80650216350404680131e2e3c347bc822d1aa2138c0cccc9300bd04f6085819b1a8103866a880e11ab6079c0158025001606ac07380e9027a351c0858d41011a004c27184071a86063c0068c9681c306ac2c48b891716002c085810d021e06646a6820103b2354c26d80e11aa107662a381d90b8908060d5858681c3079c0158025001606ac07380e90332353409e8d470216350400980ff07fe03840ffc4531aad066e0c78d4281c30194046819b0dae18b414c867d01c1079e09e853b1a8d076615e8262835704f46a3853b1aaa00b46a483fd01a606646a6813d1a8e042c6a0801300560d342068d511ab6355c271819b1041) (q (ReplayFast.packedGroup 6 0x99c2af830105fa0c1416c8323086a004c02386b11c42381c0078dcf131a041c40b8488801f116c62a8d25060a08dc007864d0c9e07d479b86af01d603fc6bd80ad024d011e21f8435089a0a841f5804685b30c8c21f8435085a1234226898d0026011c1f88e46808f0c8c0098da11c0e373c6bd8101008d0b1e2ae855512b50b0e2f38435050e075c15082c484cf0bf42af845d04cd0afe2ae894084cf23f44a08943123a099c46c42bd88ba14aa15dc16f0e190ade1858776856b2314098c1b702610a86229898d153d0a7e4d58909168a31b4595429b861e3a9a100c19904010a562e8832084ff0f145ae42678a2a2c5211ac031046900a62fe802884cb178c262426388162a0a130c3ad08e509760458ab88347068c76c425781f2273a128c4351321090e20a82c6846b007438340298c0a00a2116c5cd0d4908a62b28658844f17ec47642238f3e090a10ec0591d51086e02b835107d60dfa107c267041d08561b487b48423171c30a85ed0d42166c62542018402005a0c6c18d0e59080e5bc8cfa840315b463f41ff84d2195a0fec51f187907ee2af859283cf081c7ae41e586060cfa0ecc56d153504667c0870c8147134c35f819e80ff15cc2bb8b4680cb084c0e28065047e0114045869706c23cdc31a85f700fe028c0f2827f0abe046469b41c189461bf20dec5cf0bbe0d5c2e241bb8aba15cc2ad8a2683571d1c2c941a9811e18ea0d0c05b0e99067e13e829480eb0b0c162826700e9066e2e58ad4833315a463f419383c2064a0cbc4351691064e2e686170bfe19443448b3d09a50636349870c82372a043bd87830d761b3c349811b1ee904f62ed830d04f6173431885ff1e6234dc36386e50d2212445a6811b8e1a1ca44a640fd90762b42036c5730e75006607e85d10c1a01b413581ad031a0064181818b021202540c9811b03da11bc1fc411b8ba2183408d845f027a0fea0c9c0fd0c1a09ac0d6818d00320c0c0c58415032607b43b841938ba2183413584150936065c3b840fd80da064c13581ad031a0064181818b176a03f419582ef0eaa178c0cd40fd84d606b40c680190606062c0848315108201b40c98bb501fa1d5439588ed056e026a07ec26b035a063400c83030316042418a88410936120c223806d03262ed404a87550a0a1cac2738287033201342378a2101fa0eac20e4199824a112c0de406d803201b40cc84ff060e15c40cf41998606123c36f86250bea0cfa036c75504d6105403685e30e9d006613581ad031a0c9c17f815f02b6062c27d819900321164095419f9d761f220ccc755032614d40d6826b064e179c2fe8285033218340cdc72b089e17120ccc26b035a0634193815f09f614d420a82ff0316056c2fe8285012a1414261873d0a9e065c08d846f07f5065e5ef83d0832706b41358753012a063657d877882ff09f4179416b9d5e1dec0aac6cf0e2a2a3417240a1882202820a1c16302d2069c243413d80b62f7c1c0410f813208ec4cb410d918e252c08e8906821718a462f40fb88160f42074c18700a60612070c4b3090903560278ebe818f32746518caa818b0de422640bd8986008400f84fd041203942c140b78aba2c22050c35113fd01de0198021024d00360068d71047235e2034c41907f5018e0d38e6a80c3189c19c40399d0e349a016c56b0a9d00961e487dc80271614186830f12350046181833a801b08fc11d8e1e8017015c41f400787d202da001c00304a63522001c0031aa2001c69f8039080e10146aa80251ab5000e005800d1a8e000c4178039198a3b0c475400d8a76000e40f80071a7e000c6a1819101d200e466280611d1d002e0058039198a004410f8219001a35140e88d468023000c0748039198a01840038d3f1a9a067440f8f171e8a30540168d47053e004c0088c78805b002c01c8cc5005a00fc6a281d100060344104402d800e34fc6a6819d00723314030800301d2207c63b4013853e07ea006c00301a200e466282190412351a005cd4d103e0a640038d3f033a000c0748039198a018434a8f170d1630540038d3f033a000c0748039198a0184009800b1a8615fc19789b11a8221ec0dd40079aa2001c6a381ff04aa00e46628219080a227c00180e9001a01dc6aa40078026002c41e8142800735440038d550072331401680031a8e095410c807700d2018a003c3ff080a354c0038d5680ef138403140079aaa103401c8cc5000e0e4c1cb88851006107a003cd550006351c01c8cc50432018c2708d491cf61a7c78486f90c9a0e3400380da804b00946ab40039aaa028401c8cc5000601dc11283ab1ab101de1c982691ab600b401c8cc50b1e35641d18d511a9e101c1a18041188e01e2001c0a104d2356c4048d510142352404782671a9a09a46ad8251005a00e46628061080e000c03b8d53100a0d441f28e750a5a0dfc0d0805d1ef235143538b9080ef02846a482691ab614e400182671a9a00b403b807306820cbc6a140778072331410f8d4500e707445d14003807233146a7839700e6352400185b30c5e3512001c039198a02846a482671a9a000c6a14073814209a46ad84071a92023c1338d4d04a203940168039198a136c2748203017a354c03b8d4f00820d0c1cb8073137502f66ad8d49011e00e466283b50a720d1c2a8807313d20e5c6a78ba31a8a091411c89bc80e7) (ReplayFast.packedGroup 6 0x25d453381b70292085a0a8c9050b8e144c594411994b629740818a62820f184408b842f089a0d441aa854e8207144c2b18210813302641808a3d126102660c985c7008a003c0cf845b020604740838119013205245918b0913dd0466081819f08b615746304107964e02dc4f84103832609f42e38045001e0c1411b810302a21f6418585d502320adc56884d7092a03f4083818f0eb21b3c318847105c60724297825301ea06a20a8c305001e01140c98179020709f43ea87d713460c2c08c82b715a2124c08381b103721d6408181510d9e19f458282e282f3124415b4099981e17fc0ed8679048a02640bc419f860a067c0c9827d118a0c1445d85130dfe2f020cfc19f032606dc08c419f83260114007830512a2230c0a4810683270bf42e388311249004e17e8305032622dc18082fd0326246c14c8045124606dc00989d68327003c18083050326171c17e8831033e26520d9c55d15d5067e2eb85ef0eb21b3c14c819f00262afa0cfc1491259064e14085d7046e0c2473189d7054e1d643ab83e70d9e1b143378e61054a3ca412d81cb150e08c20c6c41307a105ae13a8964829b09d4467414b8a1a12020a2c5c1161904f62ae855f15a5047e2ae819281db035c06e85e71e1e1e8a035c945023a2402023c305060222e413a88ae808b129c007830505fa118422f8459008a01ac09e81450baa17bc3ac88c1117e22dc3c687891176011c367870b02760a8c08f827d061603f408c814d06be03d40764145934e010c4d0813b131d04f64bd89730baa2844185858d09ad01ae022846108b2003c18282fd046e01ac48088f712160c2c0a4816b092e12542ea830b0f3204646cd85ef09ae06cc3ac86cf129a0b9c141825f0a6206a2035c13d0086047403581070292251209ec13d129e29e448f413d8f5a25544948c0704fa05243848cb9129904ee6018c0681db0b94171814b038e1dca022c45908c2003c180830505fa08dc47c893511721dd42ea892d0f4a24ac48d8149085604742218ad50e121c447328713197219e4344847d08f211fc51d8eb11526067c24b831107be0114076813a801f063400740479166041c45b400f860a011c17e800f08b2271c4c6849b060210d45a8812906460b4420d8da10087253c465811d1215003e18082fd060a003c02380430bce04f42e98a10827b256420d8323028a080c49a86fb0279080e4bd86fb14c905161688c6e827b263c09e8980808705140238301052624d421a8489091e011c18082fd060a003c11b804306160a7c2ca85cd0c422a2c101897a853f2564318872519f6232a149c435028a1224247800f0b8e0a4c3188af485270c044978293086a0514244848f05fa003c47b830b1e5d0a4e0078c86828b05140c6c00f1b35051617e83050526123c0a280470602003c11b818c844f0c2c3b48f311972167c4a6418d8086063414f8a64831b089c545897b19f606dc0c6422786161734113404395ba39f44c78a59036e010a14fc5cd0ed232e449a89c312510a4e21a830505fa263422b427f8e6a3d9a133c309157d08f628682b0844f1cd451d411594aa09d44e04047801e0c1417e830108ba11840238115044e09f411e85cb181e17fc69b86931172319438681e10ab1089e4fd86e51166240c07588f8822b23fc2e685ff0d2622fc495894701d706dc3864047923e23dc2e5806b1799010e2e686bc801f045423182230c1e0c0417e8305001e010c07584a3044e10d430282671522011a133c5e704cd089e113804684cf263423482d700e9045611180eb0942126c0078435022a0b1a115c96307f5089e21a84c3152211a411342238abe0afa08dc5250af1045618282fd04fe0f2455d801d07023a641158a20820f27844e140eb860a0bf4007855f060210d424380eb08c20b1c1e4855d15a62b9c6328a77056a2c62075c047079215746328b1f16261eb453b40478aba155414f4043801e0c1417e830101d6041c185830105fa0c142af800f01d6045408383230542182c08d8047094e271c4b4849b08c212dc0a282d1025228ec6e78da10da20644021875b1af62b4413383e91559011e08d8115020e0c0417e8305001e03ac21a846d044606dc1498a3b028a1224247804711690a4e1828107116a099e34887830b1a2f3a111c27d08da2454023848f032a2a7c0a28a6f0da21a4474d86a30f060a4c3978bcf0812088a08dc30105fa0c1400780eb022a09f4083843508da0cc437286e90d761b3c3398293147605144e38489091e12ac08d811d008e25f208dc047155d045608a88f482330464568411586020bf4182800f01d6045408d84611215046e48183051166041c0db830105fa0c1400780eb06120c8c1668e06820f0c0408388f8822b176c18787770bde123c3ac8a9f0d9e28d2083c301121e0c14007812906020bf40758323059a0c3c6d08b0f125503ae48d80eb11ee01ac4868923176622da075c32308c20b440758a47152a2a7403587ac81d723dc094806b061a3682035c8b7023a247a023c3090502046c347400f88ba0c0400782fd008e01ac302860f060a099c13f82c30bce10d44fb80eb020e0314150803701ba1e8c1628115040e2f82083c2fd060a10d4216826707920b1a075c00f05fa011c302860f060a099c2f384350542313403a84a308d22a44163404786020b5a007c301059e)))) (q (q (ReplayFast.packedGroup 6 0x196c695432181ca3d02162c74b05890c7e7278d2b0736392a18ec5cb0c2e19441b384d10b422d8215dc9c305763dd2158c2830b8e249c3ad82b10c2907ee0fd84af09522a9412c81951db50c5e049824c86270c4448c83110506175c49985eb0eae39945e7858d0f150c4614183098aaa1e2a17cc3ab0a5508d611a815f1b4d0bce0258c5503150b9e4628c1b12610a7e2db829e85cb0c041f941ad85fa06b211ac03304690b8e21988f085c3173431840618596018211ecbdd0479085e6b28216856315742aa8abc854b0084056805b181504be15283d301c604bc15842df86ce0d9449f42a781c60a9a050c0710142115a0c4c35d03110b66304860b048d0b4621a85e30916130422b42cf965631b44d541cf839e2b3a166c37307f501ae2b6806a820b04143b38d38858734ac1cc8e4c854710bc243848d0546128c23442bf86660cd215cc13f05910ade5038c6d14590ad621784568563111420882a4838310d40e042a796b62b0422242a5886210b2151c5d10bf610c42e242a1863a0c7c073429f8b860ae422b4055848e015412542938baa124421342838a1a146c470428185fa28ba128c43704a109fe18280af030d09f60a4827e802318a40084267927a24ec286893b04bf15743c5425b8b922fe210ec49f06fd0026004821c808f002402340ed801203b2129c009073d094600489b480170024005423d80122d02118c009096908be0048516842f00246c0421580120942108c009107d080e004831681bb002406e41cb801235720e4c0090801071e004875281cf00240734037801200da0dcc369126d06d608b8b7e833307640cc80b4823f144408f41738ada302204fc36902e6166c2ce8c21013d062618280af131206241da8d2c83670c0c54441b186020cfa0d7c55d05d105ae17e816a835b336c016419f8ad20f24012854d09861d52098c00902620f3c01b41938b8a05fe004822e816f15ac3094009816e118c00440b7816e1e3a0bcc21316c905de01f8a36816f1efc3e480b70f3503ae13d80ea82eb0c140578b4282e7158c10a416f80b6362a0b5c2f705ea170414281ad0dda28a20aacd3b1466396a0a8cb3f1389000e001817302e23652001c00302de35b20a5c14b0892120428889ea829b08e46b74145801e093a09dc5730a79019e1a18067080e3c4a098c43d087600da034c56d00d104564df827313c5044e01684131451015602a81ee820f12c420e40cf85fa1c12051c0cf01c61092035c5d10c25011e06c83cd091612343a985bf0aa101160d384111d6a00cc570401383c214440bf400f80260c14035800f02d6011a007c045002601ac4ac801300d60bf4494806b0026003c4aa81150226011e0078301060a0454023801305fa041c57b899315e62b1c22e8ae9023a2bc44ed84b903c2140c2ae80a2820f0c0400989350602041c18082fd060a045448d8b0f02750456180814d11f1040e2e4871e808f004c022800f00d6040c5458a850922004c03582fd02062964023800f150a05241808a65008a2a2c0db811502aa2ea208aca5906162992081c301002601ac11b81031cfa011c0078af70292011457e81150aba2c0208ccea108f5045618082371cfa173417486330ed219c44fe847b0ae214e453f8b028207011c007801300d6255417e892902920114081895882270524081c1b714a101ae08c8115008e040c180806b0226047408341138276041e22e892a80d7040c0238119022a044c0238115008a047422e894708ba0454023811d020604640a485cd001e0c1417e81b7028a041c035891082330454023804505fa0c0411b81190262248a0a2c5910f0904c62e6878504ea15744e941199592118c561884f10a21734565850f0aba047c319834517fe19cc0d781b504b22a94768411585fa0c0408a846311f60c040228047020624140a4814d14c2117452f836709222aa2035c06b1bd217d46f8410786121b8c1334103801e0c044968045001e011c480895111ba06dc4a982fd124209f40f0830b0c8503ae2eb8e948027040c0c980130efa1464081819300260c14083811901d604c422d88ba81d7040c009819302323dd43608661020e003c1828145077a03aa0a2c01302060c143d6819304fa34dc2ae899e81d71eb47ba86bb0dca03ac4ce41198206064c13e8013060234dc3d6811908b606ca08cc55d15c5041e08181930026011400783050602041c57c89a91662044e0a48f750d7232e44e141078aba040c0c98013171d040e0818045001e0c0400982fd11ee240448188f9029205dc33086e901d5040e18288b28133116c094406b82d2044c0a24013802602640078305020601ac4bc4103808a02644818193060205e447c4013808a003c04c819300260c040818a4d149605e452441038c0a0bf4182800f008a17a408b809908b61f9c217844d06ba171c3088103028a041c08c890914da08f4594414582ce069c0a04119885e113422d87e706ba1814308810702a22422083c42f018a11341b8845b0f56037408381450e79041e06e803709961cf2081c30105fa0c140078045022e064c04c842f089a116c08c810706fe007402b816902ea040c539817914e9040e081890482eb17a4182830112ea0b5c0ba41078602064c04c8045001e0c1408b845b05fa0464217844d06ba00cc1a88169020e24240a88a6b14d2) (q (ReplayFast.packedGroup 6 0x82c04e40a78786058405382c509861f72162c775031206cc0f1857d0d1228fc2ff40a7801e15b4053824c837f179c21c813f08ae02641e181a71706059a059c13f051200c42f382c50b69026604c80b283431ddc1a640b380660682058c0b10166003c0df404d8aea01321dec3ef08390d8e13a893081b3036412983de813b0274030430b8afa106213ec459083a397a116c11f00c1084e0c48061023e24920e3c461036724942ae8795125106661b1807c816b0b2c05c40398ac200e203ec0611276047c0c440698e620784502406180d22384030850f08c6235a030c06908ba238403088d90ac6236c1de825a80c30184034c0b511c9018603088d5031223842e485cf00d2237c312807d03b2234c62188af04260bb203ec06911be18942e7818911c2172446681e30aca303c30a88d31d36066423285dd052d01a603088d500d209cc466406980c2129c0348559115e235447085c90aba1bec6028307061623441d288d280d323842ae80610312071c1ec4061816a23940c488e10b9201a446681e30aca17fc344806118fa2342030c18900c201f2034c0b511ca189c03488af031223842e48301079623740d988e30aae12ec2ff86150d1208b4468806111a63dd422e85dc845b062447085c904fa08b4469842b0bfa01ac46d41b3816a23941808a88816b28f4470406980d223840d98a3d11c901a60c488e111c6155c03481e3016a01f660788d280d32384471807d11be01a446b850f07f101f647088e307f215b447088e30aae172427f828311ca26941e581cd11a2237403e88d287bb0c142004367860a0d9a113c5d118b1001e07c8006839b17f45b340d78986035a0d5c555035505967598164835317fc3488227129a2d5c24a85a5039a0f740d444218b9a1584319441f8bea36a220ccadb14ae047c4e844159702100e653839719350b1616b82c4863b28f463241898312117447f890508060c7447d440388c606221dbc9ad134e0edc4cd41e383c6100a209c60f0b5e3a42208c04b00990e7617d8912858f10ac1ce41898f86242a07ec0fd0aba241207ec3550aba088c0c4892514f231941d180fc83130b1c1aa855d044625243d6811718ca067c56889530eb210ac385871503121102200c0a904950aee53d825f964e047c4f8414982923d9a01cc5cd0071045615d81150802097a201c8ef120a07744704401850604521afc35f137d08c61188c808443088469e821f1c59088611282211a190d961b28977181e261a1fec23f0e3500265fb8008859b17245b9410997962f243094069815e15b4166810900d105ae0af816a871715545fa418f831e11d20b5c16b1545071e2e685ff0d122dfc4c1817480fb176c1878cfc80bf148c2808e50802b319451e8042800b101c271807d00be00540028b2f071500660e3809300310aee50b89df04e2286a109c6930d121a4415d41c5858624f2032c1c500ca084c599404d809a062a1fdc05d00ae09321fcc3a31b550fd617b83f38b8200b216dc3c905b616fc3ee42cd88320b321cec7590eae1c5473281ac871307d4377840507120e72199c01d06650f461ac83d087d7369466b83971b450f9e00e82890eb901361fa804c87cb2c9447943df882a13f2086c5770219046e231811a87b3233413988d487a710dc6ce8457079f10442524003800637bc0018bd91b1d0f2e2fd81728777179c1dd43c385122c2a1e0c3c915750cf621885fb0ba2332c19e425b96c2168412d434b869610721dec8d906d2236a0f1c1e3119a078447343bb851227ca030c31505f601821dac35907ad0ebe3048611067d05be092816f08990c762ae831c874b0a1451841e383c6363205bc5f9016d0d9e054836686eb02b41ba8068821302bc1828b7f0212061a098c31902610db61e3836d099236721d1c1db02e90e7e290810482130424237400986e6002216dc3c905b50dce01a8a1886d70dac10141e99f2207a40c242f186ba135216fc4c3004906b6325837308ed067e1e4819f0359090653f858105e1077e0ef824083730b7c0dc41c1805e0702098cba10261067e0cf819680271574009404781a6011a1cdc18b021221021c8c28304461e2a1c7c5d107d90e36068872106750e1e286851b13710e061818aec86e715c42a44367824a062a097c12f16b50d962aa855f133104be03b812e86b718a457641938bf2064a08ac35b022908ae64186110aea08aa1b0c57504950d6e13a835a86bf144452041d583aa21921adc271143d0ca620c80fa863b143c18e41bb948a06ec520425182fe094401b42f185e20ca40d2c2f1034a3a421abc57312c10d361a688ca837324e40dc893a81af132c06b43558ac21574477435187f60d2e61c83f881af035c19542a79a222a9c153868c865f33e41a58e0881af03340bf854501ae0cba1a7c95f0d5225721a6c959036e24d21a5c3971c150d2619c835a865f13241958e8b0b1109461e387dc8493092419084c708ad08560c18250838307041978214868f15842af855d14490d062958340868b01fc7284191819a1264728418f831e06441dd896d07b10d060a583b8867328ac01983d6866f17e42618251936e094401b43358bf2130c14a433380660e02197c3cb01cd0cae2a5854d012e05fa193c32101463b14212415584d62e52082c10502a90b0e1618e4e835715cc0d543259c9a) (ReplayFast.packedGroup 6 0x17f4124807104fe0ce2019c45d001e000c019817d009e0254092812300a2094c01a80530626015c02c85fd083631c202cc09500660494091825302fa000c14a8059051e074c1224059812a049409182530bc613040af81570396116422583d280af2ed419182ef0529014e1d7824a80a300cc027803502fa000c22d800f019a1484070805101020c4c1a24051860e091412581db075e0c4c1a7404f80060b4a01ac033001e05f43824033885e113402782e3004200cc22d8459000613042e880350bc60ad40d38eb5043a057c25280e51902036201ac45b08b2013c171845d0006038420e8034809f2dfc217844d08b60d9c1bf403b869a28f417340358a560b4c727401380fe0334169805e801b00d42b584cb019100260e582f68007116c2e8842f0bce00ac001800d0012117400980e10a4e03541dc401386e60752004c00d08ba10bc004845900ba016402780c5083a14ac0094009885e174400485e70e7e0032009c10500f90026006845d0056179c21785b9001201440298ef708990026006842f01aa02e40048ef7055e187c2264009801a10bc015800308ba004c01980d5006a17ec2dc86030bce003c27e86cd04961164226821b0486002415a4013885e00ec02984590025014e2fd85b90bce034c11980b900a20abc15980a080a314ac27c403b8b72179c2178459089a004c0698a0901723bdc39c84f8802717ec2f3875115c2131c5ac82b501aa0022006c45b085e014c22682bd00b6116422e8003005610bc2e88051002600341c883410e7a04e40a5803b083a0acc727403b8306041c1ab8e5e801b016c0098205057a0144007800300a61164015842f0ba215b406282e3062e00dc09f803b049e0abc10d80af00e204e400682148077003c05c82d900d5004e02d82bd0026014426d845d001e000c0298a0f08b2179c21785d104ca00ec2b680c5062e015c05c83bb0391015e007856d062e179c1a082bf0572072201dc37f00ae10740a58e3d1c5601946c24013857a11740298459085e004c22683bd05ae0262009c0530076003c18b805b000611742f3842f0ba2093c025805700c618045ce81c906fe05d40094063897e184a029c45d000600ac2f3842f0ba2014c301856d0e7a018c0eb80770a4213341a98459083a315429f81050932088446b407780c6000c02986030e7a15b422e842f0ba22e742748cd908b231540a5841d020a24ec46b839114e20784715406380a615b43018003005610bc2e8805b173a336422c841d057a13dc5cb8a09020a031c46b405b8056014c22e856d019a0384290839100fe09f2029c00f048d002605c8ca900e1000e22e845b00b6014c2178003089a0a242e885bd0bce002400782f302da1164015809b055a0b5c74e832d020e14ac0a581051c2a38ac69d81771bc5014e14282890056000c097816908b210bc1c8844d024e01dc02983d70a56052c20e8e151cba38046c28171076d016e0018289050e1704217856d13f202cc01d8037024e367413f83c500c5000e14482870056016c1088003012600dc1b8836f0096116422e841d0a56026c0a582ad05560aa469d8e5d1ca6396c70a8de31c7a03c404883ff1419026e20e852b0586026c04e400388b20a1c144805b04220a142e0802b0bce003c217845b08ba112c0c582a3028603b400182e317ee0372001c2870512016c10882850b82179c007844b03160a8c22d845d005610bc0a180ed03b60d7420e8285141e0e4400180d106c903b61ae824d0ada0ef41c88a0f01d9016e1ae8289050a170401585e7001e10bc22c80b300b60ddc02b83fb08ba0ef40c58a0f054e0e44151814301db000c4cd80d1876e0f82059c00f085e15b405680c500b2093204dc09b13ba079c14f40b18a560c7a04ec0e10a42064204cc14b1c9d00ae015809d016202641438289012e0dcc01b40b187e600aa04cc0b100b215ac04c40b18ad600ac2e080b1004210bc06280b30193152c0c6854e816700ac14280b106ce0a2414385c10ad6179c00782a316b6332c005824e816300ac14482870b8215ac01d82110a9d018e144828500c6050473540a7864a01f2015c45d0056116400785d100eb18ac05b402b80ea17e439e84cb085e02740ed81ef018a2e0c015409d801e0b7203ac5e70bf201d42b5800f085e1744004831703260266029814480eb0cd422e85d1085e02cc09f856b0bce003c03a82c91dee091a03ac5f9057e01d2015c2130312088c607401388b6117400e802b006602c475f84591d6604fc21785d10bce02cc16b80ed077602e411884e900260e441a68e09065e384470184cf1275004e007862b00d5003604c83c3034e029c25281610bce117404e80c901620cf412b835d029600340d9818900c2004c47740c9813a02641e1816108ba02c40a58e5f029606cc0c4835703c6105a058c00f00622ad42b68054814f02641e181a70942059c5c1840d01a602641e1809d01be179c05385cf08ba0f9a053c01d013a020c16b81c50506393a04ec45b0132179c21c813f08ae118c22f83a1074e0274247828905ae2d3c7278307050606840218d90813b179c21c813f08ae116c1d383a107523acc04c835d019206fc1e1848308c6027409f8289003a179c068831b0592081c05883f7048a14042a985691b3600340dd409d8786120c250846308be069c018822f014e))) (q (q (ReplayFast.packedGroup 6 0xce22e8033000212f402280910116023c1e48d74808b0114046808f1142218c0d78908808b024404787b880670004182818708ba0114019805880c7023c6ba4059811a023c44084190576157c5ab85cb0e6900ce03a80010ad6057422e8305049a2ec40c5400d80b22d4a005c8510c8e20b2000c0af046e02ec05f80c101860234048808f00c60004005886f1102224420c855f16ae06a436a85991439002e04680910116023c04240018066018c057808d0122023c03288811122157c000807f113900060578881014a02a4182816d01760004044808d011e0bdc2b583f5001a1704142828d0016226c19582f51bee044c423818906d209ac42b8de7029e04846dd4065811a023c03283f504c637ea032c09100ca21fc3b0888680c700cc031808d011e37ea031c26317b50116046808f10d221442af803785d220b2019c08d0122023c0228609006e018c0af815d006601ac437889d083215045fd8b5680d70574019815f015e01aa019c0a90065018e01b817d015e08dc0b6808d0122022c04780630346020c042c0850e022b14434885310fe04645ab4085811a023c65c808510da2d5c42c40858e260234048847a810702ec00080bf0182030c046809110de220444884190abe06a42e58c1d17ca04845e14063806e011430480a902b6018c06b802c80c70234048808f00c62274448807f8a821d0433889d508ba0aea031c0af00c60196032805711290196046809108f61c6432e8b52806f011430080af03da00dc032407582be01aa01bc075008a07b43008609015202bc01b831902620f3406b81d3037900de02281ed015e00dc30081ed00ef068c2e785df1d3a115c1e880e303ed00de057800d015202240ab815b170a00da03ac2d90089019603a806300ca055c0af8b8507ad01d62e7808d0122023c437889d0a821d0c32f86910efe2d5c6c48419108e057c2f08285076901ae0318065811a0244045808f158a1c0465c805710c62d5c43b4063811a02440478869110e15043b0874310fe1a440af8b5710a5011618285cf008a0f8c309405f80be0c140288045939625b4048808f17ae318c381804518cd017e00887a900a709cc3cb405187c62f42027c0df13950046027846111460f8c00888ab009e2d7c3a187410d220144413805300c6219c44785fd044d01465af87430d0e155c403808b011e077a008c8430022209c045808f07c6017c17d88670c8e1b4c0fc805080bf0044413805f0bf2013c314861280bf022c04785d11086223c45180630d5a08a2008c0110fc2013c314808b011e0c041c7856b111e018c36a805310ce017c57684131732210c0b0812d023a2eea02fc7e1011a0244045889713aa1c7433c805e80c700443f0808d0116198402fca93108500460278089011a023c008805f1086018c45583ed114616b42ae806505d2219a032c1130ad60daa031c84300220c1c048808f11462d7c3a186910c8e219c18a884b0bb6279202fc80704e2209a008c011009d014e3238842809f013c3dd80531086225c046809108f6124438b871d0ce23a6c34887810c8e219c02f88ab1706212c2ed8a030c3a0c1c2b88281104e349c403405f81221c8a029c7b700a611743d940538312024404689d50e3a1a445bb8ad70c4e173c08e86470f421e34100805e809f014c02783e30399017e23181990f5d013e31385cf009e017c031845d10a9018e415808d011605ec1f183810f9d017e2b0855f101e0f2c429404f8c4e173c02f83e307020624046808b011e191c36986d50cba19845498b5305d21584027405f80be191c369865d16a611743238cb9011a023c43e82e9059a0f2c2b0881c80bf117441a405b96de1b4a02cc66317e1015e048808b011e2b1459c854080a7210c2e68057104e01642ff868700a501662b0882680af173402b87010cba32e430b864710ce01644448563114501660cf85551155015e2e680910116023c562888900ae1ee44554057811a023c0cf886705d2157445140538116023c028c2291145013e3e983cb0f99004e2f48012807717a408a40358ac2281a019c0d70a9d00be00681ee8027000c22d800908b20b5401d841d1c190026004800f00660612004c01308b2048c22e842f001e00cc0b785d1005e09fc004402f8ad602dc06b802d022618ac04b8bc705ca080a004c01308ba10bc007803302de000c01a802f05ea0024183801b115a0144426402f88ba116c22c8035083a004c225800f006610bc0b7804f0246000c029802f019a14a403f80e11cbd00be01785e304a60d22029c05305aa029a029c2e5073a070201ac45b08b21074001845b08ba003c019842f02de013c2258a3d00a624ea009c44b001e116c019842f02de013c01a845d0006174400983231d8e0c84042805680a3176c0d5401388961164007845b006610bc0b7804f08ba000c02880130ada107402bc26700a70b4c0584013806a00cc007842f02de048c0098057182e094a009c45b08b2112c01982e500a6016422e80030722004a02cc03500660b942258459001e116c217816f009e048c22e856b01ae014c20e8267073e015e001800f052a0a3c0e9824680a702bc1a586f080a3112c22c800f08b600cc217816f009e117400185d100ea0b54189841b1c86349403e83971c89013e04180f7030d00d60198003085e11642fd85b10bf2) (ReplayFast.packedGroup 6 0x2eda033c0a501520e9414282a105ee044c0ad817e802f04cc00b406581de08fc13b4063859e242202fc0970fb9016e1458e9080b3040c2b08a2c80af03f43c54053932e043c0a6405186060e6c57d404f82a20c2c0c44017979e1a3c204830d04f61a4c3448649066231cc74b80f5032a005a022c2ff042d00de69b85a5033500d62ae8034800300040fd401d8002019a00bc00106f9000e001846a802708fc11d8c2c80230e8420e400f8506010a006c0af13b1002e4ae8189023e2392000c00100161d64568400b83120034367864700161aec0078011101e004c639802b1089004e3678647001a00740f087ee80231b3c34c808b011e08a400e400d808a1aec007800d1446003c17e819f03b60a5c148811704f20bdc0d28b7f02c90036005800d00020cb4009400b8022002c4454011802e00dc38a86bb0d060234048808b13aa014c0ed8057009e00445498297036a1f5a027c1db00a2003c0cf83c90d9e1aec39880010522013c00e85a313120a0c17840578122023438a89d50d9e1a0c007800d065a022c43f88330c8e2a4c429816b0fa5014e00083910122023438a89d500a6002c4494053801e067c028804f015e0c143b54051820620e201bc00d006e205413787f8806f00dc34c800d0116023c028822904de1faa028c81310160244046871513aa20643678683001e022c3238a93101e0b6c3e6401787b60e44000400f801e005c02988870002003419683130506294c412809f00a1014e029800e802f003c00b80538122023c3ce40178002003419685e9011a0244045808f15a21d6434186cf0e2a09cc5ab882510c615b400b889d0c5611ec4fa88950fbe057c0578b8d18fd005e007855d00022b443ac89fb002d0146001888c801b00040068ad0809f1b3c341808d0116191c027401d9072191c42e4011811a024400e400d801a00443ac804500a2000451e869d0d9e024404588491142015c42e8053019e02bc562888280af023404782ea80a71f6c3ac87150d0600040468091011620e4549888b071e0e4444d819f08f6224a028c5551ad60002027ca930f9d01160008a3d006f20740008a3d04e2200200ec83513aa20da008c00d0eb2040c3ac86cf1072191c5c1885c801f22840008091011e1ec4568400d90e2002e51e800180221ea4139879700021eec005800f0f9618942e780b68017002c0468091011e00343a08671003a00dc2aa866a806f002c048808f0f3a224a006c00b0122023c0068541003b0234048889513aa005e22c888c801b024404787130a820b34450400180021e340468091001a27d4340871308f619e400580451125003600887a880171f2c2e7800100220224005800d002e067c1e4843517b62d241e0845d0222123c018801d10d60cdc2e587c510e215dc2ec855d0dc1005e006801110d22d4c2af865d002d0036046808f001a00dc4fa868119722d5c342865d0cf2002c048808b158a0114441819f10b901162e482ec806f00043c6400d801615ac3e585cf00020044046808b001a1f4443786251536214441686470daa1984549846510d500363e5846104ea1ffa005c00d00020244047800b006e1f7c02d804e806f0234048808f006e27d434286810cbe32e42a08b5710c500de008808d011e214443b8555006d002e006800b0089013e0008011011a023c3e78b570fa1002e048808f0a821d0c348804f0022002a027c091011e15043a18691011a2d5c0e38418808b1f2c230889c801b1f2c000804f05fa0034029804500ae014444e40578122023c2a087410cc62d4c3d7404580b2155402b80450fa501663ef888713ea1bdc5a940458122023c4fa86850cf2197c0224053801a004443b805710d100360088091011e003443b85550a82197c00bc3851059003621a82fd001a166c2ca87cb0002013c2b68bd10122023c5d78016801b003424787cb0002013c17e856d17a20004048808f00be01b42a0400d8f96000402782fd0ada2f44243805300b2003402fc7df113a06dc4fa86790e5a12b202cc001009e0bf43e5856d17a2023c2ca859b002e15cc1c5401780021f7c44e89f50cf2005a029c001009e0bf43e5856d17a20244029861902761f7c44e81b719a227d2029c487001a1f1a00bc5ff0aba2282006c3c50f96000402782fd0ada2f44048808f0aaa15044f28641060e08f400684bd0ed10036056856d08ce332c1bc8b4b06a100063e5801100be018c000800d103609bc3ff400d8002018c006801700a6206413787fa80a7014c0468091101a01644144053861a0234048847b166a280a00bc05305fe000400680170bfa173c1f185f30c25005e14285e10bfa173c048808b011e38fc6b98359002e02ac07d8e40802f023c0488e3f011635cc0198e40801b014c000801705b6018c139880b1026173400640638002014c00b881100c621b416d88690ace20b42e686dd16a5018e4378001102220b4046809100b31084338847a80a70004029800110222144046808f105a284c0ee87f2808b150c2cb85fe80670fa45b4400180020114031805900660004621808f011609745cd807680c700041828063034e061a031c03300020f3c022405980b2173c10080010116023c2f98d7280b30164019800100c6033c1ea40638002022c047840b1aed0166000804581160244031403380020c14019815f030d)) (q (ReplayFast.packedGroup 6 0x2adc0c48039147100b60098a430c960c1c2b880bd0089005e51e8003000e116c007806104e20122007c391009a130c027802d05fa07cc51e8003000e17e41e3800f06ea005c0e58240801f310c026804f033e004c2618a3d000629fc2b882fd001e01544b384ff053a12444ab404f809a000c51e805114fe15c4030851b0bf20e4400b89270eae39940278985053a192c247801307920b4202ac4c3041216045144051800628f43e0804f80c2013c2b8851b1d75013e53f804c806b171c09e86148007007422c805105120a1c1428ad10eae39943ac87150d761d6c02684c30b8e0e4402f85690006013c3ee82510792004c30a81ad058e00d402c83790851000e02a85e900050156141845b00ad014602684c30bf20a5400e40478856004c09a8046809b0c4451e895a807b249c3ac86bb007a0e42025c48f032e004a024c2b712dd006600c85fb0c0217f4181833b0aea014200cc0b9003201c42fd85f91886364c01140198bf617f4181805103d2063c05284df003217e42fe85bb16a20552006c461001a0172023c303046a010e0af816b178e0b940238202802f15b400b404180fa258c1f585dd007f09c43c9403d874615f2002c005057d00ce0028200806300140854025800a07c200bc00518b100260028612800f002400b8a4f0012005c0038a62802f2b443b187571cca245c00b89308013002400fc5d506aa2842004c391001228f400f818900fa255c1498013147a175401284310a321b2c184848f1692256a012ca3d18ca00cc56887590d761c2c0128c0700260a0c0184033947a2adc4d489e704bd00c62ea84350d960c242478b4900c5002600f85e9001211aa00fc01f0722003600283ed0c520c042b6800d03e202bc13f835b054a208c5fe401f800a00c414186290602062401983910ada007c1ad8013007a249c3ac86cf0292084a01ec031056100ce1418a3d12fe26ac13d89270eb21d5c7328391000a1b3c2ea86290602171c2b6801f06b6262c009872705360c3c284853708e100c600283ec804b29f46098ab0804317d41dc40138312004c030401f800a076200ec0fd1b35004e08f8952801f132c018828b00b600946354007800e0c342c784d6800f0c342eb85c70bd63aec3ac858d0c6100162e780070a56001c1d88004800f003c00283ad196e001c036400f800e001430786070b9e1744306804b191a03846618cb704c204240c5810c800f0014306860f000e0d840f54007801e001c002860f0b9e18341d68575049e0f9461d400f800e001430785cf0ba2183406a804b0822093c021801300d5001e003848f0ae20602003c0070ba20014307804c800f001400383ad0026001c00283b1178a173c2e8800f196d006e15d87f70311004e2e88128800f001c2e785d108d5001e002860712c612da002c5cf0042006c26d8013000a183c306801d03d63acc11b8055003e070c00380f318a209545998f451e121acc3268277065a00f41c98449006500f62e88079007a04ac3734021802600145bd821918a100760028b7b00260014628801b0b9e004c00e8021007e136c59b8f090c9a036c22480408043001461d401d803a2d8c10c8c28803b087c0bc401b800a173c00d4013800a173c009801b8a46140465b4013800a2dec009804100360014010801c808300142e78393006714ac65b40218042173c08a832d03d6136c65d8ca11876096410f803f00de193432a86ef0d6e2b3c0328cad0eca2e9a00ec5cf0026136c0028cb709da14ac1c9801d1941006e0028b7b000a32840098005003600862768cb68037136c00285ad0b52173c27a852b0726006c00ec0f30b9e32ec64a8259003a31d416982af056632140ce8be88037183c3068073049e1d9461d8cad007e073c037401389fe136c002800719420e6403e83b300e60894079860f0b9e183461d803f139a32b43b28ba7049e08fc1c383e4800f2dec002c0490b9e052c002860f0c1a091c020807504d2103c024801b000a183c306877100ee004c07c800704c600cc073802101d20564194407780920a0c2e7835f0091004e0098b9304722e6203ac04909fe01b62d685a90b9e13d42804041809213fc2d685a9008101761c8800a8093001402e806d07260e841d5804919362e046208ca700de1934377850b0eda136c2028407197e1d54661406f843e01ea036c07d000a173c037852b188201b410f85d106f60fc41ed83fd175901be2e7852b1701017602e8b8107562cea02ec06f00ea0e4c1d5821f01e6232432a86b700ba309203acb3b18f6183c30385cf1f1d01be00285cf05f2310202ecc8b02a631a2024c07716e201245b1400580ba2c84002404189f22c72002c06f0726183c303860d00ea01fc64d8ca700820d0c0418109000a2fbc0448c57010a193c06d40898c1e18340e8805503d50216079860f0b9e174462b821918d219a4136829901fe13046d380148107174477b8c571762036c07f864f04da31a2002c0f30c7a19340fa8005053204da002cca7010600142d98c56800b03cc31e864d071232fc0fa8101043200144b88cc30eaa322a041c5ad0b5232340ff84f880ff0eac037407580de0eac5c0406f80fa2cec03a405d80ba183c2e8860d03d60dcc1c183f1049501b6037806d080501de020803f186901d620a806d80da051c5ba406d872a0e645b8406b87ca) (ReplayFast.packedGroup 5 0x18900c2047c1b18001003e00844a44001800600240c4800500c2007c00b811d065a006c45e878918ca0da428880690e4a1d240004003800600240c480050446018400b811d065a001c4ab87bd12820e1417086450e4a003400040078006007c004800708c606e2003c189003e005c03081e1181e084c28880070012136439b866d008e1102003c0030012001c0c48061002e17d40f581e3001600e447788e90a220da471580111c4d002e001800700c20b2c0c4811f122d00260028009001e000c030801f002e062431381e3181e084c019800a801f00140c48061003e0054005c11f18c9002600f855d06aa005463240058016004c0018553000e17d4007862700120d1c50a822b0009004e0018553000e17d40078c08801700dc0c440078006002c31380068017018401180030026000c0fe8025001600740018c3d0032007c094841e803b06240f080190039009600182fb0c4e0cfa009c1fd0032007c0948d970e8a035400940238032062408f801d803e3192005c00308c2002c19380808017000c20e801d07e2028c4d28023016a05cc00c801f0666058c27f835d0032007c19984230ede2a3c3f4805312de002c4b540239d6e007600186270362006400f812900810066001862703c90056001862700320092006c46300190016001800f003e189c0028061003a000c007801f0252302403081eb03c63292007c00308c6000c30285fd134a009c1dc80150032008c299800f09ca188c0144015803e04a400a40278006189c1c68086802b00541df400986060022009c0131b4500861168188803f1174001401399ae004c6d2401d86760c0401f4015802a177405c800d0041005e230800280270e5c03e400f872a01f2006c51d00f9002e2ae825a800f177c08d40038016001c00f804d001a004c00180610a36249c3ab8e650eb6003c51e85c7006a2d5458d82c115cd004e18280af0e09003600180610a36249c3ab8e65003e003c003804d147a00341c88189007a2b7c20c85770c72192c025400f8006001c00780170bd2148c009806103d60b4c5004017841a083c0134013809a15ac0038c2b0086288c62183dd005d003e0268007001e0bfc0658067019d003e5c1803a800f28f4007800708b6004c0c480030bd21404075897f18da2ac2009ca3d001e001c22d831c801f013400f802b0039000e1c88a3d0006001c22f800f009a15a40018b170ae22b443ab8e65147a060426b848f130a065c3258012801f003c2f48115002e0b7c0264017809a005c2b48031147a000c003804d06da178c007806115a21d5c732851b005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25699 : (runProg 6 (evenMask 217) (s25699,get4 s25699 0) p25699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h40 h46 h56 h63 h64 h76 h80 h84 h85 h90 h99 h107 h108 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25699 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4167 u84 84) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5185 u84 84),Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z6266 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),(R Z7390 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z189 u76 76),Z4527,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1248 57),(R Z5380 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z6576 u99 99),Z2334,Z2334⟩,Z3451⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z5641 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u56 Z2667 56),Z6793,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3671⟩,⟨⟨Z695,Z4964,Z695,Z695⟩,⟨(R Z1762 u114 114),Z6022,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2864,(R Z7009 u99 99),Z2864,Z2864⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4236,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z983 24),Z5254,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2079 u120 120),(R (R Z6332 u40 40) u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7522 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z269,(R Z4679 u114 114),Z269,Z269⟩,⟨Z1359,(R Z5437 u114 114),Z1359,Z1359⟩,⟨(R u107 Z2438 107),(R (R Z6634 u40 40) u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3517⟩,⟨⟨(R Z462 u12 12),(R (R Z4818 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1600,Z5748,Z1600,Z1600⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6820 u85 85),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3757⟩,⟨⟨(R u7 Z725 7),Z5019,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z1855 108),(R Z6074 u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2945 57),(R Z7128 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4299 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R Z5301 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6394,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3331,(R (R (R Z7647 u28 28) u40 40) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4743 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1388,Z5504,Z1388,Z1388⟩,⟨(R u57 Z2518 57),Z6708,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3569⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1659,Z5848,Z1659,Z1659⟩,⟨(R Z2743 u61 61),Z6885,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3808⟩,⟨⟨(R Z783 u12 12),(R (R Z5074 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1895,Z6136,Z1895,Z1895⟩,⟨(R u121 Z2962 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4404,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5345 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z6468 u85 85) u99 99),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3385⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1464,Z5577,Z1464,Z1464⟩,⟨Z2623,Z6746,Z2623,Z2623⟩,Z3613⟩,⟨⟨Z644,(R (R Z4899 u12 12) u76 76),Z644,Z644⟩,⟨Z1718,(R Z5972 u80 80),Z1718,Z1718⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6920 u85 85),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3863⟩,⟨⟨Z879,(R Z5123 u84 84),Z879,Z879⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6206 u99 99),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z3048 121),(R Z7275 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4184 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z964 u84 84),(R Z5204 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z6284,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3201 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z194,Z4547,Z194,Z194⟩,⟨(R u121 Z1277 121),(R Z5399 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u110 110),Z6592,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3458⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,Z5685,Z1554,Z1554⟩,⟨(R u56 Z2673 56),(R Z6801 u40 40),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3707⟩,⟨⟨(R Z703 u110 110),Z4971,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1787 u43 43),Z6030,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7046 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4255 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,Z5266,Z1034,Z1034⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R (R Z7547 u40 40) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z290,Z4704,Z290,Z290⟩,⟨Z1368,Z5450,Z1368,Z1368⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z6648 u99 99),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3528⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4824 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1604 u127 127),Z5772,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6841 u28 28) u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3762⟩,⟨⟨(R u71 Z748 71),(R Z5036 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 Z1859 108),(R Z6084 u40 40),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2949 121),(R (R Z7132 u28 28) u40 40),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4347 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1125 u85 85) u88 88),(R Z5314 u90 90),(R (R Z1125 u85 85) u88 88),(R (R Z1125 u85 85) u88 88)⟩,⟨(R u108 Z2166 108),Z6416,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3339,(R (R Z7741 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4747 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1393,Z5514,Z1393,Z1393⟩,⟨(R u121 Z2550 121),Z6718,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3575⟩,⟨⟨Z609,(R (R (R Z4862 u12 12) u76 76) u114 114),Z609,Z609⟩,⟨(R u1 Z1674 1),Z5874,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2766,(R Z6889 u85 85),Z2766,Z2766⟩,Z3827⟩,⟨⟨(R u1 Z821 1),(R (R Z5084 u84 84) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1905,Z6162,Z1905,Z1905⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7207,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5355 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2285 108),(R Z6486 u85 85),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3413⟩,⟨⟨Z334,(R (R Z4773 u12 12) u76 76),Z334,Z334⟩,⟨(R (R Z1472 u30 30) u61 61),Z5609,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2643,Z6756,Z2643,Z2643⟩,Z3618⟩,⟨⟨Z650,Z4924,Z650,Z650⟩,⟨Z1729,(R Z5984 u85 85),Z1729,Z1729⟩,⟨(R u126 Z2806 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3873⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5134 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,(R Z6214 u40 40),Z1954,Z1954⟩,⟨Z3071,(R (R Z7297 u28 28) u80 80),Z3071,Z3071⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4203,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5222,Z969,Z969⟩,⟨(R u71 Z2018 71),(R Z6300 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3208 126),(R (R Z7451 u28 28) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4623,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5413 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 Z2404 63),(R Z6602 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3472⟩,⟨⟨(R u65 Z430 65),(R (R Z4803 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1568 63),Z5703,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u56 Z2679 56),(R Z6808 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3715⟩,⟨⟨(R u7 Z710 7),Z4979,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),(R Z6044 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 (R u24 Z2891 24) 56),(R (R Z7072 u28 28) u80 80),(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4266 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z5275,Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R Z6364 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z7595 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z294,(R (R Z4734 u12 12) u76 76),Z294,Z294⟩,⟨Z1373,(R Z5467 u114 114),Z1373,Z1373⟩,⟨(R u108 Z2485 108),Z6664,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3545⟩,⟨⟨Z493,(R (R (R Z4832 u12 12) u76 76) u114 114),Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5817 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2723,(R Z6849 u99 99),Z2723,Z2723⟩,Z3776⟩,⟨⟨Z768,(R Z5060 u84 84),Z768,Z768⟩,⟨(R u108 Z1864 108),Z6104,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u121 Z2954 121),Z7150,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4371,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5323 u90 90),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6430 u40 40),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3353,(R Z7768 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5534,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2581,(R Z6733 u80 80),Z2581,Z2581⟩,Z3593⟩,⟨⟨Z621,(R (R Z4876 u12 12) u76 76),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5906 u85 85),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2771 u85 85),(R Z6894 u99 99),(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z3835⟩,⟨⟨(R u65 Z840 65),(R Z5108 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z6176 u80 80),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7249 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4071⟩⟩,⟨⟨⟨Z157,(R Z4447 u114 114),Z157,Z157⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5361 u90 90),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2308,(R Z6536 u28 28),Z2308,Z2308⟩,Z3425⟩,⟨⟨(R u7 Z339 7),(R (R Z4780 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1495 u85 85),(R Z5626 u114 114),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2652,Z6761,Z2652,Z2652⟩,Z3644⟩,⟨⟨Z654,Z4933,Z654,Z654⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨Z2825,Z6957,Z2825,Z2825⟩,Z3877⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5150 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1963,Z6232,Z1963,Z1963⟩,⟨(R u108 Z3107 108),(R Z7305 u80 80),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4223,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z976 24),Z5239,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2067,(R Z6320 u80 80),Z2067,Z2067⟩,⟨(R u63 Z3230 63),(R Z7496 u40 40),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z247,Z4644,Z247,Z247⟩,⟨Z1341,(R Z5425 u114 114),Z1341,Z1341⟩,⟨(R Z2423 u43 43),Z6620,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3501⟩,⟨⟨Z446,(R (R Z4809 u12 12) u76 76),Z446,Z446⟩,⟨Z1582,(R Z5732 u114 114),Z1582,Z1582⟩,⟨(R u56 Z2683 56),(R Z6813 u40 40),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3738⟩,⟨⟨(R u7 Z719 7),Z5008,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z6054 u85 85),Z1828,Z1828⟩,⟨(R u57 Z2936 57),(R Z7090 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z3985 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4291 u90 90) u114 114),Z35,Z35⟩,⟨(R u24 Z1077 24),(R Z5292 u114 114),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6380,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,(R (R Z7613 u40 40) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z298,(R (R Z4738 u12 12) u76 76),Z298,Z298⟩,⟨Z1381,Z5490,Z1381,Z1381⟩,⟨(R u57 Z2509 57),(R Z6684 u40 40),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3563⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4839 u12 12) u76 76),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1654 u88 88),Z5828,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2735,(R (R Z6864 u40 40) u99 99),Z2735,Z2735⟩,Z3801⟩,⟨⟨Z778,(R (R Z5067 u84 84) u114 114),Z778,Z778⟩,⟨Z1885,Z6120,Z1885,Z1885⟩,⟨(R u121 Z2958 121),(R Z7165 u40 40),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4391,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5338 u90 90),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6448,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3373,(R Z7810 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,Z5562,Z1447,Z1447⟩,⟨Z2586,Z6740,Z2586,Z2586⟩,Z3606⟩,⟨⟨Z629,(R (R Z4887 u12 12) u76 76),Z629,Z629⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2780 62),Z6899,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5117 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,(R Z6196 u28 28),Z1923,Z1923⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7258 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4093⟩⟩,⟨⟨⟨Z164,Z4496,Z164,Z164⟩,⟨Z1235,(R Z5374 u90 90),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6560 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3443⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1499 u85 85),(R Z5632 u114 114),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2663 u99 99),(R (R Z6783 u28 28) u80 80),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3651⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4944 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1756,Z6008,Z1756,Z1756⟩,⟨(R u56 Z2831 56),(R Z6980 u85 85),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3881⟩,⟨⟨Z926,(R Z5174 u84 84),Z926,Z926⟩,⟨(R Z1975 u110 110),(R Z6248 u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7336 u85 85) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4168 u84 84) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,(R Z5200 u90 90),Z956,Z956⟩,⟨(R u7 Z1993 7),(R Z6268 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),(R (R Z7401 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4531 u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1253 57),(R Z5393 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2336,Z6580,Z2336,Z2336⟩,Z3452⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),Z5648,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2670,(R Z6794 u85 85),Z2670,Z2670⟩,Z3672⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4966,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1763 u114 114),Z6024,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7020 u99 99),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4237,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,Z5256,Z986,Z986⟩,⟨(R Z2080 u120 120),(R Z6340 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7529 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z270,(R Z4687 u114 114),Z270,Z270⟩,⟨Z1361,Z5439,Z1361,Z1361⟩,⟨(R u107 Z2440 107),(R (R Z6636 u40 40) u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3519⟩,⟨⟨Z473,(R (R Z4819 u12 12) u76 76),Z473,Z473⟩,⟨(R Z1601 u127 127),(R Z5762 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6822 u85 85) u99 99),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3758⟩,⟨⟨(R u71 Z742 71),Z5029,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1856,(R Z6076 u99 99),Z1856,Z1856⟩,⟨(R u57 Z2946 57),(R Z7129 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4307 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,Z5303,Z1119,Z1119⟩,⟨(R (R Z2159 u44 44) u46 46),Z6400,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3333,(R Z7733 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4744 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1390,Z5509,Z1390,Z1390⟩,⟨(R u121 Z2544 121),Z6710,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩,⟨⟨(R Z540 u76 76),(R (R Z4857 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5855 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2744 u61 61),(R Z6886 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3809⟩,⟨⟨Z811,(R (R Z5080 u84 84) u90 90),Z811,Z811⟩,⟨Z1897,Z6145,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z7194 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4407,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5346 u90 90) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6472 u85 85),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3386⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5592 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2632,Z6748,Z2632,Z2632⟩,Z3614⟩,⟨⟨Z646,(R Z4904 u84 84),Z646,Z646⟩,⟨Z1723,Z5974,Z1723,Z1723⟩,⟨(R u62 Z2789 62),(R Z6922 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3864⟩,⟨⟨Z882,(R Z5125 u84 84),Z882,Z882⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6208 u99 99),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7285 u40 40),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4191 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5206 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),Z6288,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3203 126),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4567 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5401 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u110 110),Z6594,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3469⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1557 63),(R Z5696 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2674,Z6804,Z2674,Z2674⟩,Z3708⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4973 u114 114),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1788,Z6032,Z1788,Z1788⟩,⟨(R Z2877 u127 127),(R Z7058 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4259 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,Z5270,Z1038,Z1038⟩,⟨(R u57 Z2089 57),Z6352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7559 u40 40),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z291,Z4715,Z291,Z291⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6652 u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3531⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4828 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1605 u127 127),(R Z5775 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6843 u28 28) u40 40),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3763⟩,⟨⟨(R u71 Z749 71),(R Z5043 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 Z1861 108),Z6092,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u121 Z2950 121),(R Z7138 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4363,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1126 u85 85) u88 88),(R Z5319 u90 90),(R (R Z1126 u85 85) u88 88),(R (R Z1126 u85 85) u88 88)⟩,⟨(R u108 Z2177 108),Z6420,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3341,(R (R Z7743 u28 28) u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4749 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1427,(R Z5515 u114 114),Z1427,Z1427⟩,⟨(R u121 Z2551 121),(R Z6721 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3579⟩,⟨⟨Z615,(R (R Z4863 u12 12) u76 76),Z615,Z615⟩,⟨(R u1 Z1675 1),Z5878,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2767 u85 85),(R Z6891 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z3829⟩,⟨⟨(R u1 Z823 1),(R Z5098 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,Z6164,Z1908,Z1908⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7219,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4431,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5356 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6488 u85 85),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R (R Z4774 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1473 u61 61),(R Z5611 u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2644,(R Z6757 u99 99),Z2644,Z2644⟩,Z3619⟩,⟨⟨Z651,Z4927,Z651,Z651⟩,⟨Z1732,(R Z5990 u28 28),Z1732,Z1732⟩,⟨(R u126 Z2807 126),(R (R Z6939 u80 80) u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3874⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5136 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1957,(R Z6216 u40 40),Z1957,Z1957⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7300 u80 80) u99 99),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z971 24),Z5227,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u71 Z2019 71),(R (R Z6304 u80 80) u85 85),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7466 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4627 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5420,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 Z2409 63),(R Z6604 u99 99),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3489⟩,⟨⟨(R u65 Z431 65),(R (R Z4805 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,(R Z5711 u114 114),Z1574,Z1574⟩,⟨Z2680,Z6809,Z2680,Z2680⟩,Z3733⟩,⟨⟨(R u7 Z713 7),Z4983,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z7075 u80 80) u99 99),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4271 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,Z5285,Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z6368,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,(R Z7605 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z295,(R (R (R Z4735 u12 12) u76 76) u90 90),Z295,Z295⟩,⟨Z1375,Z5471,Z1375,Z1375⟩,⟨Z2488,Z6672,Z2488,Z2488⟩,Z3547⟩,⟨⟨(R Z514 u12 12),(R (R Z4834 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1633,Z5821,Z1633,Z1633⟩,⟨Z2729,(R Z6856 u99 99),Z2729,Z2729⟩,Z3778⟩,⟨⟨Z772,(R Z5061 u84 84),Z772,Z772⟩,⟨(R Z1867 u99 99),Z6108,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2955 121),(R Z7152 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4379,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5325 u90 90),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6432 u40 40),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3355,(R Z7789 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5536 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2582,Z6734,Z2582,Z2582⟩,Z3594⟩,⟨⟨Z623,(R (R (R Z4877 u12 12) u76 76) u114 114),Z623,Z623⟩,⟨(R u65 Z1694 65),Z5918,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2772,Z6895,Z2772,Z2772⟩,Z3837⟩,⟨⟨(R u65 Z845 65),(R (R Z5109 u84 84) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,Z6180,Z1920,Z1920⟩,⟨Z3018,(R (R Z7250 u28 28) u99 99),Z3018,Z3018⟩,Z4079⟩⟩,⟨⟨⟨Z160,(R Z4448 u114 114),Z160,Z160⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5365 u90 90),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2310,(R Z6548 u28 28),Z2310,Z2310⟩,Z3427⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4782 u12 12) u76 76),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1496,Z5627,Z1496,Z1496⟩,⟨Z2657,Z6765,Z2657,Z2657⟩,Z3645⟩,⟨⟨Z657,(R Z4938 u90 90),Z657,Z657⟩,⟨Z1749,Z6000,Z1749,Z1749⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6972 u28 28) u85 85),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3878⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5155 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1966,(R Z6236 u80 80),Z1966,Z1966⟩,⟨(R u108 Z3116 108),(R Z7313 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4227,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z977 24),(R Z5241 u114 114),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2071,(R (R Z6324 u80 80) u99 99),Z2071,Z2071⟩,⟨(R u63 Z3231 63),Z7499,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z263,(R Z4651 u114 114),Z263,Z263⟩,⟨Z1352,Z5427,Z1352,Z1352⟩,⟨(R u107 Z2428 107),Z6622,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3503⟩,⟨⟨Z450,(R (R Z4813 u12 12) u76 76),Z450,Z450⟩,⟨Z1584,(R Z5738 u114 114),Z1584,Z1584⟩,⟨(R u56 Z2684 56),Z6816,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3739⟩,⟨⟨(R u7 Z720 7),Z5010,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,(R Z6056 u85 85),Z1834,Z1834⟩,⟨(R u57 Z2939 57),Z7093,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4292 u90 90) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1079 24),Z5294,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u121 Z2126 121),(R Z6382 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z7616 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4739 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨(R u57 Z2512 57),(R Z6686 u40 40),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3564⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4843 u12 12) u76 76) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5833,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2738,(R Z6876 u40 40),Z2738,Z2738⟩,Z3803⟩,⟨⟨(R Z779 u12 12),(R Z5068 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1888,(R Z6122 u85 85),Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z7176 u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4392,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5340 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z6456 u28 28) u85 85),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3375,(R (R Z7825 u40 40) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1458,(R Z5566 u114 114),Z1458,Z1458⟩,⟨Z2613,(R Z6741 u99 99),Z2613,Z2613⟩,Z3609⟩,⟨⟨Z631,(R (R (R Z4890 u12 12) u76 76) u114 114),Z631,Z631⟩,⟨(R Z1706 u99 99),Z5960,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u62 Z2781 62),Z6900,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3860⟩,⟨⟨Z864,(R Z5119 u84 84),Z864,Z864⟩,⟨Z1924,Z6200,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7267 u40 40),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4508,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5375 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6562 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1530 126),Z5634,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2664 u99 99),(R Z6785 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3656⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4950 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1759 u114 114),(R Z6010 u40 40),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6992 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z3882⟩,⟨⟨Z938,(R (R Z5178 u84 84) u114 114),Z938,Z938⟩,⟨(R Z1976 u110 110),(R Z6256 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7338 u40 40) u85 85),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4159 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4172 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R Z5201 u90 90),Z958,Z958⟩,⟨(R u7 Z1995 7),Z6272,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3199 126),(R (R Z7416 u80 80) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4536,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),(R Z5395 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,(R Z6582 u40 40),Z2339,Z2339⟩,Z3455⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),Z5661,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u56 Z2671 56),Z6797,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3675⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4967,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1764 u114 114),Z6028,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7029 u40 40),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4239,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z989 24),(R Z5262 u114 114),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2081 u120 120),(R Z6342 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7541 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z287,(R Z4688 u114 114),Z287,Z287⟩,⟨(R Z1363 u28 28),Z5441,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2451 u127 127),(R Z6644 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3521⟩,⟨⟨Z484,(R (R (R Z4820 u12 12) u76 76) u114 114),Z484,Z484⟩,⟨(R Z1602 u127 127),Z5766,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6839 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3759⟩,⟨⟨(R u71 Z745 71),Z5032,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1857,Z6080,Z1857,Z1857⟩,⟨(R u57 Z2947 57),(R (R Z7130 u28 28) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4315,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1123 u85 85) u88 88),Z5308,(R (R Z1123 u85 85) u88 88),(R (R Z1123 u85 85) u88 88)⟩,⟨(R Z2161 u46 46),(R Z6404 u85 85),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3335,(R (R Z7734 u28 28) u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1391,Z5510,Z1391,Z1391⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩,⟨⟨Z599,(R (R Z4860 u12 12) u76 76),Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5858 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2746,Z6887,Z2746,Z2746⟩,Z3823⟩,⟨⟨(R u1 Z814 1),(R (R Z5081 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R Z6150 u40 40),Z1902,Z1902⟩,⟨(R u121 Z2964 121),(R Z7200 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4408,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5350 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2280 108),(R (R Z6476 u40 40) u85 85),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3388⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5596,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2633,Z6751,Z2633,Z2633⟩,Z3615⟩,⟨⟨Z647,(R Z4919 u84 84),Z647,Z647⟩,⟨Z1724,Z5978,Z1724,Z1724⟩,⟨(R u62 Z2790 62),(R Z6925 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3866⟩,⟨⟨Z885,(R (R Z5132 u84 84) u114 114),Z885,Z885⟩,⟨Z1951,Z6209,Z1951,Z1951⟩,⟨(R u121 Z3059 121),Z7290,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4195,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z5215,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),Z6292,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3204 126),(R (R (R Z7448 u28 28) u40 40) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4575,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5404 u90 90) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u110 110),Z6596,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3470⟩,⟨⟨(R u65 Z427 65),(R (R Z4799 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1560 63),Z5698,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u56 Z2677 56),Z6805,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3710⟩,⟨⟨Z705,Z4975,Z705,Z705⟩,⟨(R Z1789 u43 43),Z6038,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 (R u24 Z2882 24) 56),(R Z7061 u99 99),(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4263 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,(R Z5271 u114 114),Z1041,Z1041⟩,⟨(R u57 Z2093 57),(R Z6354 u85 85),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,Z7566,Z3317,Z3317⟩⟩,⟨⟨Z292,Z4716,Z292,Z292⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6654 u40 40),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3533⟩,⟨⟨(R Z491 u90 90),(R (R Z4830 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,(R Z5777 u114 114),Z1606,Z1606⟩,⟨Z2719,(R Z6845 u28 28),Z2719,Z2719⟩,Z3764⟩,⟨⟨(R u71 Z751 71),Z5052,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1862 108),Z6094,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2951 121),(R Z7147 u40 40),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4364,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u85 85),(R Z5320 u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R Z2187 u110 110),(R Z6424 u99 99),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3351,(R (R (R Z7749 u28 28) u40 40) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5517,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2556 u114 114),Z6722,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3589⟩,⟨⟨Z618,(R (R Z4864 u12 12) u76 76),Z618,Z618⟩,⟨(R u1 Z1677 1),Z5886,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2769 u85 85),Z6892,(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z3830⟩,⟨⟨(R u1 Z828 1),(R Z5102 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1911,Z6168,Z1911,Z1911⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7220 u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4439,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1177 u85 85) u88 88),(R (R Z5357 u90 90) u114 114),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2295,(R Z6492 u85 85),Z2295,Z2295⟩,Z3422⟩,⟨⟨(R u7 Z336 7),(R (R Z4777 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1476,Z5613,Z1476,Z1476⟩,⟨Z2646,Z6758,Z2646,Z2646⟩,Z3620⟩,⟨⟨Z652,Z4929,Z652,Z652⟩,⟨Z1739,(R Z5992 u28 28),Z1739,Z1739⟩,⟨(R u126 Z2818 126),(R (R Z6941 u40 40) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5146 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1960,Z6224,Z1960,Z1960⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7301 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4215,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z5231,Z973,Z973⟩,⟨(R u71 Z2023 71),(R (R Z6312 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z3228 63),(R (R Z7481 u40 40) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4635,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1312 u28 28),Z5421,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 Z2415 63),(R Z6610 u40 40),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3498⟩,⟨⟨Z436,(R (R Z4806 u12 12) u76 76),Z436,Z436⟩,⟨Z1580,Z5715,Z1580,Z1580⟩,⟨Z2681,(R Z6811 u99 99),Z2681,Z2681⟩,Z3735⟩,⟨⟨(R u7 Z714 7),(R Z4985 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,Z6048,Z1821,Z1821⟩,⟨(R u57 Z2933 57),(R (R Z7077 u40 40) u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4275 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,Z5288,Z1049,Z1049⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6370,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,(R Z7607 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z296,(R (R Z4736 u12 12) u76 76),Z296,Z296⟩,⟨Z1376,Z5486,Z1376,Z1376⟩,⟨(R u108 Z2497 108),(R Z6680 u40 40),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3548⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4836 u12 12) u76 76),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1639,(R Z5824 u114 114),Z1639,Z1639⟩,⟨Z2731,(R Z6858 u40 40),Z2731,Z2731⟩,Z3780⟩,⟨⟨Z773,(R Z5065 u84 84),Z773,Z773⟩,⟨Z1871,(R Z6112 u80 80),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R (R Z7153 u40 40) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4383,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5327 u90 90),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6440,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3357,(R (R Z7798 u40 40) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5559,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2584,Z6735,Z2584,Z2584⟩,Z3595⟩,⟨⟨Z625,(R (R Z4881 u12 12) u76 76),Z625,Z625⟩,⟨(R u65 Z1695 65),Z5942,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6896 u40 40),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3854⟩,⟨⟨(R u65 Z847 65),(R Z5110 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1921,Z6184,Z1921,Z1921⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7252 u28 28) u40 40),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4089⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4452,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5366 u90 90),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2313,(R (R Z6550 u28 28) u40 40),Z2313,Z2313⟩,Z3428⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R Z1497 u85 85),Z5628,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2660 u99 99),Z6766,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3647⟩,⟨⟨Z663,(R Z4940 u90 90),Z663,Z663⟩,⟨Z1751,(R Z6002 u99 99),Z1751,Z1751⟩,⟨(R u56 Z2828 56),(R Z6976 u85 85),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3879⟩,⟨⟨Z917,(R Z5168 u84 84),Z917,Z917⟩,⟨(R Z1971 u110 110),Z6240,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u108 Z3117 108),(R Z7325 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4231 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5243,Z980,Z980⟩,⟨(R Z2077 u120 120),(R Z6325 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7502 u28 28) u85 85),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z267,Z4659,Z267,Z267⟩,⟨Z1355,Z5429,Z1355,Z1355⟩,⟨Z2429,Z6628,Z2429,Z2429⟩,Z3505⟩,⟨⟨Z459,(R (R Z4815 u12 12) u76 76),Z459,Z459⟩,⟨Z1590,(R Z5739 u114 114),Z1590,Z1590⟩,⟨(R u56 Z2685 56),Z6817,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3741⟩,⟨⟨(R u7 Z722 7),Z5013,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6068,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u57 Z2940 57),(R Z7100 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4296 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z6384 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7625 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4740 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1386,(R Z5495 u114 114),Z1386,Z1386⟩,⟨(R u57 Z2515 57),(R Z6688 u40 40),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3566⟩,⟨⟨Z531,(R (R Z4847 u12 12) u76 76),Z531,Z531⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5839 u114 114),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2740 u61 61),Z6883,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3805⟩,⟨⟨(R Z780 u12 12),(R Z5069 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1893,(R Z6124 u85 85),Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R Z7178 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4025 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4399 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z5341 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6460 u85 85),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3382,(R Z7835 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1459,Z5570,Z1459,Z1459⟩,⟨Z2619,(R Z6743 u40 40),Z2619,Z2619⟩,Z3610⟩,⟨⟨Z632,(R (R (R Z4892 u12 12) u76 76) u114 114),Z632,Z632⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6907 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3861⟩,⟨⟨Z875,(R Z5120 u84 84),Z875,Z875⟩,⟨Z1931,Z6202,Z1931,Z1931⟩,⟨(R u121 Z3046 121),Z7270,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4105⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4515,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1242 57),(R (R Z5376 u90 90) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6568 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3446⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨(R u126 Z1535 126),Z5636,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2665 u99 99),(R (R Z6786 u80 80) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3663⟩,⟨⟨Z683,Z4959,Z683,Z683⟩,⟨Z1760,(R Z6012 u40 40),Z1760,Z1760⟩,⟨(R u63 Z2836 63),(R (R Z6994 u28 28) u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3883⟩,⟨⟨Z940,(R (R Z5181 u84 84) u114 114),Z940,Z940⟩,⟨Z1977,Z6260,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7370 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4183 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R (R Z5202 u90 90) u114 114),Z961,Z961⟩,⟨(R u7 Z1996 7),(R Z6276 u40 40),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),(R (R Z7444 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4539,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R (R Z5397 u90 90) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u110 110),(R Z6584 u40 40),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3456⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z5670,Z1553,Z1553⟩,⟨(R u56 Z2672 56),(R Z6799 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3677⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4968,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1771,Z6029,Z1771,Z1771⟩,⟨(R (R Z2875 u120 120) u127 127),Z7045,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z5264,Z1032,Z1032⟩,⟨(R Z2082 u120 120),(R Z6348 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3303 126),Z7544,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z289,Z4696,Z289,Z289⟩,⟨(R Z1364 u28 28),Z5447,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,(R Z6646 u99 99),Z2454,Z2454⟩,Z3524⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4822 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1603 u127 127),(R Z5768 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6840 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3760⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1858 108),(R Z6082 u40 40),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7131 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4343,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1124 u85 85) u88 88),(R Z5313 u90 90),(R (R Z1124 u85 85) u88 88),(R (R Z1124 u85 85) u88 88)⟩,⟨(R u108 Z2164 108),(R Z6412 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3337,(R (R Z7736 u28 28) u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4746 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1392,Z5513,Z1392,Z1392⟩,⟨(R u121 Z2548 121),Z6714,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3574⟩,⟨⟨Z605,(R (R Z4861 u12 12) u76 76),Z605,Z605⟩,⟨(R u1 Z1672 1),Z5864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2757,Z6888,Z2757,Z2757⟩,Z3826⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,(R Z6152 u40 40),Z1903,Z1903⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7202,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4415,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5352 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2282 108),(R Z6484 u85 85),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3390⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5602 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2640,(R Z6754 u28 28),Z2640,Z2640⟩,Z3616⟩,⟨⟨Z649,Z4923,Z649,Z649⟩,⟨Z1726,Z5980,Z1726,Z1726⟩,⟨(R u62 Z2792 62),(R Z6927 u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3868⟩,⟨⟨Z887,(R Z5133 u84 84),Z887,Z887⟩,⟨Z1953,Z6212,Z1953,Z1953⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7295 u80 80) u85 85),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4199,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z5218,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6296 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3206 126),(R (R Z7450 u28 28) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4583,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1282 u90 90),(R (R Z5406 u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,Z3471⟩,⟨⟨(R u65 Z428 65),(R (R Z4800 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1566 63),Z5700,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u56 Z2678 56),(R Z6806 u85 85),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3713⟩,⟨⟨(R u7 Z707 7),Z4977,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u43 43),Z6040,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z7063 u40 40),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4264 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z5273,Z1044,Z1044⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6356 u85 85),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,(R (R Z7590 u28 28) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z293,(R (R (R Z4733 u12 12) u76 76) u84 84),Z293,Z293⟩,⟨Z1372,Z5466,Z1372,Z1372⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6656 u40 40),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3534⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4831 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u24 Z1614 24),Z5784,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2720,(R Z6847 u28 28),Z2720,Z2720⟩,Z3775⟩,⟨⟨Z762,(R Z5059 u84 84),Z762,Z762⟩,⟨Z1863,Z6100,Z1863,Z1863⟩,⟨(R u121 Z2953 121),Z7149,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4369,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u88 88),(R (R Z5321 u90 90) u114 114),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6428,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3352,(R (R Z7761 u28 28) u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5519,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2576,(R Z6724 u99 99),Z2576,Z2576⟩,Z3591⟩,⟨⟨Z620,(R (R Z4866 u12 12) u76 76),Z620,Z620⟩,⟨(R u1 Z1678 1),Z5898,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2770 u85 85),Z6893,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z3833⟩,⟨⟨(R u1 Z830 1),(R Z5107 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1914,Z6172,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4067⟩⟩,⟨⟨⟨Z141,Z4443,Z141,Z141⟩,⟨(R u24 Z1193 24),(R Z5359 u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2306,(R Z6533 u28 28),Z2306,Z2306⟩,Z3424⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1485,Z5615,Z1485,Z1485⟩,⟨Z2648,(R Z6759 u40 40),Z2648,Z2648⟩,Z3642⟩,⟨⟨Z653,(R Z4931 u114 114),Z653,Z653⟩,⟨Z1740,Z5996,Z1740,Z1740⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6949 u28 28),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3876⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5149 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1962,Z6226,Z1962,Z1962⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7302 u40 40) u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4221,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,Z5237,Z974,Z974⟩,⟨Z2058,(R Z6316 u80 80),Z2058,Z2058⟩,⟨(R u63 Z3229 63),(R Z7491 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4643,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5423,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 Z2417 63),(R Z6612 u40 40),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3500⟩,⟨⟨Z440,(R (R (R Z4807 u12 12) u76 76) u114 114),Z440,Z440⟩,⟨Z1581,Z5730,Z1581,Z1581⟩,⟨Z2682,Z6812,Z2682,Z2682⟩,Z3737⟩,⟨⟨(R u7 Z716 7),Z4987,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨(R u57 Z2935 57),(R Z7085 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4283 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,Z5290,Z1076,Z1076⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6372,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,Z7609,Z3322,Z3322⟩⟩,⟨⟨Z297,(R (R Z4737 u12 12) u76 76),Z297,Z297⟩,⟨Z1378,(R Z5488 u114 114),Z1378,Z1378⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6682 u40 40),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3550⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4838 u12 12) u76 76),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5826 u114 114),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2732,(R Z6863 u99 99),Z2732,Z2732⟩,Z3782⟩,⟨⟨Z774,(R Z5066 u84 84),Z774,Z774⟩,⟨Z1879,Z6114,Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z7155 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4390,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5333 u90 90),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6442,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3372,(R Z7801 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5561,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2585,(R Z6738 u28 28),Z2585,Z2585⟩,Z3596⟩,⟨⟨Z628,(R (R (R Z4883 u12 12) u76 76) u114 114),Z628,Z628⟩,⟨(R u65 Z1703 65),Z5956,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2777 62),Z6898,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5111 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,(R Z6188 u85 85),Z1922,Z1922⟩,⟨(R u57 Z3022 57),(R Z7254 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4091⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4455,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1203 24),(R (R Z5367 u90 90) u114 114),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6552 u28 28) u40 40),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1498 u85 85),Z5630,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2662 u99 99),(R Z6772 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3649⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4941 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1753,(R Z6004 u99 99),Z1753,Z1753⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6977 u40 40) u85 85),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3880⟩,⟨⟨Z922,(R (R Z5172 u84 84) u114 114),Z922,Z922⟩,⟨(R Z1974 u110 110),Z6244,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3119,(R Z7335 u85 85),Z3119,Z3119⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4232 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z982 24),Z5245,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2078,(R Z6328 u80 80),Z2078,Z2078⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7510 u85 85),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z268,(R Z4676 u114 114),Z268,Z268⟩,⟨Z1358,Z5435,Z1358,Z1358⟩,⟨Z2431,(R Z6632 u99 99),Z2431,Z2431⟩,Z3506⟩,⟨⟨Z460,(R (R Z4816 u12 12) u76 76),Z460,Z460⟩,⟨Z1591,(R Z5741 u114 114),Z1591,Z1591⟩,⟨Z2700,(R (R Z6819 u28 28) u85 85),Z2700,Z2700⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R Z5015 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6072,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u57 Z2941 57),(R Z7102 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4297 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1088 24),(R Z5299 u114 114),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,⟨Z3328,(R (R Z7646 u28 28) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4741 u12 12) u76 76),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1387,(R Z5497 u114 114),Z1387,Z1387⟩,⟨(R u57 Z2516 57),Z6702,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3568⟩,⟨⟨(R u107 Z535 107),(R (R Z4849 u12 12) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5841 u114 114),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2741 u61 61),Z6884,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3806⟩,⟨⟨Z782,(R Z5071 u84 84),Z782,Z782⟩,⟨Z1894,(R Z6130 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z7181 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4400 u114 114),Z88,Z88⟩,⟨(R u7 Z1145 7),(R Z5342 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6464 u85 85),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3384,(R Z7848 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1461,(R Z5572 u114 114),Z1461,Z1461⟩,⟨Z2620,Z6745,Z2620,Z2620⟩,Z3611⟩,⟨⟨Z635,(R (R Z4896 u12 12) u76 76),Z635,Z635⟩,⟨Z1714,Z5968,Z1714,Z1714⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6915,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3862⟩,⟨⟨Z877,(R (R Z5121 u84 84) u114 114),Z877,Z877⟩,⟨Z1934,Z6204,Z1934,Z1934⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7273 u40 40) u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4107⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4523,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1245 57),(R Z5378 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2321 u61 61),Z6572,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3447⟩,⟨⟨Z387,(R (R (R Z4789 u12 12) u76 76) u90 90),Z387,Z387⟩,⟨(R u126 Z1536 126),(R Z5639 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2666,(R Z6791 u80 80),Z2666,Z2666⟩,Z3666⟩,⟨⟨Z686,(R Z4960 u114 114),Z686,Z686⟩,⟨(R Z1761 u114 114),Z6020,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u63 Z2839 63),(R Z7002 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3884⟩,⟨⟨Z942,(R Z5183 u84 84),Z942,Z942⟩,⟨(R u7 Z1990 7),Z6264,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7377 u99 99),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R Z4163 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25699 ok25699)
