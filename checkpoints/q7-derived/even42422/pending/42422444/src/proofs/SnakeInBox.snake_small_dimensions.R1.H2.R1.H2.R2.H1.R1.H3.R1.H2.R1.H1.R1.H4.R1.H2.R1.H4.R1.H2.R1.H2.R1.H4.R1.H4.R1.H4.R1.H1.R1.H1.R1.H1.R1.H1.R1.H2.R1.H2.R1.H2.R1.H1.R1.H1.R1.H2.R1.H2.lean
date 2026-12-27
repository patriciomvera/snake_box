import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105565599039546) (lf 90117) (lf 90117)) (node (lf 12282388627) (lf 8265006136212335362102) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930377) (lf 1103486373316771876) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326231) (lf 7453223284083444187168) (lf 3326231) (lf 3326231))) (node (node (lf 2214731785) (lf 7084324429206577840156) (lf 2214731785) (lf 2214731785)) (node (lf 12819325111) (lf 1035930175990972474) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564909264) (lf 1130534362313244752) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178833) (lf 127556100948030) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397525) (lf 8486529180390187106332) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768159698950) (lf 1035940071595622476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459)) (node (lf 13422362635) (lf 8781623065464292442182) (lf 13422362635) (lf 13422362635))) (node (node (lf 6912663591) (lf 1008900881645305900) (lf 6912663591) (lf 6912663591)) (node (lf 130305886822541) (lf 138002668584968) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775456441) (lf 8781370836397368541204) (lf 136905775456441) (lf 136905775456441)) (lf 1026940568519524363))) (node (node (node (lf 872488965) (lf 125357211287616) (lf 872488965) (lf 872488965)) (node (lf 105015642841239) (lf 981884780365381686) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126021967331868874) (lf 1130512369530224682) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309863) (lf 127555161325604) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 7527091322972686172188) (lf 12013756563) (lf 12013756563)) (node (lf 106115288670369) (lf 1008911876090413120) (lf 106115288670369) (lf 106115288670369)) (node (lf 1035953273856082082) (lf 101165404733448) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375461) (lf 936853188446388286) (lf 3375461) (lf 3375461))) (node (node (lf 4228128799) (lf 7379517379178834346028) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852041) (lf 1035953265466703956) (lf 48933703852041) (lf 48933703852041)) (node (lf 24696963152) (lf 6124994649384040972300) (lf 24696963152) (lf 24696963152)) (lf 918828887084204043)) (node (node (lf 12550758563) (lf 102261695397940) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 1130525561656688652) (lf 1712209) (lf 1712209)) (node (lf 2105589) (lf 891813891221798932) (lf 2105589) (lf 2105589)) (lf 105563585773596))) (node (node (node (lf 188423) (lf 123158993305676) (lf 188423) (lf 188423)) (node (lf 34638576050203) (lf 1026920777712959542) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 138002669371472) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 7969930278730879074340) (lf 3424565) (lf 3424565))) (node (node (lf 10256777044239291965446) (lf 8043645193033766928412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 918844282260521032) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 12349472776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408241) (lf 127556637884486) (lf 3408241) (lf 3408241))) (node (node (lf 15033958561) (lf 864785692092792876) (lf 15033958561) (lf 15033958561)) (node (lf 1044953874766045380) (lf 1008926170412744794) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2023603) (lf 7453205258689818394636) (lf 2023603) (lf 2023603)) (lf 102260353220619)) (node (node (lf 97318390243469) (lf 119852807913524) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1130534358286712852) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 101166882144278) (lf 3162371) (lf 3162371)) (lf 11543412780))) (node (node (node (lf 112710479093893) (lf 868438) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953559213) (lf 918836585679126586) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 1130512370872401982) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 1071957877524906022) (lf 3522881) (lf 3522881))) (node (node (lf 120409073868947) (lf 85767679016988) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 1026932871938080844) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805189808295) (lf 891820483057057800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473785) (lf 8191327250706466537534) (lf 3473785) (lf 3473785))) (node (node (lf 3557072931) (lf 1026915279752036396) (lf 3557072931) (lf 3557072931)) (node (lf 44535388921869) (lf 137999044263944) (lf 44535388921869) (lf 44535388921869)) (node (lf 974935) (lf 7453367388276404027404) (lf 974935) (lf 974935)) (lf 112155958018059)) (node (node (lf 1400999) (lf 1026943867054456884) (lf 1400999) (lf 1400999)) (node (lf 52232641372183) (lf 1130507970409906202) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301)) (lf 15301640244)))) (node (node (node (node (lf 286739) (lf 12482953274) (lf 286739) (lf 286739)) (node (lf 169328347856932) (lf 900819986669961270) (lf 169328347856932) (lf 169328347856932)) (node (lf 16644776136) (lf 134701986922534) (lf 16644776136) (lf 16644776136)) (node (lf 3277083) (lf 7453250305681208459296) (lf 3277083) (lf 3277083))) (node (node (lf 1543675923) (lf 8264916049926136627228) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028256) (lf 918839882737614912) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 666609712007053320) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 127556503601220) (lf 3473749) (lf 3473749))) (node (node (lf 103914386186389) (lf 9150620974244193681436) (lf 103914386186389) (lf 103914386186389)) (node (lf 15436677319) (lf 125351037157460) (lf 15436677319) (lf 15436677319)) (node (lf 1630361895557480490) (lf 6272559594774731063308) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 868363) (lf 1044953874765119568) (lf 868363) (lf 868363))) (node (node (lf 126456052375714) (lf 1035922479409578028) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062962225558880396) (lf 16443572232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956054201) (lf 7969732111551181389844) (lf 141303956054201) (lf 141303956054201)) (lf 1117012562409111563))) (node (node (node (lf 1409392645) (lf 112163608428616) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925158) (lf 100062672355382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1130534359763107882) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522857) (lf 936849888569327652) (lf 3522857) (lf 3522857))) (node (node (lf 46732801187861) (lf 8486322014807327686684) (lf 46732801187861) (lf 46732801187861)) (node (lf 7121298999747529801888) (lf 981890278997311552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1603336999258325028) (lf 101166075904008) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539301) (lf 1071961177267748926) (lf 3539301) (lf 3539301))) (node (node (lf 6375596059) (lf 8043600165833586163756) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013063) (lf 136347495776340) (lf 119311039013063) (lf 119311039013063)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947)) (lf 1035922479140667403)) (node (node (lf 1351104630041640972) (lf 981890277923356724) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510223433) (lf 1103469879568367636) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 1071957876316946452) (lf 2007229) (lf 2007229)) (lf 10469687324))) (node (node (node (lf 4899086345) (lf 136353133035596) (lf 4899086345) (lf 4899086345)) (node (lf 1414162721943142426) (lf 864793388808405050) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087639) (lf 16443572400) (lf 6376087639) (lf 6376087639)) (node (lf 3424567) (lf 101166882275366) (lf 3424567) (lf 3424567))) (node (node (lf 12215050386) (lf 900805693018800156) (lf 12215050386) (lf 12215050386)) (node (lf 15235342531) (lf 109958277005384) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 15570698248) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539313) (lf 127557308973136) (lf 3539313) (lf 3539313))) (node (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1035947768177016922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795)) (lf 918839882200645643)) (node (node (lf 103915460010125) (lf 7114227764) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860928987282) (lf 134701986791446) (lf 119860928987282) (lf 119860928987282)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163)) (lf 125355869110316))) (node (node (node (lf 112160656171140) (lf 14630600794) (lf 112160656171140) (lf 112160656171140)) (node (lf 35738356244535) (lf 1026922976333430842) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 138004280098878) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 7969885243834116915238) (lf 3342661) (lf 3342661))) (node (node (lf 119859250946194) (lf 1035913683047972892) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907571875973) (lf 1008918473160179788) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 127556502716424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3219847) (lf 7674755369545411149892) (lf 3219847) (lf 3219847))) (node (node (lf 6778429477) (lf 981879282807259180) (lf 6778429477) (lf 6778429477)) (node (lf 44535388872717) (lf 137999849668616) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 7969903243938975268876) (lf 7986667575) (lf 7986667575)) (lf 112157300195339)) (node (node (lf 1958055) (lf 136347495776308) (lf 1958055) (lf 1958055)) (node (lf 53332287348821) (lf 1130534358689366042) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 7674611231267590848538) (lf 3211535) (lf 3211535)) (lf 102266795671606)))) (node (node (node (node (lf 1204357) (lf 12483117114) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 900819988146356278) (lf 1499191) (lf 1499191)) (node (lf 6107521051) (lf 1130507971215212582) (lf 6107521051) (lf 6107521051)) (node (lf 3211553) (lf 828753601907441700) (lf 3211553) (lf 3211553))) (node (node (lf 1812127763) (lf 819740897712701468) (lf 1812127763) (lf 1812127763)) (node (lf 106115691421857) (lf 8486421113790339317824) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181492323) (lf 693635708220506120) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 127556637818950) (lf 3178841) (lf 3178841))) (node (node (lf 103914386137229) (lf 864785690750517292) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 1026940568519524436) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307430383788) (lf 7231790286609372577804) (lf 130307430383788) (lf 130307430383788)) (lf 1035913683047514123)) (node (node (lf 19864518664) (lf 100061329932340) (lf 19864518664) (lf 19864518664)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 9445854497302812229816) (lf 1044926382947483668) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1117018059967332363))) (node (node (node (lf 4630683653) (lf 123158724870216) (lf 4630683653) (lf 4630683653)) (node (lf 9076653868811560468630) (lf 1035927976699150390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745501) (lf 138001461411902) (lf 745501) (lf 745501)) (node (lf 3309867) (lf 7231979450987862016036) (lf 3309867) (lf 3309867))) (node (node (lf 85771907383428) (lf 837755298369716252) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933327044768) (lf 9150593972437638709312) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307497681061) (lf 972867685371379720) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457383) (lf 972885284000301124) (lf 3457383) (lf 3457383))) (node (node (lf 1318945) (lf 7084387488397454164012) (lf 1318945) (lf 1318945)) (node (lf 128107132035269) (lf 1026943867054456918) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023669) (lf 7305604284502109274124) (lf 2023669) (lf 2023669)) (lf 105557411659787)) (node (node (lf 164929764360204) (lf 105560230330420) (lf 164929764360204) (lf 164929764360204)) (node (lf 123159329734856) (lf 134701986775060) (lf 123159329734856) (lf 123159329734856)) (node (lf 210014640652382) (lf 1044949472692011028) (lf 210014640652382) (lf 210014640652382)) (lf 126454307012636))) (node (node (node (lf 352267) (lf 15301640276) (lf 352267) (lf 352267)) (node (lf 9224227824150620029098) (lf 9150449853951027707962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15034212570) (lf 138001461477438) (lf 15034212570) (lf 15034212570)) (node (lf 3473723) (lf 855785095410728998) (lf 3473723) (lf 3473723))) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530236715075) (lf 1035937872303800392) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108608643271) (lf 111063023042568) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473779) (lf 1071975470918910040) (lf 3473779) (lf 3473779))) (node (node (lf 15235063971) (lf 8043681230626878980140) (lf 15235063971) (lf 15235063971)) (node (lf 119860459299010) (lf 1035951066711900256) (lf 119860459299010) (lf 119860459299010)) (node (lf 2040053) (lf 8191120057635816423436) (lf 2040053) (lf 2040053)) (lf 105560230330379)) (node (node (lf 8707655931444491223180) (lf 125351037157428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973385237) (lf 1103500666028621846) (lf 5973385237) (lf 5973385237)) (node (lf 3383707) (lf 7305766419586253045782) (lf 3383707) (lf 3383707)) (lf 12214255668))) (node (node (node (lf 253969) (lf 136354475212896) (lf 253969) (lf 253969)) (node (lf 34638576148511) (lf 8412697184591615311930) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179297) (lf 1130514570432561222) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260743) (lf 7969876238833885413418) (lf 3260743) (lf 3260743))) (node (node (lf 2214830107) (lf 1035913683047989276) (lf 2214830107) (lf 2214830107)) (node (lf 1026930679425286276) (lf 8486484170782192386124) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659657) (lf 127556636950536) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408255) (lf 1044949475913236548) (lf 3408255) (lf 3408255))) (node (node (lf 94569074278532) (lf 94565114232876) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 16845766664) (lf 130306155323595) (lf 130306155323595)) (node (lf 136356019617974) (lf 7231817312605183361044) (lf 136356019617974) (lf 136356019617974)) (lf 125351037141003)) (node (node (lf 12886352044) (lf 8264979114614571089974) (lf 12886352044) (lf 12886352044)) (node (lf 66526963769431) (lf 138000521756704) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 882806692369694746) (lf 3178773) (lf 3178773)) (lf 12214501430)))) (node (node (node (node (lf 1597587) (lf 12885590080) (lf 1597587) (lf 1597587)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 1130534359494672422) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 891809494249029668) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 1026906483658752028) (lf 14161191059) (lf 14161191059)) (node (lf 141300197744801) (lf 1026926274868314176) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789635) (lf 127553281097736) (lf 15369789635) (lf 15369789635)) (node (lf 3178845) (lf 1071975470382039128) (lf 3178845) (lf 3178845))) (node (node (lf 846763051944411276) (lf 1008900880973856812) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166964745) (lf 1026943867054456916) (lf 48933166964745) (lf 48933166964745)) (node (lf 909415) (lf 7969660049559096819724) (lf 909415) (lf 909415)) (lf 94561490010123)) (node (node (lf 10994736873683535806474) (lf 100062672109620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449731147) (lf 134702523580428) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 972874286468104212) (lf 2056379) (lf 2056379)) (lf 94568469331996))) (node (node (node (lf 11074183301) (lf 136352864600136) (lf 11074183301) (lf 11074183301)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 696397) (lf 138001998282822) (lf 696397) (lf 696397)) (node (lf 3457325) (lf 7674737337554715590692) (lf 3457325) (lf 3457325))) (node (node (lf 10470203524) (lf 837755299711893532) (lf 10470203524) (lf 10470203524)) (node (lf 5033730115) (lf 1116998268758081600) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 891803990382395400) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457387) (lf 909835988728627270) (lf 3457387) (lf 3457387))) (node (node (lf 10625756967207516209168) (lf 8264979109117012951084) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 972891882211819716) (lf 125351439925334) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007219) (lf 6051252709085342334988) (lf 2007219) (lf 2007219)) (lf 1116992771199516683)) (node (node (lf 95119232770189) (lf 112155823800372) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097864) (lf 1103486372243030036) (lf 15034097864) (lf 15034097864)) (node (lf 17249018081) (lf 7969732112650693017622) (lf 17249018081) (lf 17249018081)) (lf 102266124582956))) (node (node (node (lf 80999653353768227677749252) (lf 14630469718) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9224227823600260169882) (lf 918836584202731578) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338137) (lf 134704671424600) (lf 6510338137) (lf 6510338137)) (node (lf 3375425) (lf 936849888703545382) (lf 3375425) (lf 3375425))) (node (node (lf 85232590957989897410068490) (lf 8412634117704157593628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1008916274808094792) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288199) (lf 15570763784) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375481) (lf 1044942878440718398) (lf 3375481) (lf 3375481))) (node (node (lf 12013887651) (lf 918828889097732140) (lf 12013887651) (lf 12013887651)) (node (lf 14631395522) (lf 134700106678280) (lf 14631395522) (lf 14631395522)) (node (lf 8121147495) (lf 909828289194442764) (lf 8121147495) (lf 8121147495)) (lf 109956934729735)) (node (node (lf 1450155) (lf 1008926169741606964) (lf 1450155) (lf 1450155)) (node (lf 52232775721031) (lf 1130494776270176282) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7305631313796454940698) (lf 3260681) (lf 3260681)) (lf 688180))) (node (node (node (lf 9961593097067841011718) (lf 15435907174) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11732417495893935570974) (lf 8412724206189379584058) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 141302345441489) (lf 1130517869235929162) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195211) (lf 114361558761552) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 8412724189696705167388) (lf 18143888187405) (lf 18143888187405)) (node (lf 56629748359235) (lf 8486511192379956658252) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542600) (lf 127557845057544) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539327) (lf 1044957172494745668) (lf 3539327) (lf 3539327))) (node (node (lf 1026915284114751620) (lf 981879283881033772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 138001460477960) (lf 130305886871693) (lf 130305886871693)) (node (lf 206716307161176) (lf 828750302298767380) (lf 206716307161176) (lf 206716307161176)) (lf 119852807929867)) (node (node (lf 3557187603) (lf 7379562420672666271798) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 134701986906148) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 8781541976481743814682) (lf 3211543) (lf 3211543)) (lf 125356540198966))))) (node (node (node (node (node (lf 155655) (lf 109963645616186) (lf 155655) (lf 155655)) (node (lf 12550824099) (lf 8486367065097252634678) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007624) (lf 134705745002532) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162395) (lf 7969732118148251156512) (lf 3162395) (lf 3162395))) (node (node (lf 5435957257) (lf 7527046286976412385308) (lf 5435957257) (lf 5435957257)) (node (lf 105565935583414) (lf 900825484228100160) (lf 105565935583414) (lf 105565935583414)) (node (lf 1153045214564909216) (lf 134705745428568) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211601) (lf 891820490170613828) (lf 3211601) (lf 3211601))) (node (node (lf 88521223397517) (lf 1026906484061798428) (lf 88521223397517) (lf 88521223397517)) (node (lf 13423403202) (lf 1117004865827848268) (lf 13423403202) (lf 13423403202)) (node (lf 1630363545429098570) (lf 5903624713299868942348) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 13690830859) (lf 1071984267951456326) (lf 13690830859) (lf 13690830859))) (node (node (lf 10847144912192639614982) (lf 9150593961442522431532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062963875027697860) (lf 134704670638088) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905775325369) (lf 792723704303091732) (lf 136905775325369) (lf 136905775325369)) (lf 1035947767908483083))) (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (node (lf 105015642742935) (lf 1008906378532257846) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868826) (lf 1130514568553513002) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3408169) (lf 1071953479344177188) (lf 3408169) (lf 3408169))) (node (node (lf 14161240211) (lf 819740899725983772) (lf 14161240211) (lf 14161240211)) (node (lf 141300197695665) (lf 8265123235300205346880) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 127553683800072) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 972881985465417790) (lf 3391845) (lf 3391845))) (node (node (lf 6375612447) (lf 7527091331768779194412) (lf 6375612447) (lf 6375612447)) (node (lf 114912455614661) (lf 125351439925332) (lf 114912455614661) (lf 114912455614661)) (node (lf 3014766) (lf 6272568601973985820684) (lf 3014766) (lf 3014766)) (lf 94563637493771)) (node (node (lf 102266125508770) (lf 900825483422728244) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465225) (lf 1130534357749841932) (lf 5436465225) (lf 5436465225)) (node (lf 2105581) (lf 936849887495585812) (lf 2105581) (lf 2105581)) (lf 109961632350236))) (node (node (node (lf 319495) (lf 125358016593996) (lf 319495) (lf 319495)) (node (lf 1414164371814629418) (lf 1116992771199942710) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 134704671359064) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473717) (lf 1044949473765752868) (lf 3473717) (lf 3473717))) (node (node (lf 84023517546408279781031942) (lf 8265006121918684200988) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 109956934828104) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041038983332) (lf 107763951239176) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3441009) (lf 1071965575314260038) (lf 3441009) (lf 3441009))) (node (node (lf 123158188531868) (lf 8043645201829859950636) (lf 123158188531868) (lf 123158188531868)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 7969714092754625363980) (lf 2056419) (lf 2056419)) (lf 1035930175722176523)) (node (node (lf 130304007577765) (lf 123151745450036) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151123) (lf 1130488178931875862) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 891809493309505558) (lf 3187075) (lf 3187075)) (lf 11543429164))) (node (node (node (lf 112711552835717) (lf 16643981398) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559197) (lf 102260353433658) (lf 12953559197) (lf 12953559197)) (node (lf 6510288977) (lf 1130514569895690302) (lf 6510288977) (lf 6510288977)) (node (lf 3547567) (lf 7305793449980110340134) (lf 3547567) (lf 3547567))) (node (node (lf 102265051635858) (lf 981870486714220572) (lf 102265051635858) (lf 102265051635858)) (node (lf 125907571876035) (lf 1035940071327039564) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 909834881834975240) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506553) (lf 7674737355146901635140) (lf 3506553) (lf 3506553))) (node (node (lf 3557138469) (lf 1035922479140995116) (lf 3557138469) (lf 3557138469)) (node (lf 42336231399437) (lf 134700912082952) (lf 42336231399437) (lf 42336231399437)) (node (lf 974903) (lf 8191246158425383026700) (lf 974903) (lf 974903)) (lf 981896874993221643)) (node (node (lf 1564843) (lf 123152416636980) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151174) (lf 1130512368456482842) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 7231889373497756303386) (lf 3260685) (lf 3260685)) (lf 15435874356)))) (node (node (node (node (lf 548883) (lf 119859250413626) (lf 548883) (lf 548883)) (node (lf 169328347856916) (lf 900819986804178998) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 138000521805862) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 127555161292832) (lf 3293467) (lf 3293467))) (node (node (lf 1812111379) (lf 8412490002516081475612) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028256) (lf 918839882871832640) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 693631310173929480) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 1071964475265761348) (lf 3490133) (lf 3490133))) (node (node (lf 103914386186381) (lf 1116978477548781596) (lf 103914386186381) (lf 103914386186381)) (node (lf 15436669122) (lf 7114244180) (lf 15436669122) (lf 15436669122)) (node (lf 15906676941) (lf 792714907673067532) (lf 15906676941) (lf 15906676941)) (node (lf 774704900767711243) (lf 1044957173300052048) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 2617548809) (lf 1116987273641803820) (lf 2617548809) (lf 2617548809)) (node (lf 1062963875027648652) (lf 16846225416) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136904835801273) (lf 1044925283435839508) (lf 136904835801273) (lf 136904835801273)) (lf 1035951066443415563))) (node (node (node (lf 2483134469) (lf 13422461000) (lf 2483134469) (lf 2483134469)) (node (lf 9076653869361651925142) (lf 1116992771199762486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794715) (lf 16443179184) (lf 794715) (lf 794715)) (node (lf 3162411) (lf 972878685588357156) (lf 3162411) (lf 3162411))) (node (node (lf 10182836931262867980292) (lf 7379535384781250838556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9445602264933595545776) (lf 9150566950839874437184) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 195719848296484) (lf 855774093314916360) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359079) (lf 891820490707484740) (lf 3359079) (lf 3359079))) (node (node (lf 4228112407) (lf 8264961094718503436332) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035271) (lf 1008926169741606998) (lf 128107132035271) (lf 128107132035271)) (node (lf 974899) (lf 6272586616372495335436) (lf 974899) (lf 974899)) (lf 94565113888779)) (node (node (lf 164929764409380) (lf 1008911876090232884) (lf 164929764409380) (lf 164929764409380)) (node (lf 5436416017) (lf 1130491477332590612) (lf 5436416017) (lf 5436416017)) (node (lf 1941693) (lf 1044939577087213588) (lf 1941693) (lf 1941693)) (lf 119857237147676))) (node (node (node (lf 9740205138888510980100) (lf 704596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015911276699) (lf 8043645209526441345082) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054863) (lf 16846225584) (lf 6376054863) (lf 6376054863)) (node (lf 3359035) (lf 891809494383247398) (lf 3359035) (lf 3359035))) (node (node (lf 1491095) (lf 900805693153017884) (lf 1491095) (lf 1491095)) (node (lf 14161633475) (lf 981894675970048072) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 104465953177608) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359091) (lf 1071971072872398928) (lf 3359091) (lf 3359091))) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 1117012562409242714) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 8191102043237306908684) (lf 1859763) (lf 1859763)) (lf 105558753935371)) (node (node (lf 130303739076749) (lf 136347495596084) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385299) (lf 138000521674774) (lf 5973385299) (lf 5973385299)) (node (lf 3449251) (lf 936849887629803542) (lf 3449251) (lf 3449251)) (lf 126455380754476))) (node (node (node (lf 112161729912964) (lf 136354072559706) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362592315) (lf 102261695610938) (lf 4362592315) (lf 4362592315)) (node (lf 12986944728738332016672) (lf 1130534361105285182) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162439) (lf 1071984265803972646) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 85769021194268) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 1035940071327055948) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266164902) (lf 1071964470836232200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3416479) (lf 7969903274725300846660) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 1008900880974135340) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436448781) (lf 134701583253512) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 8781650055176219508748) (lf 16712130791) (lf 16712130791)) (lf 1117004865827602443)) (node (node (lf 1958079) (lf 7379535399074901999670) (lf 1958079) (lf 1958079)) (node (lf 48934106603593) (lf 1103472079396962336) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 7969759136447480545306) (lf 3244303) (lf 3244303)) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 136351925076026) (lf 1335429) (lf 1335429)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 1130514568285077542) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244321) (lf 792727003911766052) (lf 3244321) (lf 3244321))) (node (node (lf 10134659219) (lf 918820090991247388) (lf 10134659219) (lf 10134659219)) (node (lf 106115691389105) (lf 105558888316992) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 720657306387382280) (lf 7181459523) (lf 7181459523)) (node (lf 3227993) (lf 1071965574777389126) (lf 3227993) (lf 3227993))) (node (node (lf 720662262378037388) (lf 94563637559340) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 1035947767908483156) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 7305577262904345001996) (lf 1957999) (lf 1957999)) (lf 85769020735499)) (node (node (lf 1400875) (lf 981884780365135924) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1130496974353940492) (lf 7449747535) (lf 7449747535)) (node (lf 9187586568371679461560) (lf 7453250299084138692628) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 126450951569419))) (node (node (node (lf 10000375941) (lf 125357748158536) (lf 10000375941) (lf 10000375941)) (node (lf 136902151184567) (lf 1116992771199778870) (lf 136902151184567) (lf 136902151184567)) (node (lf 794709) (lf 134703329181764) (lf 794709) (lf 794709)) (node (lf 3375405) (lf 7969849213937586257956) (lf 3375405) (lf 3375405))) (node (node (lf 10470203538) (lf 8043618171436002656284) (lf 10470203538) (lf 10470203538)) (node (lf 9445602263833815416992) (lf 8486529200181396406336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307766132933) (lf 127554354970632) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359083) (lf 999906881764573252) (lf 3359083) (lf 3359083))) (node (node (lf 10625612834976808796176) (lf 7379535393577343860780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107668906181) (lf 1035951066443415638) (lf 128107668906181) (lf 128107668906181)) (node (lf 2056437) (lf 7453178237092054122508) (lf 2056437) (lf 2056437)) (lf 126450682724363)) (node (node (lf 97318390292645) (lf 1116998268757737524) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329734856) (lf 138000521658388) (lf 123159329734856) (lf 123159329734856)) (node (lf 210014640652350) (lf 1044953870738587668) (lf 210014640652350) (lf 210014640652350)) (lf 10469851164))) (node (node (node (lf 614411) (lf 15435874388) (lf 614411) (lf 614411)) (node (lf 9224227824150620029082) (lf 900822185693216826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1835231) (lf 134703329247300) (lf 1835231) (lf 1835231)) (node (lf 3522875) (lf 882806693175001126) (lf 3522875) (lf 3522875))) (node (node (lf 85231410240267290920763402) (lf 918820091528314908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 109958277021768) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 114361557975048) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506547) (lf 1071978769453793374) (lf 3506547) (lf 3506547))) (node (node (lf 11476983971) (lf 900814490588217388) (lf 11476983971) (lf 11476983971)) (node (lf 13691871426) (lf 1117015860944126048) (lf 13691871426) (lf 13691871426)) (node (lf 2007269) (lf 909823891147931660) (lf 2007269) (lf 2007269)) (lf 1116998268757737483)) (node (node (lf 8707709976289488486540) (lf 126450683002932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 1130525562327777302) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761)) (lf 12482723892))) (node (node (node (lf 647185) (lf 126459138850916) (lf 647185) (lf 647185)) (node (lf 4228341815) (lf 8486484160886587736122) (lf 4228341815) (lf 4228341815)) (node (lf 141302345490641) (lf 1130525565549002822) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293511) (lf 104465954111550) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 1116978477548617756) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 981896876067078220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 127556905418760) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441023) (lf 8781587035567761784900) (lf 3441023) (lf 3441023))) (node (node (lf 125355869642914) (lf 8265123224305089069100) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 16443179016) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929)) (lf 126450682986507)) (node (node (lf 1466419) (lf 8412553067204515938358) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 134702523744288) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 891813891624452122) (lf 3195157) (lf 3195157)) (lf 12214517814)))) (node (node (node (node (lf 1597603) (lf 12885606464) (lf 1597603) (lf 1597603)) (node (lf 105015777091751) (lf 8412634131997808754742) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 134701986955306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 909823892758544420) (lf 3211559) (lf 3211559))) (node (node (lf 10403111059) (lf 1035913683047710748) (lf 10403111059) (lf 10403111059)) (node (lf 106115557171377) (lf 105560230494272) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 96767089754120) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 130857454403694) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413179532) (lf 1116987273641361452) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 48933703852101) (lf 1035951066443415636) (lf 48933703852101) (lf 48933703852101)) (node (lf 909391) (lf 8191020978444014092300) (lf 909391) (lf 909391)) (lf 819749693805658123)) (node (node (lf 10994736881380117200906) (lf 1116992771199516724) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6375989319) (lf 1130507969470382092) (lf 6375989319) (lf 6375989319)) (node (lf 2105595) (lf 127555161194516) (lf 2105595) (lf 2105595)) (lf 10469408796))) (node (node (node (lf 13221666949) (lf 13690896460) (lf 13221666949) (lf 13221666949)) (node (lf 16644513974) (lf 8412724203990356328502) (lf 16644513974) (lf 16644513974)) (node (lf 696349) (lf 134703731834954) (lf 696349) (lf 696349)) (node (lf 3522861) (lf 7969885242734605287460) (lf 3522861) (lf 3522861))) (node (node (lf 1237015) (lf 9150422815860589019164) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 918844280784126024) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 972868784883023880) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3539307) (lf 936857586492899398) (lf 3539307) (lf 3539307))) (node (node (lf 123708011454621) (lf 8412553061706957799468) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476249747652) (lf 126450951569494) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2056439) (lf 828750301761896460) (lf 2056439) (lf 2056439)) (lf 864793387331960843)) (node (node (lf 130303739125925) (lf 981896874993221684) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 1103489670777962516) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 1044925283570057238) (lf 17249018049) (lf 17249018049)) (lf 105564659515436))) (node (node (node (lf 81000833945388945089052676) (lf 15033172054) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953559227) (lf 8265060181606887161914) (lf 12953559227) (lf 12953559227)) (node (lf 6510338129) (lf 16443572408) (lf 6510338129) (lf 6510338129)) (node (lf 3408193) (lf 972878685722574886) (lf 3408193) (lf 3408193))) (node (node (lf 102814874558611) (lf 8486421093999130017820) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926090784102505085681668) (lf 1035937872572366920) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 130854232637448) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408249) (lf 7969885257028256448574) (lf 3408249) (lf 3408249))) (node (node (lf 15235113123) (lf 94563772039212) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 137998641561608) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 936849886958714892) (lf 8121147479) (lf 8121147479)) (lf 109956934729739)) (node (node (lf 1450151) (lf 1035947767908483124) (lf 1450151) (lf 1450151)) (node (lf 52232775720983) (lf 1130496975293464602) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 7969714100451206758426) (lf 3326217) (lf 3326217)) (lf 704564))) (node (node (node (lf 1140957193) (lf 16643981418) (lf 1140957193) (lf 1140957193)) (node (lf 106115691405495) (lf 1008908578226700346) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709622460577) (lf 1130525565817438282) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244363) (lf 118759605272664) (lf 3244363) (lf 3244363))) (node (node (lf 2214830101) (lf 8486511165991677591580) (lf 2214830101) (lf 2214830101)) (node (lf 56630687899719) (lf 1008918473831350348) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 127558247759880) (lf 136355080093896) (lf 136355080093896)) (node (lf 10469212171) (lf 7969930297422576746566) (lf 10469212171) (lf 10469212171))) (node (node (lf 125355869642884) (lf 9150566939844758159404) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323589) (lf 138001863180296) (lf 130306155323589) (lf 130306155323589)) (node (lf 25233924184) (lf 7231844334202947633172) (lf 25233924184) (lf 25233924184)) (lf 125351037157387)) (node (node (lf 3959873587) (lf 864791189650931766) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 138000521789476) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 1044949473094664218) (lf 3227927) (lf 3227927)) (lf 126456051843126))))) (node (node (node (node (node (lf 155659) (lf 112162668904506) (lf 155659) (lf 155659)) (node (lf 12550824083) (lf 9150449851752004452406) (lf 12550824083) (lf 12550824083)) (node (lf 15034163400) (lf 1130534359360454692) (lf 15034163400) (lf 15034163400)) (node (lf 3195163) (lf 1044925284241145888) (lf 3195163) (lf 3195163))) (node (node (lf 5436088337) (lf 774704903452196892) (lf 5436088337) (lf 5436088337)) (node (lf 1581121) (lf 900825484362317888) (lf 1581121) (lf 1581121)) (node (lf 1153045214564843680) (lf 1130534363252768862) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244369) (lf 936856486444400708) (lf 3244369) (lf 3244369))) (node (node (lf 103914654638235) (lf 9150611967044938924060) (lf 103914654638235) (lf 103914654638235)) (node (lf 126457260597442) (lf 119852807929940) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630363545429098538) (lf 6051198665889813790732) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 688139) (lf 8191291228506517274698) (lf 688139) (lf 688139))) (node (node (lf 127005875298467) (lf 1026915280154820652) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 138003205521416) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956185305) (lf 828752501322055700) (lf 141303956185305) (lf 141303956185305)) (lf 119853881704455))) (node (node (node (lf 2483101701) (lf 12885770304) (lf 2483101701) (lf 2483101701)) (node (lf 135802505322647) (lf 1026920777310175286) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331803290) (lf 1130517867088445482) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424553) (lf 855785095276511268) (lf 3424553) (lf 3424553))) (node (node (lf 1220629) (lf 8264961085922410414108) (lf 1220629) (lf 1220629)) (node (lf 141300197695649) (lf 8412697187890150195264) (lf 141300197695649) (lf 141300197695649)) (node (lf 195719848542276) (lf 738678302235164680) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424613) (lf 999903583229689918) (lf 3424613) (lf 3424613))) (node (node (lf 2080595991) (lf 819749695819005996) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125765) (lf 1117018059967332436) (lf 119310502125765) (lf 119310502125765)) (node (lf 24696963152) (lf 7305586270103599759372) (lf 24696963152) (lf 24696963152)) (lf 981879282806915083)) (node (node (lf 1417261) (lf 105558753935412) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 1103464382010146836) (lf 5436448841) (lf 5436448841)) (node (lf 2105533) (lf 999900282278887444) (lf 2105533) (lf 2105533)) (lf 112160655638556))) (node (node (node (lf 581639) (lf 126457528238156) (lf 581639) (lf 581639)) (node (lf 1414164371814629402) (lf 7527136375461634375738) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338139) (lf 134705074012254) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 1071984265669754916) (lf 3522869) (lf 3522869))) (node (node (lf 12215050386) (lf 8486367050803601473564) (lf 12215050386) (lf 12215050386)) (node (lf 13624729795) (lf 981894675970031688) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 108863462883336) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 936859785516154954) (lf 3457393) (lf 3457393))) (node (node (lf 1335331) (lf 8265006130714777223212) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 1026940568922259546) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 792723703766220812) (lf 2056403) (lf 2056403)) (lf 102261695397899)) (node (node (lf 103915728511117) (lf 125351037141044) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 999895884366594070) (lf 3195139) (lf 3195139)) (lf 119858310889516))) (node (node (node (lf 112711552966797) (lf 123159932829786) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992669) (lf 981886979388637242) (lf 12684992669) (lf 12684992669)) (node (lf 6510288929) (lf 1130517868430622782) (lf 6510288929) (lf 6510288929)) (node (lf 3195205) (lf 7674728331454972461094) (lf 3195205) (lf 3195205))) (node (node (lf 119857237680274) (lf 1008892084881096732) (lf 119857237680274) (lf 119857237680274)) (node (lf 125907840311491) (lf 112157300260940) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 936856480001851400) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539321) (lf 7969885260326791331908) (lf 3539321) (lf 3539321))) (node (node (lf 6778363941) (lf 94565114216492) (lf 6778363941) (lf 6778363941)) (node (lf 5167996941) (lf 134701180551176) (lf 5167996941) (lf 5167996941)) (node (lf 7986798679) (lf 8781541968785162420236) (lf 7986798679) (lf 7986798679)) (lf 1026932871938015243)) (node (node (lf 1958059) (lf 1117015860944044084) (lf 1958059) (lf 1958059)) (node (lf 103367511432038939215151126) (lf 1130514567479771162) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 7305676349792728727578) (lf 3326221) (lf 3326221)) (lf 868404)))) (node (node (node (node (lf 548899) (lf 125356808634426) (lf 548899) (lf 548899)) (node (lf 1387137825643986964) (lf 8043681236124437119030) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087627) (lf 134702523793446) (lf 6376087627) (lf 6376087627)) (node (lf 3326235) (lf 855785095008075808) (lf 3326235) (lf 3326235))) (node (node (lf 3422724115) (lf 8486276978811053899804) (lf 3422724115) (lf 3422724115)) (node (lf 21475368992) (lf 8043699256020504772672) (lf 21475368992) (lf 21475368992)) (node (lf 7181475939) (lf 720652908340805640) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 972886382975057990) (lf 3424599) (lf 3424599))) (node (node (lf 88521223348365) (lf 819749693805723692) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 136347495612500) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 828743704692031500) (lf 15906676909) (lf 15906676909)) (node (lf 864776894657298443) (lf 1044957173836922968) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 19864535076) (lf 900819985864507444) (lf 19864535076) (lf 19864535076)) (node (lf 5436465227) (lf 138004682096648) (lf 5436465227) (lf 5436465227)) (node (lf 9445854497302812360920) (lf 792724803814735892) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1035953265466703883))) (node (node (node (lf 4630618117) (lf 13422477384) (lf 4630618117) (lf 4630618117)) (node (lf 9076626847213796245654) (lf 1008906378532274230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745557) (lf 16845832368) (lf 745557) (lf 745557)) (node (lf 3195179) (lf 999900283352629284) (lf 3195179) (lf 3195179))) (node (node (lf 10182981046450943836164) (lf 7527109337371195686940) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9445602264933595545760) (lf 8412724209487914467392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474425541) (lf 891802890870751240) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408231) (lf 909834889216999492) (lf 3408231) (lf 3408231))) (node (node (lf 6375596055) (lf 8412535047308448284716) (lf 6375596055) (lf 6375596055)) (node (lf 128107668906183) (lf 119853881704534) (lf 128107668906183) (lf 128107668906183)) (node (lf 811059) (lf 792718206208000012) (lf 811059) (lf 811059)) (lf 1116987273641295883)) (node (node (lf 164929764409356) (lf 1026926274868150324) (lf 164929764409356) (lf 164929764409356)) (node (lf 101553310987325458780586000) (lf 1103472078591655956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058959936815292) (lf 1044942875622146068) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 123155772080156))) (node (node (node (lf 106507) (lf 14630469716) (lf 106507) (lf 106507)) (node (lf 105015911211163) (lf 8265006138411358617658) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034212570) (lf 134706147754094) (lf 15034212570) (lf 15034212570)) (node (lf 3391803) (lf 972874287676063782) (lf 3391803) (lf 3391803))) (node (node (lf 12215050386) (lf 8043681221830785957916) (lf 12215050386) (lf 12215050386)) (node (lf 15235375299) (lf 1008916274136924232) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 107764488110088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391859) (lf 999917876880851032) (lf 3391859) (lf 3391859))) (node (node (lf 11476967587) (lf 900814489111822380) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1026943867457142880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 7305676342096147333132) (lf 1728691) (lf 1728691)) (lf 105558888153099)) (node (node (lf 6936768500368374268044) (lf 119852807929908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933445) (lf 1103489670912180246) (lf 5704933445) (lf 5704933445)) (node (lf 3482023) (lf 972878684648833046) (lf 3482023) (lf 3482023)) (lf 11543593004))) (node (node (node (lf 112161730035853) (lf 125359358771296) (lf 112161730035853) (lf 112161730035853)) (node (lf 4362592311) (lf 1116994970223018042) (lf 4362592311) (lf 4362592311)) (node (lf 123710025179345) (lf 134705745264708) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211591) (lf 101166882308138) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236565) (lf 1116978477548601372) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878649893058) (lf 8265123241897275113548) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870067985174806694) (lf 936857579513495560) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359103) (lf 1044946177378304068) (lf 3359103) (lf 3359103))) (node (node (lf 125905692565667) (lf 1026915279752052780) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167947789) (lf 138000118136840) (lf 5167947789) (lf 5167947789)) (node (lf 16712130743) (lf 6051207677487115059220) (lf 16712130743) (lf 16712130743)) (lf 5772050443)) (node (node (lf 1071961176731369638) (lf 837769591886659638) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 66526426882133) (lf 1130496975696117792) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 8781415875692177211418) (lf 3260687) (lf 3260687)) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 109964048269376) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578662) (lf 918834385179476022) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 101166882258980) (lf 3277089) (lf 3277089))) (node (node (lf 10403094675) (lf 85767544537116) (lf 10403094675) (lf 10403094675)) (node (lf 106115691389089) (lf 981890277923520576) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459491) (lf 96766955520008) (lf 7181459491) (lf 7181459491)) (node (lf 3277145) (lf 1071971072335528016) (lf 3277145) (lf 3277145))) (node (node (lf 846764701413228692) (lf 94563771777068) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 48933703852103) (lf 119853881704532) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960551) (lf 7453151215494289850380) (lf 7449960551) (lf 7449960551)) (lf 1116978477548142599)) (node (node (lf 58827831877675) (lf 1008906378532012084) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 134701986709516) (lf 5302214727) (lf 5302214727)) (node (lf 9445854496202495295672) (lf 101166882127892) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1117019159478976523))) (node (node (node (lf 11074117765) (lf 126457259802696) (lf 11074117765) (lf 11074117765)) (node (lf 12886417590) (lf 8265123229802647207990) (lf 12886417590) (lf 12886417590)) (node (lf 794701) (lf 138001864065092) (lf 794701) (lf 794701)) (node (lf 3391789) (lf 7969876235535350530084) (lf 3391789) (lf 3391789))) (node (node (lf 10000416900) (lf 8264979100320919928860) (lf 10000416900) (lf 10000416900)) (node (lf 1597507) (lf 1026926275271098432) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 101166210138120) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391851) (lf 127556503666756) (lf 3391851) (lf 3391851))) (node (node (lf 10625756950164884652048) (lf 837764094328520748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107668971721) (lf 1117015860944044118) (lf 128107668971721) (lf 128107668971721)) (node (lf 2007267) (lf 7969687071156861091852) (lf 2007267) (lf 2007267)) (lf 7113965579)) (node (node (lf 97318390292621) (lf 109956934729780) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027423944) (lf 134702523645972) (lf 14027423944) (lf 14027423944)) (node (lf 210014640521278) (lf 6272586621870053474326) (lf 210014640521278) (lf 210014640521278)) (lf 136349911810076))) (node (node (node (lf 1155085) (lf 868436) (lf 1155085) (lf 1155085)) (node (lf 9224227824150619963546) (lf 900822185827434554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827034) (lf 134704134553680) (lf 1827034) (lf 1827034)) (node (lf 3309887) (lf 891813892429758502) (lf 3309887) (lf 3309887))) (node (node (lf 85232590831888008332066826) (lf 8043699236229295472668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1117002666804428872) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 118759604551688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539315) (lf 7674728344649111994430) (lf 3539315) (lf 3539315))) (node (node (lf 12013854883) (lf 918828887621337132) (lf 12013854883) (lf 12013854883)) (node (lf 14631403723) (lf 1035953265735155812) (lf 14631403723) (lf 14631403723)) (node (lf 2023543) (lf 127555161128972) (lf 2023543) (lf 2023543)) (lf 918844280247222283)) (node (node (lf 8707709974640019669132) (lf 7114244148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704818709) (lf 1130534358420930582) (lf 5704818709) (lf 5704818709)) (node (lf 3211529) (lf 8191210135125922136086) (lf 3211529) (lf 3211529)) (lf 13422362676))) (node (node (node (lf 253963) (lf 15301689444) (lf 253963) (lf 253963)) (node (lf 4228341791) (lf 981886980462428218) (lf 4228341791) (lf 4228341791)) (node (lf 123710025113761) (lf 134705745281094) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342663) (lf 107764488994884) (lf 3342663) (lf 3342663))) (node (node (lf 1946378261) (lf 8265123215508996046876) (lf 1946378261) (lf 1946378261)) (node (lf 1026932878649892996) (lf 9150566957436944203852) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835899593) (lf 972891874627551240) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473791) (lf 1044953873959813188) (lf 3473791) (lf 3473791))) (node (node (lf 1026915284114751620) (lf 8412697176895033917484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 16845832200) (lf 130305886871749) (lf 130305886871749)) (node (lf 206716307161176) (lf 7969687075554907602964) (lf 206716307161176) (lf 206716307161176)) (lf 7114227723)) (node (node (lf 3691421747) (lf 8486340043499488362550) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 1130534359092019232) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 972878684917268506) (lf 3227925) (lf 3227925)) (lf 119858981978166)))) (node (node (node (node (lf 106663500726404) (lf 119859653066816) (lf 106663500726404) (lf 106663500726404)) (node (lf 101717107859607) (lf 918834386655871030) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 138000521838634) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 936845490522816548) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 1116978477548339228) (lf 12013723795) (lf 12013723795)) (node (lf 106115557171361) (lf 1116998268757901376) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007363) (lf 882787994900283400) (lf 15504007363) (lf 15504007363)) (node (lf 3440993) (lf 882809992917844030) (lf 3440993) (lf 3440993))) (node (node (lf 2214846491) (lf 6863008545114027376684) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 123152416637012) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960551) (lf 1044916486805815308) (lf 7449960551) (lf 7449960551)) (lf 837764092583575559)) (node (node (lf 12550774955) (lf 102260219002932) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 855785094202769428) (lf 2056429) (lf 2056429)) (lf 100066027552796))) (node (node (node (lf 13221798021) (lf 13690912844) (lf 13221798021) (lf 13221798021)) (node (lf 16644571321) (lf 1008906379203444790) (lf 16644571321) (lf 16644571321)) (node (lf 630813) (lf 138002266718282) (lf 630813) (lf 630813)) (node (lf 3375413) (lf 1044943976207532068) (lf 3375413) (lf 3375413))) (node (node (lf 10256632915856606773254) (lf 7527136358968959959068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 918844280918343752) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 882798990016725000) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3285391) (lf 972886383511928902) (lf 3285391) (lf 3285391))) (node (node (lf 12886220956) (lf 837764095804915756) (lf 12886220956) (lf 12886220956)) (node (lf 1044953874296258756) (lf 136347495776342) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023651) (lf 7231844329804901122060) (lf 2023651) (lf 2023651)) (lf 918836583665713163)) (node (node (lf 130303739125901) (lf 1008918473160097844) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 1130514567077117972) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 792724803948953622) (lf 17248821441) (lf 17248821441)) (lf 109962706092076))) (node (node (node (lf 81000834017446539126980612) (lf 15301640278) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107373) (lf 8412634134196832010298) (lf 12685107373) (lf 12685107373)) (node (lf 6510338081) (lf 134706147819630) (lf 6510338081) (lf 6510338081)) (node (lf 3440961) (lf 999900283486847014) (lf 3440961) (lf 3440961))) (node (node (lf 120407060603027) (lf 918820093004709916) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 981896874993287244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 882809985133166600) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424633) (lf 8191246185913173721150) (lf 3424633) (lf 3424633))) (node (node (lf 8338730055520019054755) (lf 981879282807242796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 137998775795720) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 972878683977744396) (lf 8121147447) (lf 8121147447)) (lf 981894675969933323)) (node (node (lf 1564849) (lf 119853881704500) (lf 1564849) (lf 1564849)) (node (lf 48934106488855) (lf 138000521707546) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 792723704705744922) (lf 3178765) (lf 3178765)) (lf 14630469684))) (node (node (node (lf 2214731789) (lf 774704901304713244) (lf 2214731789) (lf 2214731789)) (node (lf 12953575611) (lf 9150593969139103825978) (lf 12953575611) (lf 12953575611)) (node (lf 141302345441441) (lf 1130534361910591562) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293515) (lf 15570763952) (lf 3293515) (lf 3293515))) (node (node (lf 2214830093) (lf 1008892085552283676) (lf 2214830093) (lf 2214830093)) (node (lf 98530627489893313900199942) (lf 9150593979034708475980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080077512) (lf 130857453862920) (lf 136355080077512) (lf 136355080077512)) (node (lf 11543085067) (lf 1044949476047454278) (lf 11543085067) (lf 11543085067))) (node (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 138001997414408) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956300009) (lf 7305631310497920057364) (lf 141303956300009) (lf 141303956300009)) (lf 126450683002891)) (node (node (lf 12550856883) (lf 864791189785149494) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210438565960) (lf 134702523777060) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277079) (lf 792723705108398112) (lf 3277079) (lf 3277079)) (lf 12214681654))))) (node (node (node (node (node (lf 286731) (lf 12482936890) (lf 286731) (lf 286731)) (node (lf 837769598262853778) (lf 7527172402059630149686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644833497) (lf 1130496976098770982) (lf 16644833497) (lf 16644833497)) (node (lf 3244315) (lf 828753601639006240) (lf 3244315) (lf 3244315))) (node (node (lf 1204243) (lf 8043555121041219354652) (lf 1204243) (lf 1204243)) (node (lf 21475369022) (lf 8043681241621995257920) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214162190496) (lf 138004683096174) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3342673) (lf 972885283463430212) (lf 3342673) (lf 3342673))) (node (node (lf 86322065875085) (lf 1035913683316555804) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457260597442) (lf 123151745466452) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630363545428901930) (lf 6124985642184786214924) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 15301640203) (lf 1044949476315889738) (lf 15301640203) (lf 15301640203))) (node (node (lf 15503646887) (lf 9150611975841031946284) (lf 15503646887) (lf 15503646887)) (node (lf 1062963875027697804) (lf 138003608223752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303956185273) (lf 7305649324896429572116) (lf 141303956185273) (lf 141303956185273)) (lf 119853881704459))) (node (node (node (lf 4630585349) (lf 136352327729216) (lf 4630585349) (lf 4630585349)) (node (lf 7010591510958326464662) (lf 1035927976699134006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 1130525563669954602) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457321) (lf 882806693040783396) (lf 3457321) (lf 3457321))) (node (node (lf 46732801122323) (lf 8412535038512355262492) (lf 46732801122323) (lf 46732801122323)) (node (lf 141300197630113) (lf 8486484164185122619456) (lf 141300197630113) (lf 141300197630113)) (node (lf 195719848542244) (lf 96768029392904) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457381) (lf 127556101013566) (lf 3457381) (lf 3457381))) (node (node (lf 4228112411) (lf 819749695953223724) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147973) (lf 126450951569492) (lf 128106595147973) (lf 128106595147973)) (node (lf 3014736) (lf 8781325796003048243212) (lf 3014736) (lf 3014736)) (lf 1026915279751708683)) (node (node (lf 24741897609229) (lf 105558888153140) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 1130488178797658132) (lf 6510223437) (lf 6510223437)) (node (lf 2007277) (lf 127555698065428) (lf 2007277) (lf 2007277)) (lf 10469670940))) (node (node (node (lf 4899020805) (lf 13691076684) (lf 4899020805) (lf 4899020805)) (node (lf 1414164371814563866) (lf 864793388674187322) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338135) (lf 138003608895582) (lf 6510338135) (lf 6510338135)) (node (lf 3359031) (lf 828755801064947750) (lf 3359031) (lf 3359031))) (node (node (lf 1237138) (lf 9150449837458353291292) (lf 1237138) (lf 1237138)) (node (lf 14161600707) (lf 1008916274136907848) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365639) (lf 118759067680776) (lf 61029808365639) (lf 61029808365639)) (node (lf 3482023) (lf 972891881070067792) (lf 3482023) (lf 3482023))) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 9150612001129799385178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 1044925282898968588) (lf 2056371) (lf 2056371)) (lf 1116994970222805003)) (node (node (lf 130304007577741) (lf 126450682986548) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619)) (lf 123156845821996))) (node (node (node (lf 94568470126724) (lf 125358956118106) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564735) (lf 1008908577555513402) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 1130525565012131902) (lf 6510223393) (lf 6510223393)) (node (lf 3227973) (lf 7969876236634862157862) (lf 3227973) (lf 3227973))) (node (node (lf 119859250954395) (lf 1026906483659014172) (lf 119859250954395) (lf 119859250954395)) (node (lf 125907840344261) (lf 1117004865827668044) (lf 125907840344261) (lf 125907840344261)) (node (lf 8781695141208057757862) (lf 972885277557686280) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3187075) (lf 1044943978355015748) (lf 3187075) (lf 3187075))) (node (node (lf 3557072901) (lf 1116987273641623596) (lf 3557072901) (lf 3557072901)) (node (lf 5436448837) (lf 134701314785288) (lf 5436448837) (lf 5436448837)) (node (lf 7986798647) (lf 7674755338759085572108) (lf 7986798647) (lf 7986798647)) (lf 1035940071326973963)) (node (node (lf 1564839) (lf 1117018059967332404) (lf 1564839) (lf 1564839)) (node (lf 1777753) (lf 1130525562596212762) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 7453250302382673575962) (lf 3162383) (lf 3162383)) (lf 16643981364)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456320278586) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 169328347742228) (lf 8265042165009354391606) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087579) (lf 138001058676774) (lf 6376087579) (lf 6376087579)) (node (lf 3178785) (lf 1044953871543894048) (lf 3178785) (lf 3178785))) (node (node (lf 5570207763) (lf 774704904928591900) (lf 5570207763) (lf 5570207763)) (node (lf 106115691421881) (lf 8265060184905422045248) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806339) (lf 909804095508938760) (lf 6778806339) (lf 6778806339)) (node (lf 3490135) (lf 999907980739330118) (lf 3490135) (lf 3490135))) (node (node (lf 103914654638221) (lf 837764092583641132) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535120453701) (lf 1008926169741606996) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 7010429357724455305228) (lf 15906480301) (lf 15906480301)) (node (lf 918820090991050763) (lf 1071984269159415896) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 19864535048) (lf 100061195714612) (lf 19864535048) (lf 19864535048)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (node (lf 9445854497302812360888) (lf 828753600833699860) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 125351439925259))) (node (node (node (lf 2483200005) (lf 119860189937736) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651826838) (lf 1026920777310191670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 745549) (lf 134702926528574) (lf 745549) (lf 745549)) (node (lf 3244331) (lf 127555698196516) (lf 3244331) (lf 3244331))) (node (node (lf 10182981059645083369476) (lf 837755298235498524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9445602264933595480224) (lf 1008911876761583680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497681093) (lf 936838887815544840) (lf 130307497681093) (lf 130307497681093)) (node (lf 3424615) (lf 936856486981271620) (lf 3424615) (lf 3424615))) (node (node (lf 6375858207) (lf 9150404810258172526636) (lf 6375858207) (lf 6375858207)) (node (lf 119311039013061) (lf 1117012562409111638) (lf 119311039013061) (lf 119311039013061)) (node (lf 1666396739890462770) (lf 7231817308207136849932) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 102258474123275)) (node (node (lf 1351104630041640972) (lf 1035933474257109044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085556937) (lf 1130496974890811412) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449862207) (lf 7674755343157132083220) (lf 7449862207) (lf 7449862207)) (lf 125354795368476))) (node (node (node (lf 221195) (lf 15033172052) (lf 221195) (lf 221195)) (node (lf 102816351084699) (lf 8486367067296275890234) (lf 102816351084699) (lf 102816351084699)) (node (lf 15034212570) (lf 138004682637422) (lf 15034212570) (lf 15034212570)) (node (lf 3440955) (lf 127555161341990) (lf 3440955) (lf 3440955))) (node (node (lf 1269787) (lf 8486403079600620503068) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1026930672914841672) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 108863999754248) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424627) (lf 127557845844056) (lf 3424627) (lf 3424627))) (node (node (lf 12013838499) (lf 900814489246040108) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 9150612004428334268512) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 7453250294686092181516) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026926274868150283)) (node (node (lf 8707709976289488486564) (lf 123151745466420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973385285) (lf 1130514567211335702) (lf 5973385285) (lf 5973385285)) (node (lf 3514795) (lf 1071957876451164182) (lf 3514795) (lf 3514795)) (lf 136350985551916))) (node (node (node (lf 918828892453707908) (lf 15033253984) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362592287) (lf 8265123232001670463546) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490649) (lf 138004280148036) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227975) (lf 7674728333653995716650) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236557) (lf 981870486714236956) (lf 18143888236557) (lf 18143888236557)) (node (lf 918844288368394372) (lf 8412697194487219961932) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835916005) (lf 972886377069330440) (lf 136904835916005) (lf 136904835916005)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 1035922479141011500) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 16443113480) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781943) (lf 828744804740546580) (lf 16577781943) (lf 16577781943)) (lf 119852807913483)) (node (node (lf 12953460909) (lf 837769592020877366) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348809) (lf 134701986873376) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 101166882177050) (lf 3293455) (lf 3293455)) (lf 112162400469046)))) (node (node (node (node (lf 1335443) (lf 112163071557696) (lf 1335443) (lf 1335443)) (node (lf 105015777091763) (lf 918834385313693750) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 134705745018918) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326241) (lf 882802294994272292) (lf 3326241) (lf 3326241))) (node (node (lf 12013707411) (lf 1008892084880834588) (lf 12013707411) (lf 12013707411)) (node (lf 141300197744825) (lf 1008911876090396736) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504023779) (lf 101165002031112) (lf 15504023779) (lf 15504023779)) (node (lf 3391835) (lf 999917876343980120) (lf 3391835) (lf 3391835))) (node (node (lf 846764701413228684) (lf 981879282806980652) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 44535120453641) (lf 1117012562409111636) (lf 44535120453641) (lf 44535120453641)) (node (lf 909419) (lf 7674512144379207122956) (lf 909419) (lf 909419)) (lf 1116978477548142603)) (node (node (lf 10994520700901422022666) (lf 1026920777309929524) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6375989323) (lf 138000521592844) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 891809493175287828) (lf 2056411) (lf 2056411)) (lf 136347495776267))) (node (node (node (lf 13221601413) (lf 13422641224) (lf 13221601413) (lf 13221601413)) (node (lf 136352328261814) (lf 981884781439172662) (lf 136352328261814) (lf 136352328261814)) (node (lf 794653) (lf 134703463399494) (lf 794653) (lf 794653)) (node (lf 3440941) (lf 1044942876695887908) (lf 3440941) (lf 3440941))) (node (node (lf 85771907383428) (lf 8412553052910864777244) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 1035933474525855808) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 882796790993436680) (lf 128108474179749) (lf 128108474179749)) (node (lf 3441003) (lf 1071964475802632260) (lf 3441003) (lf 3441003))) (node (node (lf 10625756967207516225552) (lf 8043618180232095678508) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8560262142083443769540) (lf 1035953265466703958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007251) (lf 8781343810401557757964) (lf 2007251) (lf 2007251)) (lf 136347495333899)) (node (node (lf 130304007577771) (lf 981894675969933364) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034097868) (lf 138001058529300) (lf 15034097868) (lf 15034097868)) (node (lf 210014103650366) (lf 792723704437309462) (lf 210014103650366) (lf 210014103650366)) (lf 11543150636))) (node (node (node (lf 42334217805837) (lf 16643981396) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224218816401005428890) (lf 900822187169611834) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 138002669437008) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 8265060165114212745244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 981894677043822664) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 122058139484168) (lf 131407277777063) (lf 131407277777063)) (node (lf 3252619) (lf 7969876249829001691198) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 8265060173910305767468) (lf 15235080355) (lf 15235080355)) (node (lf 119860459299010) (lf 134699569741832) (lf 119860459299010) (lf 119860459299010)) (node (lf 991351) (lf 882806691430170636) (lf 991351) (lf 991351)) (lf 109956800512011)) (node (node (lf 8707709976289488437388) (lf 136347495612468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544182333624451366932) (lf 1130493676758532122) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227913) (lf 7231844337501482516506) (lf 3227913) (lf 3227913)) (lf 13690830900))) (node (node (node (lf 647199) (lf 136354743648356) (lf 647199) (lf 647199)) (node (lf 4228309023) (lf 9150566947541339553850) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490593) (lf 1130534361642156102) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162443) (lf 108864000622662) (lf 3162443) (lf 3162443))) (node (node (lf 1946378253) (lf 981870487788011548) (lf 1946378253) (lf 1946378253)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 127557308121096) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506559) (lf 8781623064364780814404) (lf 3506559) (lf 3506559))) (node (node (lf 125355399856260) (lf 8486484153190006341676) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 134702925594632) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924214) (lf 8781343814799604269076) (lf 25233924214) (lf 25233924214)) (lf 136347495596043)) (node (node (lf 3959857203) (lf 9150422830154240180278) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 1130496975964553252) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 1044942876024799258) (lf 3162391) (lf 3162391)) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (node (lf 135802102669479) (lf 100061330178102) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 972874287541846052) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 7379517370382741323804) (lf 14161207443) (lf 14161207443)) (node (lf 106115557105825) (lf 981890277923536960) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 720660604922314760) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 891817192172601406) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 7084369473998944649260) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 1117015860944044116) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958118) (lf 8781316788803793485836) (lf 1958118) (lf 1958118)) (lf 837764092583575563)) (node (node (lf 102815948431523) (lf 1008908577555300404) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 1103500665357533196) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 882806691967041556) (lf 2056381) (lf 2056381)) (lf 102265050841116))) (node (node (node (lf 73735) (lf 119860458373196) (lf 73735) (lf 73735)) (node (lf 1531963) (lf 9150593966940080570422) (lf 1531963) (lf 1531963)) (node (lf 12839366270349736509468) (lf 134704134488144) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3391797) (lf 1044946175230820388) (lf 3391797) (lf 3391797))) (node (node (lf 10256777031044682629126) (lf 864776895999770652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 8265060189303468556360) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 909820588183601160) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375473) (lf 999907981276201030) (lf 3375473) (lf 3375473))) (node (node (lf 15033704604) (lf 7527136367765052981292) (lf 15033704604) (lf 15033704604)) (node (lf 1044953874766045382) (lf 8412724223781565628506) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2023635) (lf 7305631306099873546252) (lf 2023635) (lf 2023635)) (lf 102260219002891)) (node (node (lf 103915728511141) (lf 5772050484) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 1103500665894404116) (lf 6107603027) (lf 6107603027)) (node (lf 141303889002688) (lf 828753600967917590) (lf 141303889002688) (lf 141303889002688)) (lf 112161729380396))) (node (node (node (lf 95118293049477) (lf 15435874390) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685107357) (lf 8486421110491804434490) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018337) (lf 138004682702958) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473729) (lf 127555698212902) (lf 3473729) (lf 3473729))) (node (node (lf 120409073885339) (lf 9150503880653881835548) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681115943860034904068) (lf 1008918473160163404) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 127008828350631) (lf 127556100014088) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 1044949475510583358) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1008900880974118956) (lf 1351717) (lf 1351717)) (node (lf 5436448843) (lf 134700509380616) (lf 5436448843) (lf 5436448843)) (node (lf 974951) (lf 7305766414088694906892) (lf 974951) (lf 974951)) (lf 112155823800331)) (node (node (lf 1958065) (lf 1117012562409111604) (lf 1958065) (lf 1958065)) (node (lf 52232641470535) (lf 138001058578458) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 7231862351899992031258) (lf 3195149) (lf 3195149)) (lf 15033172020))) (node (node (node (lf 5435957261) (lf 6862963500321660567580) (lf 5435957261) (lf 5435957261)) (node (lf 12953575607) (lf 1026922976736215098) (lf 12953575607) (lf 12953575607)) (node (lf 141302345375905) (lf 1130525566220091472) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342667) (lf 130854233178222) (lf 3342667) (lf 3342667))) (node (node (lf 1946329101) (lf 9150593952646429409308) (lf 1946329101) (lf 1946329101)) (node (lf 98531217785703672605851654) (lf 1026932872340865100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 5534689831825006821388) (lf 61030076801067) (lf 61030076801067)) (node (lf 12482723851) (lf 1044953874094030918) (lf 12482723851) (lf 12482723851))) (node (node (lf 6912532515) (lf 8486511174787770613804) (lf 6912532515) (lf 6912532515)) (node (lf 130306155323533) (lf 138002265882632) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905775456473) (lf 7969714097152671875092) (lf 136905775456473) (lf 136905775456473)) (lf 7114244107)) (node (node (lf 12282388643) (lf 8043645207327418089526) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987481672) (lf 138001058660388) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293463) (lf 7231862355198526914592) (lf 3293463) (lf 3293463)) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p27057 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16644f489a113aa08cc4d8828d04d6196c33086eb0cc6193437c82450a5616d25d5c5470a7608ac0ee8c2c8c5f19842bd86630dc917de299862f1eda08cc142803f04ea08442cb859901ce3dc40758087012a204443487e510f607dc800900b175640442fb80bca02304b40958f6f048a1bc4807c6eb0c9917de01185f70dce17c421680aca01700fc040811f026602f4804cfb10c2540063178f6d04ea05ec5e5827502f614cc2a3853b05263f3e0ed82309edb18bc2cf859b0566151c29d827502f614cc0ee822a8c5f18bc41282870b32204432d86610dd6198c32686f9048a14ac80485b484eb09d45ee4ba783ee3db213acfcf20023f3c13a85330a8e14ec2cc8ba7045608cc408887b0fca3fc60fb820b0c8a198c3728696974f09d45d38fef8126031a7eec6870cae17927e7c1dd17c218be2cc862e9f530af41814f9f807202d27b2c1f704d63d925efc1c11f9d18fe802865c84eb1f9431f827517871664408882504d63fc231fc2750b322f7c5b0818b17ba2f647d48be10c5f2044135882484eb2d842998bdf046602942cc88110e121f9443d82750dd61b6c34b427583ee00fc29982110c7e19341048245049205840b1818b04ea06645ec862f043a1b5c5e185fb1fdd3e663f28c5190aa02a43d9468b8c86189e36386268a671a2c29982730ff91a2e2cc859714ea10b453545cf8b9e1a2a299c5990a6620424ccc59905260a0a299c5330ff91a5e2ab85768a6726640fd853302be1a5c7ee89b08d2f14cc34b8c511f322f7c0ee8f711f4a005c0088f9f02e11a5e29985430a761a5c14981e703d6302c0c08bdd1ee2005c0088177047621e459cc4ef09c91a5e2998be118620a842cb859901d2039c2cf8017002202540b881c10235192e37586968a67158c0fd9011201e0914325864f0ca61bbc36f86630c7a192437c8209042a05a40c08533201616d2299cf630a66150c2ce8b392026165c5a4844916752ce62cb8b4508922ce2809c4ef0979403e4ea8f63201e1bc24eac59713ba11244ea50118ac615dc36d900f8dd619347fa500d86560ed24ccc99903f63d92805c5971696112459e50098b2e401e434844910c126664cc81f71ec9401636f86dc8bdf17bc03c500383ee082a800c29317bd3d9612282871eca192a7ffc561088e16d27fec1f704113fee631839918d53fe62cc81a31fef005c7b84bfb85423e945cb81a717f53fd60fd827304891bb637786ed1edd17ce2f986e90ba93fce5ed850117c92e1e5c38b609fe307dc7ee4fef817a02440448ba69fdb066403c8f9d0c5918ae373862a9fd7165c6118f4b18413fa60a484c903053f9e36b861c9fcb184c2ebc6d70bad3f8e2cb8b7f1e962df27f0c04100f23ebc0614fdf8b2e0f8422a8c149fbb08247af82449fb71bbc3254fd984123f5e7b585769fab18fc1044fd39826132463845df8dd2177a7e8cf150d413e362978f8d0d413f3e01a80669f9b186c7e5c6e90c593f2609d82b29f8f179c37385dc911b223444d816b12012a062cc851715013f161cc839d18e1171e2e38fc38bd601e27e0c6d70cdd3efe2cb86209f7b165c22a4fbb9f4a2fc27dcc59707320e747dbcc3d1e9630e27dacf4b18e53ece7d780789f5b3eb403c4fb18dae17ea7d7c5fb0dae17aa7d6c5ed1e8602f27bfc10d1efd3eae37385f69f0701e47c185d28c131af430449898a3226227d4c59905263e9e10d82829f4b040c7cd46198dce18627d1c1dd1f3d3e8637486049f3f167c2ce868183c6074a335c6e70cd5170e1c78045025201e42f385eb0b86171c340866f075a110c17e4f9d8dd217a2307c60f02693e6e2cc859701cd3e662cf859b0b320a0c7cbc1dd05653e5604980c49f2717f435e861e9f2318447c7c6e90be53e3637786ca8c430dcc1aa45c98b9218827c5c6f10d6b1bac35a4f898c4201e42e485ee82f716642cb8f8482e705cc009817a9f0f11546424f85813603a27c1c6e70bcd3e0607580ed01de2f045d18f7f8066019a7bec59707360e5c7bdcc771e9631f27bcc1dd189d3dde37a86c58a4617362e686c49eeb155c2e885b29ee7005400d81709ee316642cb80e89e2f155c78b4f5f9ebe192a371c15502ae153a2e7c5cf0dc517462e886ec9edf155c2da4f5d9eba192a7b6c20b1ed71b6c7b4c6eb0c7d172e36e85cb0cba0a1a2e8c5d10db215e27b3c56d0aa216ec11985909ecb174432c4175806a05d27b1c5630b69191e37786468c83190414485cb0cb93d863768f5f8dde18f24bec97d08662582367c6cf0a5d3d7637786d89eb704ec2434f598dbe1902250c017003212827abc5b10a421bb437786be9eab158c13682149ea7004400c82ee9ea3053c0a682569e9f094c0f182569e9b0b141a84f4b858a0d622cac5b90b293d26058801702ed095e2cc82569e8f09842d64f45862a33c27a1c6bd0bf93d061828f3f89a213642a74f3d8b1a15ac1854f3b81320f2279cc019016d3cde2a885949e6b11d41dc4f338dce1a0223fc47f0b5911ce23985ac970f2dfc20a8b869e6304f409f85bd0b593ca615f8f289e5f0c8c796c2bd06093cae23a84509e530dbc1a84f278a1e151429b8f2584ca16b2791c5450a6e3c8613185ac9e3f15dc2538f1d8db61a8e37586a29e37143c2d64f198132028c08a4f178aee16cc36c8f158dde1bb2789c55d0af13c462bc852b0411) (q (ReplayFast.packedGroup 6 0x3f8233ac00d0bee2fa45ec86751fe518b601f8bd5069a3062207c12b17aa2f3c2808bc6869b084c05e434b97ea3e945d14345801a065e5f485af17cd035e33585d280db04ac0978bd302f62f9a006c597081e0034041806d01ae40bc6208fbf205607ac7bc834d1872078c60e850100920d1456b40d783ba01b600680830102035c0cb81db0c5a103c006807b0106035c1a5806d173631ac7df8c630a0229cc31680d718d6103c006807b01060d2c5cd8fbf18c614042cb804915ae0cac6344a73982231ac2cb85430a7613b463084c9169119e636486630cc20a32036c06d0c5b003404180d7010218b40cbcbf1032d18b6816800d0102020c60280d7184e2e5a1a5c5970a8614ec2cc8c4118ca32045d0824114ea140428e8c7914e63d2c0ed84ec868b0cac62540d783be18b4618806d8482103c2cb85991015003600680d712ee0d2c06b800d12ee00346188bd701ae01b460a83970cf101b606b806d001a0e541cd8c3d068a311a5ebc0d7001a2f5c4bbcfb9189d18161ad83b481af01b4006840f0b2e310430280d7189e0d3460a81e3183a1404434434d83ce302c627859f0b2e150c29d859d0b320bdc26484ed169229cc1a681930a02065461e89771f7e074a1a5c2670a263eba036c06d069530562cb8fb68697305400680d70c0a3de461c804f007e0d2c03c81290cf33ef4623434b8bd21ba433c834b069b078c60e434b8b2e3d2c61e840f009e14041a6834b05720e9461a8c4b064e2b5a60fd0170a3d3056006840f0b2e150c29d82f701ae18140f38f7909da40c46054605801a035c2cb8455032f30c480e8c4e81af07ac2cb80d717ae013c01f800d00f217a437486050326103c7ea80d9010e02440cb4bd7801a18b60f28c1c8b87311c1f08bca832f031c5e5400d83b6003206bc45501ad03de15d834c81af049c0948c6680db0e3c7de8bd6801b07742078597001a035c0ef8ffb00da3ed206bc00d0b2e035c22a8c6681af0034207804f007e165c09481df18d601e42f486e90c0a19e40368c611e96318c0ec8c1f0a020d341a5800b087a0352036cc6b1822165c2a1853b05ee40ca006c597001a11542cb81df1efa32141ce83992036409a006cfbd03be3054093804f007e077c03c840f0b2e166407b82f71e96003461382411f6229d2006c127009e00fc03c85e90dd219e43168605081e170c7bd8241029200341a380d7032e0d6c02b80eb034a01b45d140f7881e165c2a1853b09da409c81885e90dd218b43028127081e013c2e182410292035c06c81971f02022c0d28bc101ee3dfc5d150378cda40d6374867897af165c1c8838d17ad309e2d781d9184d305660a85af183140ce27690318992145c5a4502d83b2307a7d7c1eb18d531ce03c8faf017d30962cb835894bf298428e8a5e97e3165c5f88f2b188130162cb8ba11e5607645f64ba183b230925cbc1d918510d162cb8359057e11441aa824103be31047df8f2b075e167c06781170b3230d45cb8bf106260d1230ec31d0759103e7de840e8b8730a40f08c1903163012207c5c3081e40b4818861d18ce0774623461d9742013c093861c974301ec0418ba08c3b311c2cb8f4b190a31cc1ce803f00f217ac36b861d03b63214639803f182a052426481830422084c0658bd2a063103c61381d9188d40b6207841118f531ae7bc8c6a8cdf008402e45c38b86077c62345c7871a00fc15d831705fd170e2e181df082a04a40278597205a3d2c1aa8fbf06de0d6415a902f0a3e131461c803f0736171c337502f80f62e5a337c03f0cde0bfc1898c34a05b077c61e45c383be10542cb8c3d1e960d541ac835b056a31042e18c38a057077461e45c3809e020c18b85c2a05311ec1dc4c7f990a0f845ea4ba197423efc63f4fb18b5e3ec27c0cbf518d63e0412081a501b200240cb502798ee16bc6394f7b8b2e3dea80fd01f1851409601f80bea04717dc810cff317d10d36280834ca03f16bc61348ab8bae1a121a2c0ef11550036120800b001a03641a2819aa03b16bc623501b9e9631ea7e2cfc518ee0e5463e50198bce01e280bcc4b09aa30e27dacf4b18c12f5e7da8c7a8ceb19d40c58bd68d9b1bac366852ea02b0ca41dc49ef84da27ba809c2bd05dd02c601c80b0980b30a433a8c049f63140463d4f7d873e3df27cecc3104262f2a5fdcfb10c0d1a6e00780791f3a1712318c69b0c6119d60a68bfa84f3049c02782788ccf1b5c3334655829a074a305c6570ce909e613c80d30caa1a6c30550118d2e3dac7fe4fc79f8e01e20dcc0350372402e0a68170a00317a403c4f3380f20eb479985e69fab30741208c309f4f16647d34bfb8b3206cc0d14bc384360aba02cc03f00f60164025893d8bae1782326c051032d17de29982750c9a24f42fb4bab831a189c370493d82f6167c2a3853b0b3a3e947d1893c93631bac7ea49499ee2025408d464d929219345ff864d129217dc13a8ff917ee1f943e68bfb1785252613a89491fee05c24a4c5970b320044074493d846207840ed81d28c9b19342fb46dd84d60a1a326c64d0d2e1b7436f865d02be09d40bd853302622eac7d28f6d1ff224f40b1828d13622fec1508c1c927b09d40af8fa51eda1f32326c15f04ea05ec29985990bee04c47d28bab0c9a058c7b6893d13163d9411989489edb167c2ce89d583ae07640ea464d8a66) (ReplayFast.packedGroup 6 0x12c613c93d00b508be0e2822e98430adc17e4c1f818e307600c8302983304d402d8c158bbe1842609c2c305e1304611282210a9d302e2fa85e0980f005c05a4c0583ee090a5fdc36900b52fd600d817697e308245f6cf6917cf196c1434be188d204d25eec4b7175d072e21384548393072c0e485ac97af0a5c2d64bd587c2030a307c6770c1d2f4e1e980ac979f3d440b84bcb817e2fec06a4bc7857a0c2a5e2c4c506152f062e2863c977b0adc17f4bb388fe05020e8c37f00d507360e885ab03992ebe15e832705e12e8e01a81c9021e019a365c68f0d952e8600b80b6973712dc0b94b7586fa01aa377c63103311bae330828885870b0c160854e8dd300d40e5838100d51b9e2c584fa845f0ee45ba83b4844f089c2a0822e8dbf005479c4275809a09d236bc2c51e811876041861c81ef014c07b46d5808a3fa202cc04d00b11b4e2a88f3c8da300e47a446cf8b323d3a299c11f0a651b1e08f90248cdf013433746bd807205c235cc3211e89012e01f804a81a7013c069405d809a01720ccc0510331035602780d481b3013c06c42ff808a0bfa1a4c05306910bf602282fc8603011418041838086060a061c041018502fe02080be8183010406040bd808202f21a3c053068d016e026805a833701440cd46af8dbe1b3a352c6df0d5d1a3636f868c8c931b7c32446258dbe189234fc6df0d4918d637586348d271b5c34945f58dae17d233bc6e72031170637385c08cc71b9c33b46618cc61982329c6630ca5191633186448c77198c31d46298cc618a2347c69f0d1d1ace36386b88d631b1c35846a78d8e1a9a2e2c6ef0b891aae37786b28d0f1bbc35546578cae1a1a334c6570cd11a5635e86948c2b1af430a400f8dd2003a332c6e90cc914be36a852e8d971b4c29746998da214ba2e2c6cb0a5d10fe34c843e801f171400745c18b82003a5bfc11d16fd16562a88594897b154c25e42538b32094a2c6c5510b19108e2cb8422884b165c21244278b2e109a210c597084112ee2a984ba8987154c26144bf8aa612fa260c5530981163e2a8858e8b2715442c945918aa2164212cc59904b109562cc825484a3166412844298b2e10a25cbc3430c592e4e0068fe2971b0b141814b85801a2e125c0c00d17012df60068b7c96f700345bd4b69801a2da25aec00d16b92d6e0068b5a971710cc09a4b878a1616b25bfc04f011603b40694b798c8618e6363863896eb0dfc23f49a198a226825b8c50f039d2db62de82611e352d86798826102792d2623d814292ef043401980b88cff11c409f42b188e2114a154c2b10b4a0aa233ac6570cfd18b60ee817a8c3f1774301c6e70c0505ee0bd85e88a67022405e417b83b605ea0cbc00d16e905ee0cb817b0a8e14ec11885328bfb05a478f4533819e14cc0068b7f03be2e3428081d916d917ee00d82f28bef052c0bb45ed801a2e2a2f5c00d16fd01e62f68078832f065c2f4c00d16e1179e006821316b9170e0068b8c869700345b04345801a2de20cbc1d9032d09d67e3805c832f01b40ef8197204209d20cbc00d0b2e16645bc8b7f171a09042808a751f7a2e1a036cb6d001b00342cb8599081e0d12006c00d0bee065c03681e303d617a21a2c345032f0774036c1971862065c1a5806c881f03a41a6c01906b10d2e0068c2500323dc45ee406d801a17dc1a5806d03c22d240bd840f069601b40f08b490b2e166407480950032065c2fe85c3007e0d346388bbd1846008c02885e700f23df422a8c7a8bcf00fc2f386e70ba617aa1a6c34b00da07845a485970b3203a404a8019032e17f42e1803f00a60d3403c839707323e1a1a6c00d0bee078401f85e70dce174c1a6850118422ebc01185eb80960c34181434d8bce1b9c2e9803f178231dc011804b061a321c26e830680db00342cb806d032e170c60a834b032e0d144bb80530b2e166407480870bfa05ec01f80790bd61b5c2fd803f17960d3460545c38696065c00685f70b8607842f4cc3d183a140462745c38c5a165c22a834b032e0d140bd85fd0b2e1664074808705ee3f1401f85e900f217ac36b85fb0c3e0d2c0cb834502f6165c2cc80e9010e17f417b8fc50b8517a629d82f70a8613b40298c7d179e31ec7e983e10ef9170e61e8f9d1796170c0298fe08697065c60f81e9069618b40cb85fd03ca17a461e462d801a165c036c45500d917f60408fbb205d17a615d839500a6165c2cc80e9010e05ec01f80790bd217ac37486d70b8a17ec60e85fd0c3f2f147ef80be8bfb165c2cc80e9012a021c01f8149001e008c5d9434b832e0d160068bdc832f00342fb85970b32077c0cb8be118d603a400c83450a020d646314345a05a065e0ed800d0b2e16640cb83451e960d645f1801901d10d160cb81df0b2e19d422a81d90b2e1664074808702f600342fb803f00da0d141a58feb18262f3c0a48213017a17f435e861f0a2a060a1a5c5970b3203a4043817b001a17dc01f8053073214046038bc7042602f42fe86bd0bda01e4040807b17da3e945c94345801a01b42cb859901d2021c0bd803f1852321431680511efa17f435e85ed069601e20cbc59708aa077c0068597068a0d6400c8f71032d0d160ef82f7001a17dc7e2834503b2407c0288fb10b2e1664074808702f600340368bd518fe30641098fe10697020403d834a969300348114a7380a2))) (q (q (ReplayFast.packedGroup 6 0x9d2881c54f0586127c00e4e4b8aae440a70cc2b906ba0d1a182c4d50609226670c8e4a88a31074228487d913221f40b4888a9133058c0b28898a21314642d986f30c921a9410a852d09991cce24587430a321cca883c03700cd44160818068a20717442d850e9805243a2880c0fb026943fe2368c60a1fb107407250fb82e2130287cc3b921ef11e42d650f58792153a69ac0f901da34d2879c36f076943c609683e1017d43be773831d1df9043e08785ac9c33062c70c50ed81f201f402d50eb8bea181a874c0f91831302e014807d1815439e7fd8520a1cb125c25d4c358316360a151c2a31869173e2e7857aa1c7438c667831f1d55438e18c8311199943867fd8696a1bf16f42d6829d0905437618b8ec6a1b70c8475d50d986320c5c78450d7a07e12aa86ac6ed0d2d3f5e7eb903ca1a7037c0fe8252a1a31b6c7b4903c9dff3bf41908efea19f19c47e08f431f86001405f50cd892e12f2865c4fd09f6125c26050c9a06a186a863c48b094913ae7b4820e89cf13ac29e84e69bb30c4c7574c0b81f2302a69fd0c71bb203cc69f50c781f203b469850c58aae16c2060c2130181430e28780650715430615d8346993f26c436d4c9182d23ff25d3cba70af532366458c93191203bc6484c8b991632340798c9e991703e40768c8aa17f05ac2554c0b80b6302c05650bda172333a84fc25f213d42ee17d8da0a1730c5c18e8eaaa0af15b41199056a16f0a8470f4bf183ea2fc285acf690cb60a32633c2b718cd42ce0b490aea163062c66350af8e8642b681f8208a157199416d50a983063e4c0614ed39d7e13247694f4f8b323d3a853c5190b6142961368f6321470a1c850c6610df11dce1328772a13f037c08a509d9ed2082a84dc25b055d36466c8818b193142660c58e14a12f125c274509583fa424e12e8252a1230adc18882fca11f199c33d508d86ee422e15f8350a113106c074508780ce421612f85aca107049404880c2a1030b342a7507f883a3d3283ec03b05e541ee0678343084941e6355863c9b13031c118478384b61e0a6c3c7e10f5e02a44284d6d9b0e36241ee8d6ca0ef166412d85ac9e8f16f47a3507586160cf2839c2d720e31234252506fa0de1a9c25385290a5a15dc7b5820ca0df190c370820d0a5615da836c1eb1ef141ae3608526a0d316ac08b8115006601aa82ac49720a93eee25e84bb007a3eea7e9c517091a3f4c2815067891a1a843558502a0cb14542488502a0c70994287806503a5418617182e90039417e1368288a0bb32d472983131ca9416e34f86c2a0b315ac82bc5bb0b1d415627884baa0a705942555051874a1482827c3af090d413678a85b2a0973da480150498c8a1b942bc504784c241162a9850d0b59410e2ae8f1ea083129c81fc6a70c8540f60fa820aa077058c81cc1f51fb140ce1398f16a0631234253502f816a0462816c1950492141449ec6b30ca119be010804b127a19ba815c6af0de5350e0798d42a04f00dc035415982b2056c2a7502580d609940344c3d857a30f2811c053072e19da810c55f0b650dd61ba85aca03f0a840f8501d9b460c746cf4e719ce207647434f118512196c32e8f69200a3c42376c6ed0db1406e2558f1d9e3a15da254c48d0951304e01e8c12a033321428250178a463fee2e686e09fe708d42c84feb80420d8402d4fe9882a0d1a692c4c91a49034e092809101a52f4e0188bd28be70c7c1e9804b0be602b27f1c0a101d131ce0208c729fbf00f400e4fb3893a3d262b7854e80df1304285850d00dd3c6e04d80cc8183047c7d980c08f2b14143c9c267032609423c6c1c700d51e2e7ac865c8f0709ec0fe82508ee7019408d47678a32148a3a1c48b094d1cce26687298d0e1a8205cc5bb0b5902ce05c801101651c4628b85b285eb1c443c187730f2a1ccc2a8859705ea1e2c2d642f5809a014417a878d0a1a1e4c39486bb0c7606b217ac2f50a1e1d9a17ac72905ea3c6c3b34733809e014412f87330e8607dc12486510c723d2217ac6bb0c760bd23c5c5b90f153f5616283049fa71294643c69f0d6d0bd60268051190d0bb6176801505e93f1e35d863b03553f1601b83771f770afc177477d8b1a14f425e44178892105a3b9c77d0db61ad43c947118e2210ec3b9424784d6091a7dcc04d00a206b23c9c05300a21e4a7dbc06501be04627dac5bd09013ec622085b08583152425e84bb007a0b041774faf8d5618ca3becf7d0ee60fb43be47938f263e9628b85069f3b04ec1564f8784ce094a7c0c0df08453dfe24d801c9efb155c2bc4f7b8aa62e1a79cc49b093200723c5cf390f153d3e12e85ac9e8b18fc14447679e8a1d9a7a4c04d00a209940d687288f071e0c21687729e8b10e43b94f3d84ce0a2279cc4330ee53cc60fb82489e37142c3c9878d1903014c0288c80990f05940d74c85a00a1ada640c48d0a1131fe008817098fb0af4192830298f700dc0344c7986aa0d6415f838a98e33eac2ee4c698aa605da633c02706260bfc06b804a98cb143c1c4405d80fe00b41b4805c81cf038c07380a30841318e01980b48dcf0cd43734c6188161132627c2c9058e153a625c47b0761311e16182ee9883310414fc2a7053e16b2620c10f08fe07c403283b683a3071c0e84c3d864e0c1261cc4b709f91af601c8ba10d7930d614d85ac9863008418e83691853) (ReplayFast.packedGroup 6 0x20c41f9885aa42b080c102801ca4270d641c44f91815a3e4409a52118aa61664101849b0a9d483e28b90c4a41b124428e87952041482e2778592a40b14647ab51ffa3de099c8f9d0a30b6547c613d81fd1b1147060b18208a23b112488e519ba35e12ea8c7c5190a41321618184e8962746c48f8918f190a10ac28b8b1321ce2a542dd91d3086a2b72873ca21233646ca589cf4b068615b48ff8b1322be4702642d1f1231e0d0c2158b170a2e321424b90e7158a13c48ba91f30036005415f8171097d45d62859174a1cf0ea48738696a3a7154c2859084a31f097c2cc8517240e142c90280b90ae6463c8e98a232413460413690a2a3a73d2c2b691d3163647fe24b84ef23fd474e1a191d304ce47ba903cb0f085e2b7a902cb1f2407145c900d0170d2d3f660af8fd8936326c437851ffa2e207a427451ef8ada07f412f91eea3fb145c2b085b29e7b145c28185290b65197612f86370cba06ac0d8819300aa094479e811aa3f706ac31c91f98cbe0a1a837c0a50262045280dc16b20360f5483751f782c644ca8fac43915f547ce817835691fb47d447e51f1a3e247cc8fac433086e23aa8f9d1f111fb2c7421d88fca3e346c48f651ef84a6094406d81e11b1147b68f491eb886610ac58a51e996822c72881c599003a080c88151ad8f0609ec8d651e782d647862ab91e0a3cb2aa44bc8b45146e478e0b58bf08447088c12c51e18d2e3c7c36d852d1361406e0b5901b217e477e29590aca3bb25ec8d18a38a3b7078412851d9a36a12a28ebd041041d3d160fe828104a13c4e1368f131e8a1b6422e8f151ec54756589842f15c5474e28e90651f1640828e8c5510b3207f42b6854ea39f28842158a22a39b2574215895ea3970f044ad51c9a39210ac21888e4a3932c3c21b88e28b97172c2bb4c858aae2c3c58991c120ca116464251c782d647161368bf09e3b3c7483851c387822c328e0d0651f1646fa47ac43b11e92bbe216843915dd2d062168433168123d6216843311e942162cc9084a37f14742af85b0a37b059478f4aed885a10e42198aeca37741e410451b983261e0a8dbc1fd0f0609ec2b6823303c208a2452c43311493cf60988f3c9fff094c2bc82671ffe1b627bfc4c3097a0bac7bf51b5a07e083a8d9d0a3230146c612f80df225a108c2a681e304a546be2a586ce879b12340fa85632266190c31e86a70b8a0f342544d3182d634c47894c9f82d607d464f8578a35b078489051ab82620a328d4c7930b65468e0b5913383ea0822896c25f22594206165908096630fb41fb8b30a05f468c898913304be037c81751a78c8a08328d2c25b03fa09ec12951a380320d4a46bc8d72346234c21a88e4a34710dc21e8ade91af10e4219843b11ad4686476843d15cd467e544843d117d467681f820c8c8309b43204d81874212026bbcd771b0203bc68f4fb38b3207f47d94f6f858a0d4a375cf6f0dd61be28cdc26d144134c60fa8c9e9a5301340278d371a6245c4027804d05ea07842648d28a33315ac27644eb89d615e28cbc2610171465635b869f20e13d161368f44a197432c2615193819e3cc28c8c019002a02d28c7ca9d152a46248c6c42b152d462e0fa820ca31315442dc85aca30f0fc45845185847a2ff28c1c6ab0d7d46062b1826d0b6545fe05280cf02311bde37b85b0980b3d7c6024f5d84d61a5c7ae8c0482b7056c0a684bca2fb429c8bdd13f0de545e61f683f915a545de1fb83f915b145d61739054a2e7026c07246418c8240f28b8c4ef092e459a8b7c0a9041d439627790e4a2db1ad48b5c6c10a41429e2af90a6a2d3123488f51678ad6138a8b2c519156d407680e8c96a2c7146459351619eb2083a8afc445088e2c12317c62f051913ae27586daa2bb11248524c87891a321c8394fff9e2a3ffa8adc26721a9456605487a0a2af00540bb51558a6216b205cc5510171454e7988f5f1ff9321e64385088ddb1bb42bc51518a2e392a8a7c4ed09ca13cc181514d875e1004240514b85ce13027bac5171ee945262e88ffea1a3434478951479f4a145c8a2c6b30dea16ca7a2cf451e25450e175816f098145066ce8da90b5e369289fd0050d2d44f628c90208f5b02a43d6513b8752149a89cc3f507ee0fa456a513787ea0fa4416512990ae443e1f8884aa1db1acc83250878b32421a057c031015d43a603e90e89f6f020409a4eff87423bfa5fdc07f17f5105e1e084169c33097c7db4c3180fe30c207bc39501ed0166010805882ab05548874be9871a38625f2c02921d92f8e04d80c697b709b47b14533808214ca5ecc04f0b2e014c5f28f4b17c601445ed81e117b207945f485430a7644a289ac379037a44ce898806a82eb3d440ba5131802a0d4a897c0df084944b606f84230a9a095a895c04f00a23cc2894c4c909da0bd2893c54104a144960b581aea24704ec242512183fa08a288fc169094d44762b085b08e6b1cd488dd1150d6a446636091178a2e148a88ac05300a23e92889c1650e8502be1e980aea223005c0088176a21f08640c4510d82960622642cc850af143be2a584e89ff7149c7fd857a9bb705240c148d5885a23526a1c2d90951235621d843911a934d669a8d431bb5436642684310f4d3bfe18b90ee95b7146428b8ada8d733bfc67b86b919f13bfe86c8efea217416c29150898146422213ac07f0726)) (q (ReplayFast.packedGroup 6 0x1734330852508ce0a2c133826d23de491621991cea48710ac920c43312b948fe5ed8f619ec244ca91ec5610ac6264291dc517228b451491cc48d0a0948de28b8504a46b05a481f5233a45240c2817c0df205e109285fc16b217e06bc914c63b0d51489e2298f80a4370de408b5217886610ac588517b886645ea81fd133207e40c2908c1f5240f05ac8fad0ad206119e633c8526a37f149c8d8d103050d46be82d8526a3370e841c2517b88562a5232ecb4512f212ac34f865c8acf12442b3851503021332820d041041144e60b481f5215d3a2e627830a98c70454631811687df0fbc41540db82b6036a418ce8b106144a628b8ed0a207173432f50e78a3248027ddc34307053c661a182cf0705036e06d85798af23a66219842b13813a2e1f5885a87df0fbc4254579938610b44ec40db84be15e406d85bb23a63a2c06f8e990d9d301e0098c069d33037c12f854d040a109c1a98015016a43ea745c5792272036a4d8d0fb09b700dc08c40db84be26c406d80df235e3a2c367854d040a109c1a98015057e136c87d420384be45ea06dc9b10406036c5764e95952a145c8734b13a0c212ea101c2031362147c28b81f11d35080e8f5820281b7036c2b5849704be142c5a184bd09760b9490d8b13029607ac2724e2383c2086c12849b182b626c45764adf8abe2b424d8c0db23a6161c4d884ef0a3e07c428b8e7e9363080c4d8843508662b92563c25f01be45ea4d8c20301b613bc8e985870866147c0f88b270a3239fa3fbc2e9097d136e7cf84be8407036c10185bb23a6388c8db8aed2362110426d84391081136e51187f703ea26c47c3420389b6440c74c8ac704be2bb4101814120d1080e8d782031f752b1e06d84f509de147c28b8ac715da46c4220843915f23ddc8df4ac7876207c456f8ac7074a3a5274cc4db1c4747d458e44db81b6440c90384db225246c4220825f1d1644a48e985171c453a2e285825f23360bac78c4e2389de147c0f88e231d3215341e784271d160d3c1759214a253474c5a18f190a2e44a226dd20704be440c54b851709b646c42208e2303fa42945114e238a2e1e5429144db81b6097c5a18f1909de136c0f88bcf0a3e388a903c25f22062c745578b41236211048bd90a5147945ee0fe86cea207036c06f9103227316ec8e98aeca207440c21680df10c944a6277858703e2449e28f8e7e9d3313bc2c281f10a3e3a62881c25f01be2c7454b85170a461afc78a9181239e07f488187958d821afc35a8f150b6216dc2948794a20707f458e825f0a2e037c587840d0a46401636086bf0d6a3c547d287931e79036e80280db0af2431621984351371401606d8579137b270c21c89bc8af3036c2bc8afda24e2bf27c3c5170ac616c22bcc0db0af210cc21a883a8af344a488180df1f0e469406d843915f628640fa855d2362110428b90c50de21bcc7b4900504160f442bc5129a2062c748d884410a2e44268bd90c49f0f3e1c88480db224f10cc21a8ae6a2133e1c06d8afd963e10e457e4f87a206036c8d884411f0e10cc21a8ae50aae145c86286f30dea40142e6857908c614927c3c25f01be442421c8afb151e145c86290a50df23e1c50c510984be2c7454b8517218a429437c8a231f0f19840fe8f87050d3eee7dd82c1084d440e06d8aec84071b3c8cd8203040a4182261c5a309853d4624b84be95d30fb45744aed95da3d4287dc06b0231406628b8520a017004c00d82ee9ea3481c21a842b15b93d262a984971e912aee55d8435158d3c6612f91af0a1612ec25e82e51ea2486a786d0190aed383e2b185b29687142c00a806105d6484a589d00b02e2080c128486f8ac644221faca3f07ea284a2e7c5cf07ad068621981a08fef058c4af44db82c64732235ca2307f2283a14bc433085a2a8a06dc0db02b7114c8d840dba1f6036c0ad41a1885a2d0a06dc2eb04be068436780db0169068610280b482b7489c87d82eb05ca474c285825f0342056c14b8299224e2c4a14bd0fb0342142c22782e708060bac1728b130d3a150429e82970979056e0ad921a852f097c17582e502360df490d814d04a2099c4378f091c1e118478641a184be489c87d82eb05ca474c25684b708d60a5c3fb8b130a820682235d0fb04be48a491382e705d60b948e9869d09b604c414c87f7162615042aa825301b6040c2354b13a436005c1e492108fef07842b8d21504a1136e25b84ad04be0bac17281151e32036c2b887f70a82136c0d0d21b034205723fbc553220515c62b891388d3b44a490b446ba1f60b9c20192290192142c3fb8b13070e0e84235869d200a15d4219922f88562c5a235c46b245710cc8af4b13889e10cc58952298a16489c87d82e705d60b948d2878301b607848f8856f243613ec0ad52278b7e474a3fbcdcd1cb63a8c10987f6a1f7474c285922b22ea16fc87d921300c248a43c185710a16484c91380612273484490d5129a27244a2915d22f245548c6435842d10ad48be219842b109948ae28590fb245548b60638226a457142c12f921300c248a490d922b242f485c438522b84060944133886f90e23dd443752298342486a913c25f0a9a48641e450fb8036005424c90fa9e333c641e452258922145428252238a2e158c7ab5221888e11144e6521f84be1b3a90ed21504a5486e12f9215003a486606d86cea42f) (ReplayFast.packedGroup 6 0x15042a680df1f02109c1bc811708e23fca74cc6a322d536062168942965b14542914b0384da42948df84411b012bd628b8972958b2574225c51702ca25ca168c2d1077e2b9c2258ac508722c0a562c25f01be095c0c9825304ce45ec817444b95ce2ca4586856104be037c129825704ce064c91d42d185a2112a519cb29144310b45a547958ac212344e585170b621bc437986b50d5e48e48dc8a2a8897112c594842d243e2d2a346d2290361112e225921f0d1310b432ec25f12f62cbc2b0851713be05ac8cd85b304ce09440c98fc7247116de2b085631465112e58689670ac2487c58b844902ca1162168c0db05a246dc57a844b0b6b21a421688548897112c2da813b166216e412f85170cba0b5c8398f3d0d421a8c0c98f150d8209442908267074216dc22091228cbb283456589510ac626dc0b58b0e8b6b2574510921113810b4606d921f05a210b42258a9b12ca2c2c22483c10cba059458585610d1228a48f782670b6a1bc437986f50d461a342e684ab07c60c3c2934689a47e272232ec42d1c962b22225c25f07af145c29185170f2a103480242d181b6487c1688b2d12f22aa458a83bd1c962b5c16b844b014a0f5c34486a720a5112e4bc865d02d62772168c0db243e0b4406d8e4b0a2e112c8859072950f1b04291444b950e2b2c2b0920923fe283221fd0a10b650b4612f835b08ae03ac21f8b050cc6145c7258ac50a461b043ca90050d46112c83882d1068d392e2dc8c9f88aa453259fc56b167d2f0606d813b04be318a59fc5b908022cd6279858c966316e4200904e95eb097c06f827d04a52b9e57a842d085e2b9a57acb1708722bd251cc48d1781276e16b90528ddb28e48af91dc877f097c06d85990a224622101c3bf2395056e1df91c281b7056c06d820310d91bae2198b228407056c06d8203223a485a101c2030866056c06d825f0dd6485c58480df0aae3ffa375cb31230d056e4ed815b0dd62c7488e8b408dd71bac10189db02b607f448c89950aba1bb24f1ca371a6225e24edc9e30406276c1fb885493b7056c0fe820313c6155c4ed84331452327c4b24279811609e24f1c9db0dd71bac10149db9d3244740ad45fda3be129a22cc517233616c20adc15b08b217f44c0816b23c2080a2fec48d0406056c2ab85fc82b711644f184591232056c2ab86ec82b711640ad89e488b310ac22c46ed891a46f22e8c5570dd9116622c8203166a17448f586eb8aae3c422e8c6eb243248844ee85d10f0607848f8856f13b6147472545d193ba1bac2ab89930ba23e1a59ac20304be037c1298257166a099c2ab84331e222c2c22390d4966b037c8d281930866263c4df89c9088e3c4a22cc2030aae2cd422c924102d642b48f546eb87e20fdc58244598406097c06f825304ce116421986eb0aae45244ad46eb87e20fdc4ad445981be155c12f816b08662cfc1f8846508b21bac5494b3f967e2a6c788c48d0bf92cfe788906f09d52cd659a8e9904be037c1408252966b080c90f8433166a0fc459f50ad891a3c7a254d0ad09513e2e293846705193c4e2468f8a978305ac0fa8bc0966b10ac9228f131529080e0ad80db2082056c10191a316a6260c4f291b302d607f451f81f50ac625ac59a51b382b6080c90f81a0a34710cc101511d8a9a489a551c6350cb5080e0ad8b1f040644745158aa323494476594922f091a097c06f827d04a609542a681931f0211047c5c5171f0e3e2c282420382b62c7c917815b13962a74594848d12ce037c8268203145541360b591a303ea158c91f863d0b8a11041dd8f80a0832d3c2198b249fbb3f741d64f3da32a48e251ac42d14692cfe2158b0496570f3c1e891d8961f07d44b54aa381be48ba550c193035528b61f6885a925710b459f428ba09a1afa0adc15b051624aa4ecc26d0a2e46ca495c0db10d9056e145892b02b647a24e7c1fd23b644824b9d10b206124ae0ad8aa1236e12341458973139e24ac48c49cf85162a848db848d13b228b44e781f502d641024ecc28b02b62a848db89730ac2112492a828b02b62a848db897302ca2a8a4b9c9d912e62cac51a816b0ac207d4587896b891a0ef42e286a10c7a12a41ea820c925725ac926892a9547273c91e92589543056c576828b02b6123488e91ef04ce2a8492b91fd1e7a25ac2b084490b6a2a8c3784f3d82d6145c8cd85b70b66103429591bb1e7947f685191fca433097c90c4aa38d46447a550c94515462a844d5816b0ac249662249248a3fb47f44e7525793b225cc92c816b0a2e466a88ec48d24b6447448c897312d624ac28b83c123021abc379511da4ae145c92e816b2336460488e8a2ca337123437886f50d4618d435a85cd095206c4281919b0a4949764ca915d139d495e4ec8a3524ae478a92dcaa3154226ac500924d8ac20f04224924ca4b347f4595525784da28d25e0c569178244ca929c42d12e5457e2b481f517810a2e06d828b02b6485a145c15b23d60a2c929815b086646dc8e791cd22be158c92ac16b2491487e06f921ea2f711048bd46af83ea15a4357525382b63a628bdc51722f549460678114a49b07d4926524b924a05a4925524f82ca4922926d02b1f0d492e2b192498a2e16c4923cfd1206145ee91c8f8b0b6d0a2e0ad917b085610cc8af91eb05161584582519b80aa0b3c1a1919a8517145c2d886f50df2)))) (q (q (q (ReplayFast.packedGroup 6 0x45c595c0951f3d2c5e728818b19952c2e0ca81aa87830f041f683f915092c0e216842f15112b5e83c850486cb0d94281416782ce3ff2502c16314092b161358a049583169408d4ab99d3a3acc2d78eb6923b09b4135891c928b25042198944952710cc21a8a888d5f03743574949929216b2528c03d0975290e0168bfa947305340d14a33802e31fa4a4c949022d288615f801c86af0d5c24c82bf0981283e04480be93df14040cc46cd984a05ea165c2cb06a111ae23583fb13dd104e80786cd0826091213cc24104f128361358288940b0a1c3c58ffc93f73a8c76685af1da127de1e380dd06a6109a4f7ca09141e0fdc5094929832a24a24f4c53f1909269e2b789b30a9d254e4a989a693c7008c02549dd82c606324ebc1631ff9273611689c1813e153a4d9c1ff136526de01b8b749367080400e49a794a209cc502499b9cb638ac0c58cd48b6b16d44134993888244224c8c065070d263613589ee87eb0fd4515486587f2295242dd22b10ca112442d43efa26e0fba4c5ce49213233024b8c03b0169256e523827313f5254e136826b13ed192632486f292a315b4497494d812e02642a7494b846a163a497c201045124a67fe826b180921667b091808feb09ac89e46af878e108a32ec26b1e2d16de1348bf08b6b20641f6881a88b321341f68858840b3e0489783c506a5034e069820501b60f9c2de813b0906121c12f845501be487c08b853900c20dfc84343d784ce1c42102c0d3040a2b1c1eb85b50b6e1a2451943d7a406034c1028ac703fa11641eb865d085a259a1ebcac703fa036c2dc83d7193e266a1ebc25f07ae257222cc2050b6e1162344c85507da218222cc1fd08b22b1c344445988b2487c32e445993962c340b58561089211622dbc0d3040a07f490f85b70d5e1e564d988548d5f1abc4db816b16551abe12f83d7158916de10281fd01b6487c72543cf9316215a102c205079e034a2dac79512c912a61fc884a879f0f3c3e083ed0f850f3e25483cf091a21521e7c3cf137e287c0b5904289530fb443087db24221fca1e7c55b0fb205ac78f43cd879a0fe41f6894e879b256c1f9894c879745e456483f316150f0654183f31525081606983c1040a12341e6894b123624bc13681f50ac61c4437886cd0796259a1e6c3cd10d616dc216898c879b081412f80df0d9e07cc4c9898d02d60f3c25443c1879a034c2da896512e20f041f589528b6b12342da86af1336244c4ad8925249a2572357ce4b01b516d606d921f0a821fd44cd89c0879b034c2da83cd13660f0606d87f50a82487c49483c0879b16d406d85b907ce1abc1e681f3240e25441f589911606269a1e6c5b50d5e487c4db842d079a0fac42c49b7885a26da4e4c3eb0fb526de4db83eb13991abe06d85b90fea45342a0921f08a916d606d85b907ce1abc4e481f3240e16d24e4c6af04be487c1eb8e949383244c91a8924936721841f5883693371f0c1f587bc931720e41f5886292d7435c10446ed958210bc56b45098326142230fc0df084d08165218ab904da08122dbc9b313ae266c8ae89de8a130d0c2844205931627a452191e31571056e246850281a7034c11c89c101b6034c2de813b02b6097c2cc86ed0c3e153429c85ad0a2208142db461f8dda487c2dbc42d12d508e606d85bd0276097c3c1827b03b20aba069c15b0b6e07f44e080d312d608e4216861e847310b44e440d38a72097c2cc80d30a2208e42d649c18406056a069c57301a5268e216843915e525ae4f189dc8ddb272430fc9651a6228a22dbd21f02b6187c37685b68f2b10b44bc46ed84be15ec36d86b50a2e3dd43c992388c3f080c4e491e712c916de21689dd203625e2168c5cd222d080e28b90171ef9056e16882030a72097c2cc815b0a2216b4573823981b6153412f80df1f02109c23b8353022e0054035415b83fa14e40f9854d01b6097c2cc8239027616f42d687e702b6081451085b7085a25ec597816b12d5081612f80df2436109a0adc0db02762c345948205162e056c2248794840b081412f837581be318a11cc1fd03e6264c4c680d30dda123459e8b4b1486457455c40d383fa081429c854d01b6097c0758599047e037c7c08427069e033490a823918c6007c030847708e211d46ae83751d8e37346fa8eb117f6187c069498d92ce2ca45158a9d131a123482649939366272c4f489d71336123428b83bd0ac23e1a376c42d165e0ef4376498d961a259c5948a2b14722c5a101c203077d16d64d28b03131d080e1028203131a2f0406f85b4931b080c0fe86af0fca3c4c494c42d155228dc13691e48d5f2a6c4b289c9238e28a21e0c42d13b9080e06d81fd040a07cc101813b17822cc406f83c10d5e481c4ae895b0892492a357c9bf131e244c4e084490ad2493a101c0db03fa07cc1018f11085a1aba3fac5b908023fca357c48d131a1fd44b489291b020ef435743cd82d60f34506498d9c96264a4a8c98d1606268a1e0c42d091a3e344b48929078225427c6c9930feb05ac81f87f4932712344e68993136e0f061de85691f1a41ca101c48d03fa07cc7898e951f8e0f04101894112b62494357c6af0a2e1bcc8c043c1891a3a547e3816b091a40fc8188a1f0d4215841e085c49f8f26fc4d2898f247a145c1e08f87a056460251cc3c114713c4e06d8f118b72097c2cc918903fa) (ReplayFast.packedGroup 6 0x10c1ce9001248a020468b924b1a05096668581db1a0e026c68081dd1a1e07646848241013a096492d8d130992203a92dc0190615496604d8d011a16077468781d91a1209040ed8d070292495c04380191f963e840cd80d90a02102c1ac8d14a4af026c6808127249f343c0ee8d0a89c3102c22a44df89be13842a7468387260e8468a8daf249e140415c8682a1070f842649082a4ab010c68480510ba619dc91dcd0f025633fc093923aa49f49141d08d151b5e0e341d6524d8102012a925cc8917222e3c683818b1a1a341480f82a11767070c0df8bb2a48f17246ed4d319a623442922c083191142a61878c209fc30ca4184418386522e32004c3352051001e0ed8d0a800b04ac0208213000a3f0c7f08fe70012060a002c005000e42a2920c1db03ba341c68781490426420e0c18f932105270604e89c0a47f0cac68e523d80a23f0a7efc2c31fbd48ee5f18d00a467033467f522b85423432914c41d1e9548865c68d14a43f097c08d521d838226da182c32706091e2e143878b238133d667a8ce7062e3bba67ac30f062633d2501ca9904d629a24faca0304da09ac4fa521b923a247c1398930940328041398a4ca4331f043cc80a90f6d36be90c8daf06c6345a90cc36906ba34522fbc5530bed47fe2038c58a337004c0345185807a0bca337c07b0cdd45de2a89184969f00dc2a98b4e8d071a0c81a8348969f0afc8bb4b258aa208f45da43f1937e15445928b4f07d20fc44e54b4f964a15448ff919a964b154c2a88b2523360fb40b48b4e964b154c2a883e907e22c928ffc3ed13c947f62a8823d16e538be15f82f08017002c17e4abb9c5e397c0c58cd88fd72aec3f551f184d609b44f851ef8142038a8f4c7a323cb1e9c1f587a895bf158456f51e184c602ca8efc317061e33a2826c2f1003641328eec01300360bc26b8c43b087a2b8a69acd351ae135ce6b98bda9e4b143c79251d98aa634fe2868f46932f34fc4cb50ef8a8243ba077c0ef02693dfe2858f7ea397006c00c8206a393142c25d48b5a39222d421988aea39310dc21d8a66a38f00641e291c381c6109a8deca97086e22fa47fc8ed086623fa8ddc4370866239a459c8b3086210b445748b3916610ec5324fd387160e1c16783431fa515c612e91bb033e15c28ddc01d01c24872506c5990b2e29d221fc26b087e28328dcc26b1ea73d4c5064b0d8aa62c325d7c55318662ebc61b47d18fa21fc48d9c0a90f39468e0418c3e964b05a459250398aba40e25fac03d17ea0bc24dfc3d1137d2c360e08172961314b4104413980963f9409c49bfa34626fc2a98b090aa2478458651af8aa6154427e51a38aa62c240b489bea337154c58c81691385461e06f91a481af035c7d6517b86e60ed28bcc13b090545de1bb82f298f70df463d516d810634c28b5c7db0f5202a4425424983ee0654124515fa48e1c42786c4910a2a3c324eec68b13b94576343863ca29348cc585514382ca40c271cc22d139a031a657ccaf063238e289ec16923c1448e28684bca23b0e9429350a18876213a847d1af0955417e2a9810f070214348134e4f9992393c0c58e209d270e3c1c98e929f2316ac08b4dd78112047c7c84d7f85720d2484782dc927700d4035490f927605a44874d7d84e607ec1214d7b8aba15da6bac5190abe3d5a501ca4f04e6280a6b9d0a120bd34f66b980f301da34f26b9cd2f01f2375a4cbc9971a2535c668c8d7501de35fa4f3cd7101de35ea4cbcd7d01de35ca496c16302ca279a486c90d132e058c496490d82d205944864c1580fa03e45f28c150271445e012804a817f024405f50d781220352867c263022d42d620e908a9ed70fcc2ad85751ed64702856c11f0265039620580e4a1473e6c1a550998042012a02bc0570f9d19a6028804f1a5500ae077802b00b5179633485e4a12316e42434be1810a2f82843c49709de12f283cc2c5061541ce1b581b0a0df428c89e505ba07e109c25f9053857e0d4a2fec25b084e0afc13e921c8bf714a42fe4179807a17ec0bc504d807a05e2821c18502e140fe2a48427059a0d4a817c5171d3240c2815c51922161d0a252c52120b6129280dd13d1fa21d0a802d16d0a053ffe2dc84010b193fce14f813c9f8f143c0f846e38dc60622745c023011603b40408b7581aa2dd4025421f82aa0c2c745801b043e06227dbc38f07ba42427d6c39505760bf2191c3231f513e36045811d01a930a618f8363185131c622f81231f6d17ce04d90fc8533008c2f9429185320a442d64bd5825a2f52299cbe518e214ca7a9cf530cb53e1e72d82131d450f9606f854d04a50f0e04483c307c93de675484c91d3d3d8612f82529ea7403c1224f1f815240f2122c1f7048904ce04081331e273f940254f1186263bc2766d1810c923d52763c54b0a7a08b274ac1f70b891cce2af87329c9701946324e2b8b7a448a47ac8f5239137d62879142967b143459e4c778b2e31dc7bc8f4b02f5030602180c09b0301047d64d5d8082433a698c31d004e012a64fd0b52005127624e830298ff3d4c4b84a1d943a10e45144c058152400a5fdc03b05dd2f0651b842d14510fee8bb8ac907f62c72581c1ef03ad2a365818a8d08722a525bacfa10ba92afe131813b02352aee13587e889d32aec2198439157d11ae2b784e887eb11ac1fa4b3d893605b425e4b2f8236)) (q (ReplayFast.packedGroup 6 0x42ba68cc51910f1213e285834f05ca0e22418c12302421742416c5171d3241c2145c28b0a41129628c84a4895320b41f984a8905b20ac1f6882c87df0fbc418884e9a2f01447f64d158aa216ec83b420d83ee0832689c6c50c8534460b491d6845b08ac0f3822c9a1f391c1208e509a1b10dc44245e58a4e173432142db805a0b6c2f2805a9a1705ac584c6a31ed22c24253422984521392299cd8b1c0a351c6dd8e3f1c860d842994d0981be1152683c11f026914be24585650a5d25ae0fb896a9a0b00ec8c882f09a07313c1814ba180262e82680c0170036402c7bf82f08d271ec442980a90fc51a462de907687fb145c91c407787360f84180407387fa1a44349866b0c260bf403b8073026933fe33685d505fa01cc0254c71863e31c47f2924c99fb022c14c4cef872e3fa2644c117006604525eac039006a04625e5c195244924f6282893d04852f16627830693fb26344fe4b6d8a6214ec5b64bbd8036068a5d9c5192216444a346c68d094d2e4679c84be971f39ac722818b19f91fde24b84f10fed2c7e1328114945b46c42914a19a206148a438c5a30b560aaa1c5c3af07150fa650c887110ae0fa44314a19943228b44274a1987ee443a420c83b10820fdc42449918a7e153411548ff8b7a098c7ce47eb99ea0c7467746ef8a1e0ed2252c48b094906a60d48b7904111b5628684c08d0710e452d467d81222f2a318c2cf0686392a30dc1951af917fe50c84391445137e47f843b086e2c7a234c50f01b506860d0922f163d0dc628789908453152c29e8228860b1fac13682731001096613182ae833711c422840f782963f7a061c30d1719010623683b8800b342c36a80411a2e342c002839309bd0016685825901ee34240208d17248a322401f80c300a23f0c7f38ddb042200140ee84691a1d030e3418d0a8083342c68e804103b6341c06181d91a12052419583b91e7e347c806825903e23f1c0d2819b0c363f2c4f79220833707c46448b910316376c6828211037e34348c48236818734740208f3f1a3e0764684900d06b609640a481dd060a343c1b8837b1a2a34441cc850105720d2433d867d1fce18c46ed82730335010612c8d1d1a2617fc79f8d1f018601041da86ef06b60e7464481d91a120c141b8837b1a2a34442808313069240dc17f46ef85760adc68a8a731a2101061988d11056e32241988d11004e0c341ce82ff0c16176c02045ef876a2db41dc40c38daa34742ff8d13191217bc68a8a731a220c4c6898d1d0bfe17bc68a8a731a220adc79f8d1f073a0964644803f05fe3f040ee86ef1a1e340c0ec8081018529ce19890f28ddf17fc6448b91171e062c0f88bb31a0917be68985ff1e7e347c1ce825919120aec2f780811a061bbc17f866d1f9607c40ec81a51a1205244f746ef99120c3418c83b908f634622f7c0531e7e347c689839d191200fc0ee81f103b2069491d8d090bde14040a486ee8dab076c683468383ba48ea2ffcd131a2e0e3c6449245007e00140ed8d0703b234240ef81dd1a3e343c91d923d1fce1b541088469842648ca182cb91171e0a8c686425983b6341c2628d1d04b2077c68f84c91a260c147ea84691a2e40347978c6503e111a60ec8d1d03be347c0ed8d070992344c26283051faa34546448d0908d23cb468844698a020e841cc8027063a36bc6bf844d894613e2182c30d1a3a09640ef8d1f06560cb41938d1103b2342468c84c520f2345c341845708d20504681425983b6341c2628d1d1912077c68f81dd03b213246898c3d1a22009c12c84f91faa0c1468b900d0a160e22182cc89063a2b6a12ccd1d19120c341958d17248a0e4c92a8041a49a010207bc1d91a1503661c7830f1779030e6848121247902f615e8304808348ac68140078246408a002c0bd1a2600141ce924a800b01040038d07017a344c12c8cff0186036468f84c9000a493a061c041000e341c05e8d1304b233fc04380711a162f140ef81d90186347c68485ff0992491a06cc041000e341c12c8cff010e07ac0f28d0f1a1204ac1098a728083001c6838bd51a3602f4689825919fe0f7468c8041248a345c685846d178a077c0ec844d1a3e34242648ddb21920362020c0bd1a26096467f83dd1a322f5468d8041023e0ac46814041a49e096467f80071a0e084c68580071a0e02f4689825919fe01040ef81d91a3e342426480511f12376a06cc0d91a0202f4689840b083a03dc68a4bd597aa001c6834bd59a1602f46898f3f1a3e132405e8d1304b233fc04381d903ba342468782131f262f5206ccd0b01b2137e0ef8d1e81b3342c05e8d13000e341c264825919fe049404381d903ba3424687814924820904109908307ba1b5426f8d1b1a32186c9228fa11a2e43fc06c44df817a344c1ce825919fe049402780871b01028605080a309bd02f612c8cff017a34c46838213249d34c692d84dd1a392f1612c8cff03ba343c0ed82131a0d02f600c8303191202f47a185d91a62342c0398bc49a63347419583271a62345a05ec0bd00ee2f1468540bd84b233fc04380bc978b096467f80410032076c0ee81d91a0e343c684812b00a22f147e192451a2e48fc1814f939f26376a5e2cfe7178a376a12cc2592497347c79fc1df1a15096692b809b1a02013c04f809d17222e3c68581db24b209646448d1d24963cfc689524b9a0e) (ReplayFast.packedGroup 6 0x10e444949b9887610f44dc48e391c623ac21c88dc91c710ec21e8ae491a7235447188d29437286c21e88a6955b2bbc570842f16212a665568433153128f68dd8a3c95ef46848f78af6947b48ac4734a159ae223a24ded0c5137917fe50a85fe945328f42198a28942b10d42198a14a33f467c21d84391179288e3f8843b0f3922964528a23086e228a8ddc43b08722362450c8a1142a10f445148a1887610e445048f9a37623e458c524182c6253a91fc5570b653d5613687108c8f18f43238f54914b10ec45243f987f2214291dc2652089473604a8f90a12f490c92991cca0f70b948e4422b813e08aa01cc0350072046a4e1c497212e0af46424897912e225421b89c28a0f0654124907b0a0d3c862de8f2095f324142104ae395c62be421c8b1a866f0b9c1d78e991e960cda5ebc59720892c4e2868b12851f0a3c5eb4ae9853e12121fbc3f715d1476e2d291daa4733df4919c6e5245f198436e51bda37a217246dc43911b52b8e219843515c521b643683f710a148ae21e8ae0a443004403551ef88722c62644cc8900d6433a273c62d0bd11276273849d09c9477e0e788df03a529be216843314dd238e21788e2a3af115424251c781f6400a44bc43b112d46f61f68850845315bc0ee81df045146c65f18230a34f099c81251a1886a10cc57048f9a37610ec47c4e2f86e2430c01e8e2ea30703f40d84fd983ea3f628bcd203227a1f9244fc89f087628228adc265229f019408b4d478b7a04ec12c41a38276351a0acc159034545368b982309d8b1a843559238855b07741564d5b83ee481a6acc48b1a21355e6ad8d5906c20d746ab4d599d5a0da46ac4d5b9ab63b141b18eaea22703a408c510f81d2433a881d03d21e7029487950ffa306148a879d1ab0ee53bb61328eeca1db472c681509d8a92153484e50cda19a1e8a869c06707091ab635a86aca19b02a43ea482985b220a2864c68f01a5430621d88ca9df3143c8cb4eed8a1e01940ea4df79df23bb420a8df687cb097c1f2861e943328641464f81a25a3e040cf89049a4b040409e49c19382031a690cd251a4142f6220915aa15f3af472d84c91da13f262de82631f9136360c0886e986b363461a8c94a06f10047b34f3d832a3cf26dec18b1b79382e70580f91aa9409612f90d29f0f102c06a4f138ae608f26eac115204a044a6a6cd4d1ba93c4613280650a1e075a786c2650a1a4622038c07100953c1609181349dff020478981349b9b3e1c6e64ee18ad616426e9cd4d1ba5136e01d84da9dbb3b7467b8f111df93b7677f91df19e13b6e70a858b1c3d130e05190fa897f13d426184f50b1a14f425f48c991921482747c49b029612f26e8c393073e0e647824d3385e20bbc28590cc883301340298d32859710641654dc984ba09426a7c051009a014c6a74dc187ba0f6c7474d4d9a9a0f841ed8eda9a9b3b741ee8ee092170f646e449098b2e153c482c3c7078a0072469c8d511a523ce73b83dd1b8114be0b491a70a5d23b618583388ab3156478648df806a05da0ccc149033123461ed80be8497092c8f748c986ba140a463c25b04a122ee21e84391191227621e883a8e2b468421d843911bd1a6e3f887ff07da1fca34cc1f11cf11a36028804d1a991a2e79f90371f59196634581908b8b0594346449587b20f6c6e844939ee20064612416780ca143c90940a784ca23cc2b082650d32234413088c711da227412e88bb03ee1c5438b85c51216124c24a86dd0cb6197c7b4900f0b9a059c80185230a4e029c1c984ff07561a6c79881270485171613288f311da098446383bd113a097445d81f70b8a196436e469984ca42bc46f88f311da0ef444e825d117607dc26f8561218224148ba90bd1d32242434c834321da242a860c26511e6097445d856111da0ef444e81f71fda400c31e85c5091a242a85ec265215e237c8ba89090922242a857c265087223b2854c16912d5427668184ec9ea7033c7a95099874e149a842c52b2139420e27890cc9ae712042438441026235ca825c187046118fe144863f0d2d3fa60ee8fe8a047412c32d4b13967a2c4a5eec03d17b9405e42680a90fb93fb642b87b501521f9a7f4c1e30399225e21988969fcf230c13588b4845b152c1164fe583ee3f560b491f49f3b07dc8fa48c3a37a10ec21988c29f2f09ac8374f93a07e13027c6c2170505027604e80cc9f1309cc7b140ef823a03ba745c11d1d1531c60138c70869f0d3c8e3402b80fa00aa4f4c54913d1034e25180d29e7f0e548604bc58a6a2f12797c5bd22f13bee1c790a89dcb01ec84c4ee381da3e326aec5b9229919a6026866899eb3dc400c8ced83ba1b324e6c20113992c0e1308b0299cb15ac8a749e9878a27a21e7c4a9079d03be03e80ee817f049405f407787c235740c0807699c310741ac47eb8fd633d418c8315062233923f5c7eb19c20c7c18d8cec99c33b8c1908ce08fd71fac7724ebba17a3aea5e2c53d0a96150c5e24e998a160ebc17383829cd7036c28790849c8b128c27b4e3f8ad645c40f490969c0b18e40d84bc786822f1c19f4dbb89e64162271c497212e07a4271415d830a05726d7c23311fd360628c8d7f9eee429a6a3c5bd04c63e5c47f4d31a02e15da68fc0a524a11bde59781d68d1f143c7a743e38ac20ef41f1868f0ded1fae3f58efa9a3b13bc82b4d1b82d6))) (q (q (ReplayFast.packedGroup 6 0x3b3a3d5d0170f55130e76c9200830b0a9c497924704c6346424b916509e21fdc841856f224606140f1815d05c6154c4d984c320c106162ce82e30ade125c13185531366130c83089c1030a08c2344d2030d1124be2b983cf125d25669108882925f24bc2b98919076a16f409d8409090d255609d8263191124be101899e9233080c47141ff8ade0bbc15e81e103ca13b20aec1ff02b905662b781e103ca42740ac435786ae05ea469c92f2459220e09d8b1b221d1a0e90c8d988bfb241406e90da8a430ccc90b42a7854e480c50e42e986620ccc24042a79106154c469850d054e16d41ab82e91e422bb2174c17b032e26642f442a79126220c469826517ae246428685b50ae60ba4153855d0aee1b6c8078fd7014a2c7c0678ff50aee1b6478a86e10b9a267c90785170a4247ac22d8682854f099415381cf03c22552174c50d04ca037c17490cb2016136c48285fc92ab0a9c152898a9233165c28685531e8e16d246ac91923e1234e449855d2076480c4ac48a3914610b490189649147480c4bc457192ca10cc4c042e981be40fc36a82e905c609f42b84893a4061f92441c8a10b6a224c2ae81f50aee1b6c7b488d70b7a220c451843d11a647042cb904712a9228e44185b511ae16f42ae85770db63da42a988a304c2143487188d29107235c2ae85770db63da444981f50b6a3c7c2a9843911aa47042cb8d3f110545962788f509c0b381432150498aba41248fb514d8a1a154c34848a3912a22148fb88a29a6345348494d19a40634649004a5f8af61b842e68a5f0aae1b943308d310dba480c8b24a5f94be148a925c57b0dc225762e6895c9c4b16f48714b17962e3892457c43d115d491e90188e29a7b142c69e4fcd9e7224220cccfcd0331226644c8cc49d8b3b1481851f192be10d44aa425983b609624dcc0351371475683286ad0acd3b7e474851511f934f676f84c093cf34f44f38004a1eb1694242833509053b7e16190f495e34754216843915e125764fe852282b70e840ad4887910e10ec218895c910f22142168886949b10cc53c4a47949a10cc5234a678872299a500d1f114013b6628c88da99bf337c76c831d1dbd491628b887a905320ac4148832a42f0cc424351a1827a121a8b1ca21070d23be216843b11dd1fbe3f884390fdd4376571851d133d1ca624584cb0e52129a524c9fd0866145c86e49fd8a2e458a4c6c9fd04e62634524495b92b609ac13689ec9517285c1368a8aa30716e42c850e38b2e16b286ec51916a1436686c843b085a1eaa86dc45308453a8627e85ec9b97372c75082131cb1265e18c899699e710546794e0b9c16366a646c31f19193c260c087b099f333e4784831f063633da784cce906423bc277ac01905e133e677a8f09063a33e285cc3a51ff542c685c90b0a0cf419c65a4ee18b763b8258cd0e3163132e665c8311196d42c675e90dd19a9419e72a83171cb141360ed81e7055d393672690b11c3d39066588e41062e38ea69dc07b010234ea78cc4b7209939a67088d49034e391a65dccbb1cce0c4c7344ebba0ce40c2675c02300420012671ccbd19d614046714eb597022dec1878b7c9bb33b2466c831d1d690a2e28b828a99a73aec78c8dd919a542e685c8cd3062a333a85cc31921b541ee1d887ea96332c64758507189de416278cd0b9061e333258cccd506263af257dc2ad056524de49b842d1269056e35186b520e23c640ad4a97851a058c8c14a8f81ba007216cca8f05b22a5a531c9a320f525664ac843912c9267e8d08439133d294e447843b12c9267e2198afa8d3710ec34d4509891a3c74284903092af255c5448435152d255e2198439151d24ae58c921712550fce52983f314c5226e21d889a923310cc21c89569227244c2198918933b10d452c47fd933a10cc4cf469b885a23022dac7fd0ae616d434d52438aba40ea850c7a707da1ea221bc437214116d63fe855d0aee1b6478a85b48ffb080c3fe82030aba15d436d8f69248a490c3e652458406209492287b30aba15d436d8f6910aa3c7c3f252458fca21542ae85750dca198436d8f69220610e44235243a3ee1f92915c1692265484e25b90c2a3df3c440ec8eec8f371e6c21d87d886eb27dc1ba51eb94b20e9c5335159a2b220628e7d0c314420dc28ddc7d90faf10e43eb491182d2059448851a195ca10d458e507b95ca10bc58a450982be0b3c28447a588761e927bfc0fb051930a603d8c288453076c1144f5b88323dfa7aac5bd1eb527de00c89f68833126483d4221809e106204ec221013901de1cd8076929716e44a54c29805a30a271fc4ef1c7d34060098d009a5334a433445099dda14247254809900e0fb4404403b802a018c01d92128b6b155c2b9869b0d123d542da4b0585ae0b5441d48e191c210c458250c5944a10cc51d4f7584d63dd25a0d097218a2d040ca8a6ea18b43140ca8a6594ca10ac5334a35a39e10cc51a4b19a42e2c62862d1eb163935c651288f78876229a46ecd7111ee10bc46e4d71886210f45794b1b82762afc04a90ce898716742a7894d09852c4606f909f18c6025c36746498c921c42577c85108761eba1fbc43907ed2b762d185a5039d285604a80b49373070403547a588721e9247dc8d511a7234c21e843115b923a64748433087623ea474cb1b086e23a246dca151ae2236a449c9b9112a) (ReplayFast.packedGroup 6 0x419490684cb081a097c45d868a899b07f422ece23125d0dae1b5835f14aa16640bf8acf02c6253c286825d15a608545688adf244a156435d86b315aa198437a828d0b62462422e8acc86d70d7c52a821515be064c8f9826704da282c0fe8dc924810d7e10a8adf04d639042d9922f0df105fe0bf8a8714a905fe11f821515be2b442458ad30a3a05a42538ec51d761ca435086a91f5a1a1c314866d0c1613347e585db02fe19342e28ee5032108565618a55113a2a144da836b159e420c0b485bb0aa21d6c10a85130d1e2b4c55e8ebb06be40ba561c9b506d62b3c543c16903ee47d4569489d86d62b3c44e8a55136a232e0b48ac4913b232c505836b159e085428989b52302227437848cb9196099c10a85131459232e0fe836b159e1d6c10a85131b922b4c0c990ff07f91d6e4a789b506d62b3c10a85131a162a1a1b5c36b09de2b5487082150eb3144c291464996f229521b5c9b506d615bc24b85530c92253c2869123167a12ec0af816f0eb22af44d98ac312122ce23acc36b06b61d6c56a8d1d150a1d645628a548eb315bc2a985990eb11d6e1b5856f0aa640442f68a550eb307f4623464986d6069432485258ade125c20c91c905d632148218d3286d70854289875b0eb2282c465894f136a058c8fb86430c7a18e42e68f150362158c2d985b10a4a04bc1c8836b08b601fc79948cb941642742778ad51af61b6c7b488cb02be44cc4da48cb941642742778ad51af61b9433086db1ed206144da8ac31e3e232c8818f1103de2a1284ec50d1416125c10a91230976057c4da903915aa15ac0f489c2967310b45654649957a10e45614625a1822b0a10ad09d150a2b4c4da82150a2e480c2918ad50d8234743519169159d085656989b5042a145c901852315aa1b042b586a322d22b3c24b8b38842b282c84e8a85136a05f40f081f515a6145c90182150a462b5413382730d821b0c52a86a31ed21894463916923ee06342a58acf129e057c66842158ac6192410a509d95a6480c56a856b0aa2145c4da85230d821afc36486a31e2a19848b491810dba2b3c5058a5522e216640fe8d0296f3058c5858b7913ad420e56a86970dc217342918e418a2e2b4a657c31719d532b67208caf06420c54656503b82de05b400e4e45846a15b411e4ceb99d6012a4cac9950866263a4d6c04500a60e547e1466786d20c3c2f086671f820adc06c82dd098a3912488c911135a058c4a34cd189de448a4b0c96102c62712650ccd119ae10546504a3981b628e25c1cb83214d28fe51f84331455406e285914a9d2f16f47bd4dc5a1da0c0a6e1c56722ba40f2267c48b099d37060d981729b7b1354184461d871a0d7430e4db780a219da005cfab0cd60f841cd800b21e1353674b8dc11b8a0f646e14c9b91320f746db8dbd1935125624a8d4ca02f070c0f850058dde07c2784cf090f3907360f081db03993bd60088ef49fb307746e44fd78ada460a1cfc39f073a3afa111c1fd17c6088a2a4c53f0a912be657c8d869fa314643494f5f89de163a7abc1a307d13b660cf812c9d9f099c0bd46f784ca1bda763c50d13a908367af820c9b332cf400e816f1eb50aa613f82a88937143424d816d098134662cb8ef89a1b11047ab422b8456153a644c4472409318e2b685b90b1d1ab635685048a0f3df436d86b5201e454428b84410a0d2f165e28f2d09752d4e7fb8c629507142c4a449b385ca0bac4d9482d965210cc5a9482995da15e48f6850f00ca05a44148fd28c6320b4318900492bf145c76248899506257c21d8888983305940b48912922f05a40b2891689a7134c7634bd782ca05a43db44a1938212840634b9f84c6089c43882a903c2040c0e94ab18b4616ac15949e597c6436a2a4c5490a9a38e24e5c9e50866272a54eca9d08662ac25c1cfd1218d1f7e21987de8f8f1f0421987c6950710cc6864297852e2a0a58fca9b08662aba582c5170fc92be680d869295e33da48078a5695d301f460c4a9580ca2a261328b2e9507463454a428b89da0cb4272415b8a2e1c44145815b0de1298e1998335218529865c18059173d297e29d91548127024c6314a598036455a420c5731081295e8018d1f048925660e48b2e92ab25544ac80e885e305cc261406380c60bc244ecf69245515762ae8fd910c920a61d0902e8f4b1e9444e87a6893f210c42882d3106505765828828825b127c0ae4077825a01da50ec5bd15d1260644181c71e41246608d809501d1232602a8abe8987224c89e8185098610e42544865a2f2061451e465d8a2e2322261d20315fd12a69018b2285b70d9c04182da87972bdc89e89bc854f062c5c441ff84c6438a0c2c9810986125c25486d50a1a420c0c282a703fe099448c83c107da19741e541ff8ade275401b81ff05de073c15e81df07e7061c27643ed87e60fb443248ad94b210ec456499984ca2f5a4c0c4c3092e12a436a850d21060a9c2b785530b3207f412e8c47006e2752254c4c3095213c40c2857303e208f473e44a9830a12a42bd86e10b9a0a9c4cc8a571302287252bc4a9158e246250eca1d150642e45444a1d8872205a4ccc20314c5260610192390a4e29841d28a5692cb288457c492f83fa46c4129465d8a2e1972261c689030a130c925843914bd130e26182a703fa097c563857b0db23c5436d86b515e2483453147f7847a)) (q (ReplayFast.packedGroup 6 0x99406f81fd04ae27dc81f819f1f9a05bc26d86d4840b0b443278441137a17ec16c8205148d0b660b48ffd2152190c16c85cd0b3d081610280e08bf703840b485fb119618b4812826722be267a327c9bd02d217ec924899e8c5b18b45338a5a8c5b10cc4ce45fb82d217ea168c5ff05a226f22fed0a512ad167e22d852685a305a491591c50c861a9c2558a9305b10a5e139826d148d07560708aed212e0a5c0a9826512560754168826704da28d40fe825123da064c1fe86b70d3e45a42bc42d1a3da0b448fc41d5852e425c0708aed09be09ac0a9892b04ca019428791ed0a2e166c0c981d502be25ca2cdc48d228a14ac49e455983be079483144df94de299221bc97f0866258a1a7c06105d60e22101c935086624e2070c55901c223e410188fc81c310dc46b850b0aa60d3c26f85bb20ee22d447a85970172166c77c888901c2229447e861b0c9e3d648fb45598a2e23f221bc0e1086e16d426f443791860384452889704da235c28591c520de057c84388e881c3038426f834fa40623f2070c0e111f223f428b820392e605a444b40e191ea165c10188d70a1602e4461834f08321564474906f04ce3f9c44b81fd04a610dc0708d9911111566285856d0aa2165c8729175092e0bac4d9854f12123a3c4f4434f8aa223d42cb820311ae142c2d680b9118615b427785850b0e23a483782671fce07f42ac91208407225c2cf888904ba22d41a7922f04061b2476f85228b3f080c4748437069d16760b1859c886f058c46b835b086e167636086c903f318d47b48661036247041078287051a07e40908c0b086643a221bcb2d11f90d3e10188c304c2096c2cd88b503ee222447491c10c861acc5e588fc8407080c461826104b6166c45a8889069e23e468e84df02c640421a7c8b503ee222490388fc840723f421b85a50b5623d41018889112e097445a81f711ae0d3c2b785a91faa23e48ba84970856421c2778df5190a08640b68908886f080c444889704ba22d446b84df227a23e447e91750d3a3dd2101c1a5040605cc21b8433112e058c0d2828501661eb40f88d82886f225c10188f9086e2394685865b0d823e2a101c1a511ae45d429288fd09de1a7410184de8b37098c44b457d934a10cc4d5447f8ad610221b8c06f20890d662b5858c868b4334415424f971e077c72741b39b22362a037c5ed00de093c0d985e8849f01bc2cf85470a8614ec2a2850d0b3a0b941278ced03ad093e0da85e880df150c6fa859f0b2e054c286824f03aa01bc5b8908d0c59093e2cf85970a8614ec0a9850d096e093c0e98c6503be3d2c2e18b7d03b6428c03681dd16d213b41a284c904822a02127c15317be17a20a9c55304ca01941ac8a8306b21dcc132914f012a054c7cf8eec82a7054c2cd83590ee609948a7809500ca154c1b8903b05ca213c7259081049e3f8a1b8c1d91e21054e2cd83590ee609948a7809502ce154c29f853d1bea0dc423f8f5b0daa15f417382e5003a067c0a984fb134e078c2da8953046e2c5a23fc3590ee609948a7809500ca40ec42780e9033a0dc62a083590ee609948a7809500ca3bb4831903b109e3f64074435980ca0994286855306b20dc400d8019002a213c8e7847f0b3217f21b8c35900ca0994286855306e211fc7d186cc86e30194286838706b20994286855318f2438c23b86af207627521acc16706e20194132855306b216fc7358f25133230945a180190bfb02d4889435986e2261c20c894f0bfa0d624c3c4f50772484c8f7494fa07647ba2fec4530d5d059e03282650bfa253c0b7816d096e392c0f79063033a26d408c8167003202d20b3c26500ca253c0b7816d0bfa12dc725898703de418c0ce89b5023204ec00e81670132436a4dac40f109e2a3a4c3ca95129d25663b98b2b229d253e13280651d8d17f6032850d1606019420c8d99163605bc59e83710bfa0d621b8c3711c960b9c1dc492d8cc243ca48dc91b014a2fb4801491b80ca09943b9811902623d4a122c26b00ca1b7432d8f69201e400c8bf8244917747dc0b18e04913b0dbc176475b8102183a373c7f9244621d209cc081027116762a984c10b3a153a362d11100721b145a981768d8b25640b946c39b0e45e47f6468b9936393224ac4951ba5192620e83508c5310041d78bc68c4b01ac50a811a8bcf00e40b845c58b8a24b40b4891a8b8b24b44c3434b832e0d2c0ef85e8869717141a580150b2e150c29d8019003617a43168b971e9628845c984ed1d6a2dec18885ed0dce2e121a5c34b0b8b076c2f4434b8b3200645b485c503d607941a2806d1ee20d2c12080c50bce27aa2e2c5430a76170c56d84ed058a139a2d9c56b241516c60f98dc88ab3476c2c8442b8ad63d7a206c49709de15ac64281e9060645c20bfc17f13690d7e0af84c2842b06044ee91f682ff1894841842b129e05fc56980db0c9105fe1af8a850276253c2dd8263042a2b4428c817f159e2b4c248840d14aa46dc8e98a0b157a10bc565909f014a370a206c1f7081a347c816442ba106189410a8ad10a320d7c542817f159e10ac786859920da147c52a8daf18d609cc505442b86be2a1484185bb02fe2b3c3128999159610ac566440d832a2b5c801436b8aa63d3a1afc21515a214641b5885914160d7c52a81fd15a60854568849115be1b1437a85b10a461b0436186b50d4a) (ReplayFast.packedGroup 6 0xe40d280db16f20a5a0eac6eb1699063601c816b034a03840c680db040a3e74416418d81c200e40d280db03aa08340c6803902d648d48a481a0831b00e40b58203145209a42198b510ad647dc321896b0d4e189c2e682cf05ae129c0c685230a4e2b64244817d0a260e84279828b068109a6101803902d603840758b1d23ee22ec321896b0d4e189c2e684a70322149c24783a905b5083601c816b0466342c360820d0c861a9c81884ab04d22c9c58e8dbb22762b22134c43305ae2d446dd8ad88407038401c81a501b6080a106c0e10072069406d8ffd2232080e535843314f5075601c816b205506864f6843313e1059e0b38579007206940708163040607540d042038072069410180e104c602e406d8a39168201b2101c5790072058c0708263034a118c0d080b901b62d045fb8bbd03c61b320ead01101b6137a0b3caed00720384285846923da24ac26f80cf82ca452201cc203019e068401c80e103aa1f1c0b3820c819f0384067803903aa1f1c032850f02ce098c13485390a6207bc8318f110d0207848888d8884d3038401c87c703aa143c03280cf0b2e098c87182a504d20a2414842a585460a9437b42918a1e0a440f782a88523165c148829f13ca2e7c86d42898a1e098c871859700ca107c8a7811905220a947f7899084d31f1c0ea803901c209a429f854d078e0a241fbc1ef1e210a260ea87c701c2392c2cb80391fbe05340f7906284d3114c21040cf819e00e407081d50f8e059c10181a1041b45e449540cf840609a48bc8a3f0ac620b4144820504e608340678ff50ca60b4637c87108513038406f820d840628fc07081d50f8e019401c8263023202940f790631e22064c0ce815f040a272c1068d7c84d300e407081d50f8e059c1018263208243142ab886d0aea1b6c36c900f1e2a09a414b80df229e075407087c71c32037c01c82631f2a0a242208f6304ce067412a4297949a29a2144c03901c2165c0ea87c70a1e080c21185371e46101c14f8291054a37340f0906284d3165c287826304e617442208d7d1fea064c0679063229e108c29b829e840709a40ea80390b7615440708263212e165c5c3897d1cd6080c2b8891303ee30648fa426981c2075401c8d1902ce20a449541d58072235413485ff15da165c070826303aa16ec8228af7052e267a134caed0b2e038413181d50b76411457b899f236e18b47f289bc83ab2bf41f286db1ed20754144862c83ab2bb4070918722f217fc57b818502be40e44de403981c200e40ea8afd15da09a41f286d91e2a0b448128267133e155c38842d183aa18b401c81d507ca0b4436d43e595fa15dc2bd855b10820fdc21a8b06879704640c9919285a33da457e8289937a3ff40af8185079509a60ea80390b6a2bf20eac03903aa038413282d1086610dc0d08a9d051228ac4e5826914da037c2328e18851300e421b82d10866075454e83e513960a2410281f707ca05a48fa8b28886f0b4401c81d507ca10cc21b913d13490b4601c81d507ca116c8bc80e1153a28fc1688a3f153a0684070826501be38644e58465a29e0294098864088b700e40ea83e508b62a742328a7d0512272a232ca9d01c2099412289ca88b700e40ea846508b6480c557446581c216fc793922708c7480c8f6445b807207541f2845b227a1ff222dd2330d2d0f960708153153241041f2845b08ca29e423189e088cb03840a9892b04ca037c812914f04ce04c431f446381c2054c436857b174e24b4372445b81c2054c2da904087cb10cc1f24437886e119c231862e886f3fec232867887cb03840a984a920810a2657e81a101c2099406f8e19204a453c052826702620a2432d8f6902d2083a168c205139609a6134891a840b29b42198a7c83ab00e40ea80e101b6080c4a2826b1e2e145c2b841d592ce10cc4c141518de204c457840398072251448980e111aa036c101815102be30644be850b210e3e5c21b415b8b163a320a8c0e101b62b14101403983aa0384102815304ca47bc52c911102a200740a0803882a30384102815323de29640af815b0b2e15440a681510296053c83181dd0ab2339452482d10ada128411842d1a18a25cc514415b81c208148f780e104220f94168815f08b62804287815309362a64557856302b5126e2db87e515ea278222dc7fd238a291a1f2c15304ca037c8f786cf14b22f5490a42d982d24712168c56308660b64108895b0a1e0b440ad8a9a85a3084416842d981c2054c1328a9914d209144e242d18866256c143865f0b9a149c22d90a4852f48d44de420581c2081457b850d05a217fc16c90e515c606044378267052e0f944cf834323a90b6616885ff040a2bdc24d80e10976418416c801508a6259225dc0e10d5e11042fe42d989b60bba168c20515ee03842a8856d05a218b416c854b0402136c25d84e3137912ee2cb80e12476143487284bb21ba147c27a85870b0a13a41d88ecb1d6e0c6c76844e3893600742cb80e12476259483082bd088213a41d8859f02be12dc7fe863d1e2a429c2718ae28b3f143425e85870b0a42c226dc26500be05bc76342d98aa215b424d826509b603742cf82d91f99126e24d8b3d09ea402a2cfc16d02de3f3226dc56d04ca154426d816d17aa40fc48444db8aa215b4286859709b63e4c62384f5167a241482d44db84ca0b6602f8ec685a3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f8472c808119fa394c1918f291caa102c18c8e8a8487102c794420d9c92077c0ee8e610b5e39420b3c3e102cd026604c82bd04d20c0a04cc0991ca6115c72c8cb5021a395c088c297171904368b688ab0c39040620e8454813300846c780991b7e02247298e591cb60c6c1e98457196a45b41f985d50bb2176c1a08f8f0d2a195c05783ff0c3a395c83c84f1227a214204cce531cb2115c6068c0f196a45b41f985db0682195c30e8e5720f2136426889c0805b009c926402b86a242341ad8d4900fe0eb2010c0b30072115c07580211a9204340838e071bc204740158e53005a396404281350067184c2eb916d196900b60158e53004235240868e07020e378408e8111007203ac22b8c0d181e32d40138081026a184c2eb804b061a0c7c72d83b506fe43da015c0211a92043470381071bc20474088803301d600e40158323196a395422b8c0d181e020409a86130bae00b470891170632392472d81d121ed00b690e8e48805700846a4810d1c0e041c6f0811d01d600e422b8e59010a04d430986170bae195c0158cb520ce445c0168e1113723922015ccb5004235240868e07020e378408e803908ae03ac72c8085026a185c32b86130bae0444607802b222e38443749189005a26e473e8327187100b61ad837704aa0eb2015c2bd004235240868e07020e378408e803908ae03ac72c8085026a1854019830d041a0c8472f8e5b08de2fec5ee809900560072010c03901d6115c0168e53196a040470380211cb204240d0c30d1f52419a084c07b1dca090c2ec8e5d0c2a3c12010c0211bc204240808e07196a00b47298039181a303c0d08e5b065e43dc1bd82ed096612e455d41a180f603ac22b83231caa0c6477285d90c2a068409a40ef9ca2016e0ee8e48804304047038cb5004201ec0168e53007203ac22b80ef0c2618442eb85df1dca016c186835b18fd08362438c7d20cd04060168e5301d600e40808de1041a049417e847508f6397472d88d10bf23e8486b840b082a3ca472b42fd996a01ec01f804d1cb2397c17e8091071e0e3472a8e57064e2e3217ece59196a01ec2ee85d31fd63b9472b830d171a419a048c1250ced00b6016807b196900b601c80911cb63fbc6df802d059e03ac22b8cb51862396423d8e071a0e184c30885d70bbe3b9402d905d1cbe0d6c80640bf883a0d52048c20d005a03ac01c8457017e0f741ed8e551cba02440808e071a0e18442ef805b06b60d8c83f8e56812300b40758de1024a024417e835b00b6177430184e101a90bf66f08091024a00b4075836d00b6177430180d508163d342088e56817f00b407580bf0ce2178c17e805b1caa0d6c1b18e571e9a102c2198de1024a19f2219c0eb20fe040472e8e0718e232d205fc0eb0072115c7a18615017e341c6f081011c0d0bf615b831105fa0e7420fce6103be39221fdcee500f6309a121c08500423b942ea85d90bbe185402d8feb01de0d6c12143f5810a1a142eb8ee5222e35247088bdf1c9102f60fa86472079026604c8097057a30346078f408057178c040803f009e0d6c7088d01005602f46a48e6106fa3f146e8807887e745b42ed86570c3a2e3472b43e5a2da0d7415c90ab0ba90f1e227885b1cb90d3e18c82d085b70c641ee82d181ae3b92154c3231ca90a9619a8e5e852f0cb472f42918666397a144c3691fba290a04ec121023e394404e8dbe84d30c9c72f4255871a395a121cde1216a395a106cfef1b7d08162eb8ee4840700fc65a41fb834240020fcc4b717e9068608e811f032b37840b3cbe31b7d038624680651fa60e8431840cf8b3a148a01cc0e102ce00e40d280db019e0d6c0ca8a470406145c291859d0ff906560ca81f904d206820cac039032a09ac50287e4832b00e40ca851704d6090c29591f283f3033c58f41a1819e15f20c6c1630db607e437241678072059c0b189bc82cf26f401c80cf12ae2bb407081670bfe0634562862c831b097c0fe80df204a095c133819323f5059e01c80cf12ae2bb407091f70b6e2fc4321862d04ce18e412f80df15420952067c1670072033c2b981a501c2036c1f2862d0db63da44eb89bc82cf059c06780e10072069406d86970db63da4102889282cf033c34b86e10b9a07ec0b3818d034245d410684970ade2e343ac83f2841b00e40d280e11ee6125c8ba850b0aa6165c1a78171134e052c4f48f1907720e0a0fdc0e102ce165c0c6849722ea142c2a981a10ade00e40d280db09820bac4d981d59212056409641a1819e45e40ea81a1041a43120d0c0cf031a03840b38039034a036c2b99175051207ec0d0899507ea141a0fdc039019e490c0fd428983aa033c1019033145107560679179031a00e40ea91750a2e1f9451483fb2091075628b81d483f7038401c81a501b61ff413981fb0fca0654121420d81c200e40d280db052e09cc067923f0de20754807861a840b00e489e89d7052d06365249201019f06344e5818d137a038413181670b2e02e42858205031a00e43f2820d0866033c4f0420d819e2712102c18d01c200e40d280db0ff906360b3859701c2098c01c81a5031a154c10682050b762e1c06d862c840b00e40d280e101b60812106c18d041a20b4134cb790071083607081670b2e154c13180390b762e1c5bc899e831b063410642438a2e090c49e86530a520b42106c0e103aa) (ReplayFast.packedGroup 6 0x397406180d51a9200dc04c817f006639540058e57072a0aec0108d8f196a008c040804b0ba619ac17f8565008a0f9c0298c0d181e035c08e809d02423784728809b1e3607ac1128e610586131c00e81450b82023404786cb0785035e0058e57072a0114029867681ab00846c780f9000503160408cb48187031404c80c3077103160058e57006639541ca82bb0132394c06180c5008a014c72c808503f5031681a800b1cae01cc72c83b306b631841a34073a06a01ca04cc29101320a44061ce530016395c22b846d1cb2043465a4099854a394c0058e571cb232d48b685d30cc601ce6308be8806700cc04c8452806711b480a400b8042363c03980c31c0e00cc6a480f90006060c0198d490186381c0108d8f01f2000c0058e53006201cc1a0835b196a41741fd40338186381c06b8e5d024603141b98e5901ae00cc07580c506e639640618e0701ae39742308391010a0d6c06a83ad07ea32d206bc0d71caa030c70380211b1e2e34914830d1bc232d4745840b1e9500ce0618e07010a397401984610269035e0618e07018a0dcc72c80211b1e035c6f0804f023a03b41c78045010a119c30740d7820203141b98e590016394c187838f0186381c042835b0042363c72e80330246118409a83ad01da1a146f08fc102ce3bea062c0d7018a39640618e070042363c06a80f31caa3d3483f840b1bc204467458cb481e732d40628e590186381c23380c51cb20e3c02280d70186381c0108d8f01e604046f040f3809e0474076875a81af030c70380c51cb202140108d8f1cba048c23091010067002c0198e5281ab002c729830d061e2e3472a40c58186381c1a08072818701cc0618d49018a0dcc1c640c580e6396406281111ca903160058e53196a45b42eb8083007e01cc0628dbf17c6378402780d502520ac472e40d5871e3f0a062c38f00e606540058e53196a45b42e98fab0bae020c01f90f11cba11c42288de1009e04947e140c38016030c1868b8d20b9030e010800b1b1e035c6f080f3196a394c01883fb06b60fca057d0f107c218043058c20801701cc0108d8f015e35241928e5501863964001807f01f203cc7038de1196a419c67585d317c636fc005819b1cb9030e039832f06dd02be03982911f8901ce039820d1cb901ce0108d8f00e6378404580c31a92396c6068c0f018a0dcc1bb83791cb2394c0578065196a020c14c80ed16c2381a057c0210186352406283771ca6363c0398de101160d6c1b98e59015e019c075812f1c0e0de46068c0f021e11dc01c40af8042363c72d83d300620c6c01a8cb51c2245b42ea86651f1e0b7c0b480ae818b44c48298e53059600846c780731bc2022c0618d491cb63034607806901d62f4c2f8860306aa27dc81f840b01aa04940938dbf1ca23044062412f8042363c72d80731bc2022c5e985f505f903be23a83b680e7083472e807301d643f400c8ce080e701cc72c8e5b018635241068e5d083a423472980211b1e03bc6df808917a617c43358fb724523952077c20d1cba107404d8f85019a0a049164073818635241b9807301d60db2039c0c31a920dcc1b680c31a9203bc72e83731cb6040c703835308be00846c782b5057e0b147298e5507a60c441ec807281df107431040c39cb600846c780550052030c703807d01f208340018e5d01de378420e8f291ca60f4c0978dbf1bae115c228412f883a0d442f940ef8186381c0108d8f01f2000c72d808b023a0bf42fa8bd304aa394c3088f291f423e1a061ce5b0042363c65a807b0186395418c8ee501ae37840798cfd01de000c1218e5281af083472e841d1e56035a061c20d1cba32d406192291bc1030e16280211b1e03cc061843282133cd472e40d78042363c07f8002810f0cac72f402b81ae012a001ce49086a068465a8435021200f40108d8f0056022c6f08003010e396403f802907f63b941ad83610bae395c15f8a210c92053472e8e4707220774728812f247904262088cb5086a068402c402b886a39640108d8f005200ac72d8109057e0ffc65a83fb00b20d6c0d28437082200f40bc82ef096e0cfa21bc0211b1e00a472c802b1cb604241ff8cb507f60d6c7b7441180aa262c0ec8e6887ff0c540618e54821300ac72d8e590042363c0148e5706c232d419083fa805710d472c80211b1e00a465a802b1cae0d840d083fa805732d421a8e5900fe00846c7802900aa0c9472a9067195e0fec2e985d506b63eac3018f8f015a042470383a7005639748788dbf018e2f8c04f8423211500ae010807f00aa0c9472a8caf0bb6195c1c782bf08e200ac2288410821339640108d8f086a0ffc0848e5d08ae11442168ee31bc110d672c80211b1e00a47298a430bc217d40ca83d5015906560108d8f0112022c0ca44338042363c0148ee507f60d6c7a686490823102c0778de0864b0c945c6436f86de0d046258e0687ff00846c780f908c20422077c0211b1e03cc04585d30c0603bc06a43f38042363c6f080f3196a01ec7298c3119fa396472d838d88f60eda077c12701dd0d4690f8f84868332d40108d8f01020d042ec861506a203ac07c8d4906db44c40344351876e115c2368135024639721a0c0810042363c011804b061a0ed212ac0211b1e03b472d825519690c9e5f28d4885fb00846c7860716fe39240ec81dd1a1d09560108d8f023a)) (q (ReplayFast.packedGroup 6 0x1941e58eec8057143487290871c7e00f4809402184d6145c2b091f28017002c5eb80208053059448a402182e607c411e8e15001f1f240b187e0801705cc0f8823d1c29002672781e91d35001e2d585a3055a2ac2001c007000600241348e528013002472d8007061a00846c78cb50046000c0058e5707a60f940438e588013001c14b8002800f001c703800f1cb2002401481088013003c72c80091ca632d40038e07063e40a472d4029801e39640018303002a32d40038e07181a303c0148ee51a92392403c8c41045e019a014c17f0016395c1cb80290012394c15c85d30cc611241a34029801e181472c400f8016395c0048e53196a45b408685d30baa115c331807317d2111472e40099f52000e01580071c0e395465a80090042363c011802b005203ac001800b1cae395415d8045000e381c0298c0d181e0b4467f8d491f1e040c6f0808b001e02ac72481611882384401a81d08057419c72c80330016395c0018e551f5a182c2ed802c8053000c72a800b1cae00846c780291cb232d48338023010600aa014c0290196001c703803108f600a46068c0f00b500c6003813f1c0d000e01880030052303460780cb00b715240108e5b000e381c0058d8f027a032c5f191a51ece37842138fed2142116406888088063000c0038e070052002c72b80211b1e031c5f1809f0cfe378472e8429082a1eaa001c0071c0e00a40058e570042363c0758cb50046000c063819517c6027c6f0803108e211ec72e8e5920ce04a420a808316e9000e01480030022031a001ce5b0052000c02d80cb1fae0f3a02dc3ef1cb5000e72a8e5b07b239740148c0d181e000c0658be30a9200c686d83c6800703ac0038e0700523034607847508ee031c00183390032352482f810f07020bca014cdbf1caa002c72b80211b1e32d40118029006201c47d64031996a39540038e0720ce002618c8e5b0012397a014c031196a00a46df8e55000e381c1f083dd1cba396c02d830d1e6a419a02dc0071c0e11c40108d8f0046002c72b8e5500b63964041804b0ba6198c6308f3e80b739540038e070016395c795805b08160df479f8d49040a19ea018c0211b1e32d46df80890016395c72a8395000e381c729905d015e00c472e83dd0562396a02dc0071c0e11c41db40298042363c6df80890016395c72a8395000e381c1ad80291cb2016c729905d015e03bc72e403180623084038c6710c163d0c2ed8071141d016e6df80291cb20d6c72a805b1a9232d40058e5700fa0b6c72d407d800e01f4703405b9b7e00a472c80071c0e3034607805b1c9101f61978c4a80b731ec01b81d1188100a61ad800b1cae001c703836106ba35247298037220a37840148033810632d2014c3a10042363c0058e571caa0e540228053196a419c011804b0122174a003c2030052001c72c8461010a002c72b83970246014c0108d8f01f6183a016c0211b1e278c65a40078052048c0058e570042363c0198e53006200b4003830d065232d472a80810096175c4d640078066394c014800b1cae00846c7805b1a9201f41b18be50bba080c003405b8066016c72a905d0131016e02d808d005902660108d8f0066394c01880290246002c72b80c5135a175c0258cb4811b30346078303002a006403c90f90b4a042c0718f4f00cd01e61bf86ef00d5016e02d800b1cae00cc72982b9005200846c78de1082a3b8c306867519de0b4c088405b8042363c0198e53006200a40058e5700f2378404580ed082a016c0564079818a0ee403c8dbf08ae00846c780331ca600c40058e5700520e5c091844100a632d401f875b1f8603ac2eb91730096108482e83c5060501e601683b908f2115c0108d8f0066394c018800b1cae00a41cb812300a630340448dd7013231cc0758d4907c239541818019002a038c034868f00cd00b672d800b1cae014c0198e5300520e5c091802c80b743ac7714033805200cc6df805b0042363c044800b1cae0e5c0918053018a31ca02dc3e1055100ce02d830d0066002c72b8029072e048c0298c0d196a00fc04080791bc2397c04d8e5b0646023472a840b057645cc7c2875b135a115c2218fc10602131427d85851cd60ec204dc03f0016395c01483970246014c22f875a811b0c8c72a800b1cae016c65a8081007e0c340198029072e048c029875b2002115c81a8f3f06b60ec203cccb5010200846c7803f0016395c01483970246014c20a8ee30c1201e202dccb50016395c01480211b1e00fc01180810096001c2e9404180463bfa019c0211b1e03ac07c8c7b1a9100a60058e5700520e6420f402980b63944090800b1cae014c0108d8f011a3524014807d006632d401f80c28067026c72980331cb60c3465a83190081023604d8e53006639746068c0f01aa0c340468e59136e31ec1be809c81ab016c72881210016395c02980211b1e32d401f80230102030e7c1924c813b099437784730765026e02d8e51024200cc72d800b1cae014c016c02d196902661b18c0a805b00fc18f80811f0600b2047c14713dd023672d830d06360c5472980419f523952019ce5d006602348338e5d01320102046ce5d013200846c780c3196a008c040804b0baa177c046846d07660d6c1be8326811b00846c78e5d196a008c040804b0ba6002c72b80331caa0e540228053011a36fc08f8676811b) (ReplayFast.packedGroup 6 0x6561178225006216ec2c8853d1dc23cdc7b38251094613d40918281032a0bec11685ab04c6130435e8f73060e3682140c5bb1e6e094427a82250a3208bc01885911ece287c25181230502285c1d282d3076a3aba140c53d0a1613040af826884a3089428c803104a209a6689820e84a33d9c1178251121909565178169205509462dd85910a763d9c77c803903462282116c5bb0b2214ec7b3803903463a5c45041959ece16ec2c8822f044a065411682510a76411a128ca3b034635c2116c30d045908be11280310b763cdc117824389ea07d40c082150006090c1308dc321662612127ccbb19720c7c18c8e62845f16ec2c8853d1e6e3d9c7708225030213e400181e7221a076c43884c0844b00e40d18225006216ec79b8ee11ece08bc27a824f144e40f44ae8642849f093c21d88f0849f10ec467851f120e0fac894422f834608942dd85910aaa3b847b3824f045e236c21d8b6d115223c4483888d161d093e7708b21044a3b847b38a2703ea068c2dd859111b62db4593920712c508be770843b120108961128ee1138d0896770820d113500c60188ee1041a1a4a038c44107423ed2018c22f0b7616442a0822501d600c40f481e103ce076c4638071134209cc739422f845e083412781e903b601c4475424f80620892121c1e703b60aaa117c0ab0072068c11280a90302000c0f481db00e21eca116cee10b76113479b42259ece083411291b31ece1fc2112cf67131e10ec7b38891041b068c01c420586961b32101c16312d907fe47788e0837f15ac59a419b807200760fd801d167e203c0cd90370fd206040ff84f5101a06fc39941ff83f600740cd90370fd22cfc40784010b7215442c6853b015607d410a90b30f7234fc406419b83f6007459f880f033620340d0c48b01561464885911e833707ec20085b909ea16347228f36803b07ec2dc8551015606841ad88110336080c285801d03fe200410289990f71081628b80ce840702ac0d08811101a112c06b81fb9026073690188108343201421c88068337202c216880681af02842a885b90d1e00240cd8f2501ae00748548c91063a17920cdc00d01ad051e119819681432f5c00480a109560b5c3e040a197ae002435486a30c8a1b047fe87b90142145c3e640a18b72154482887bf21921e6421d87c081331a8434384ce803b201c21d879e801320dc00e87ed0a2e00243de85230d823da48fb80aa803b145c00487bd0342148c36086a30c6a3da435a91431066007441a8d1d102a02ac0b191c10b3a06c42968364803b00243de85230d92198436086b50c6a06845e592251006064c8db81fd102a0a1c13382510156097c54b87a28013068400485bb04c2007428b80990466347428f8c5f2089026628b80990fda002400e81a10de61a942b3802b106902663f68009003a14340d0819b1a2a200a015c02b028d007605581a1106645a40b486a90c8a3ff440191b724561fb2004c009039a20ca004c009102a068427788350a2a148c36086c91ed21984055828d003a09741328803238e1e8a00ec009034213bc41a88150a2a148c36086b520ca0d0c516826702f614340944009902a007441a84910a2a148c3608f690d6a14140c980ab145a099c004815f1ffa08242d888028013093c0ed8008803b205400e851303f620540508235015606840a3815f0a1a125c04c8b3d158a200c8e88905105610b441740a1834215ac2c785930b72101200ec1a10ad6154428b820309ca459c17b8c77039a20cc2868b3d028e439404c815f01560af400e8859158a02843f6880303ce42520e6c5170399080e28b849703f720cc0e6c973037f05a405541a1a40620e20cdc2731c1d060e27a8182832b0ea42b08c8883072cfc3144179808636da0b3d10d0399058629e822c828f125c668413f858a309436b41358aa634f2097c03d1e3104962778f50805713bc206841900563dca091c1231066227c0a9892102c6142c09289f9158a27ac2cc825f0b6a284c094d189007104960a9892102c6142c2a981251426404401c869113d504962dd8124824f02cc6d3412582a6474c49089eb16f22842091ca070872282208ec1e7000504461719054821b04340b581b1022203fc10741119ed2196c07e828c821b05ac085c6370c723d6432f8f7f041d04266d8831d1b5904060ec8f4481f319647fe40f382c619648e040ef82d2467425540e19982162c66440d782d20644584862281ab2e2463a831318d901fe03f828881a3040c09e40c586b62192057cf551e5e0e8468640ab8fb21f5c05588930fcd02ae01c87d90aa216e406287d5015e1f8416b842d0f361f7486485970fa63c9405587b6815f1f6401c80c50faa27243ed80af0fc6146417d80d1061203542c5851f1e0103563ea87db06121f8c17d85190a3e3b0a068c7db018a1f5405787e305f614642858bc50a3e3c0a062cb3f1aba1f8c061c4411b0102be3ec87df0fb21f5c2778b3f08321032056c4ef06b102ae3f285171e79027e2008038813b2cfc01c409b868a1a4c17d916a8133294425e409183fa34c2046d0091a0d022e1e0826b07d9021e0df8370810b124435684ca80fb157c8f9407389321302038c51d1cfd015e42480570f69003e5eb800e80b7145c28780e0808b06743c140338a16165c2a9815301b63c8456385b480630604001402d84ca))) (q (q (ReplayFast.packedGroup 6 0x55609c87470072351c02680510e5a058c0d481f303b2231a09cd12b0ca21acc08bc05100a63e943cb40f9a2561cda071c42d0eed032638b843b0eed02c60559003033502be32a81d6813307bc558406997860aca02ecbb5176e16b201bc66700b900c60a588de802f00e401880371eaa005c1da4037802e1e92018cb3f002e02bc2dd8f670aa201a424384831f7a0e8422080e302aa00c40af8173222209848cb835303860abc133827d08aa1b148e18af9077602ac0cd81f701f21b9a018c15501c602642dd8069090602bc7b380cb167e0c3422b80370a42060c058868b019207bc01840f98a5e47d443c403180620a6c00b828508aa02cc075811701be1894324801f02fe003c055819b027203e20bfc00f01d634e40bf8dff194a30a470040b18b763d9c05880c8830716ec0348b3f002e3d9c0c18225233606220c1c03102aa02642dd8069090602bc7de8f670196005c2a8868b0546071c288403782aa038c04c8069167e00dc83a40b1844a2e840c440378b76120c220848707423d9c065801705e641f401b80b082ab16ec03484831f7a476427a80e31ece00c459f80170aa241d4813815514663e7c25c8abf1a2a0a3c151819b1d02382c1014155802e16ec03484831f7a476427a80e3167e41d4813858d0a7a05540ca80b282ab005c55f87a482472e3c0ed8e9a81c7026407184f505c60cf2071c0150b7601a42438031015e3d9c0658099167e006c0c48a590d1615442418fbd054607448c880c98b76120c220848707423d9c06580b1957e02bc7b380b1052e35b2058c0ab02d21b9a04cc5bb00d2121c2418fbd00622cfc00b85510246087c8068019002a02d404c8a591c9e0a8c0ef81d1171e2afc7e881b2813316ec03484870646048c2418fbd23b23dcc25f4069967e00c42dd855105420a7403484f50b1a14ec82280990246087c7b98e4e813300c403484f505420a547b380af01962cfc19f8475092a353428f84f50b5e3a6a034c13b00620a747b380af01962cfc00b809901c602c48c48189002601a40b3851081633d9c01880af01960a8404c868b016205ca04cc031019202ac09d82a1052a2cfc0578f670aa20bdc83c817b043e048c52c8c350fa21a4c6c38569030205a404c874282472cfc18540c9827600c41508f670b7602bc0658b3f0dbe2e84368818904b21a2a058cf6700620a5415080af01962cfc07191970376147c0f64017802e02aa050d21902ca361a00bc0af1ece00e406580171a323be405083af01c60d2c18140a188aa3ed200bcf67015e00e406580b1002e03240508b3f075e055409190790616005417090d2824702cc1488d6c814300e409180c9002e02c47b380af019602cc0aa8d6d0fa2361c0fa80a082af25ac0cd415582d221f421d89608247032400b80391ece154418483030ad60d2c62781f3001e2bbc050c2090c861a9c00480a123ea276c42a40c980723d9c2a881231eaa0324181834b23223c841bf8abe819316ec7b380af0072032c058801702463cbc7aa8551074211040718f21001e00243738281219202843ca80679ab6066a00bcf670b7602bc01c80cb0aa202b40c1850b0612038c7908031007202c4059850b0b761df42c08183015e02b41848f670aa2038c74b90df05460a7434581e9031205543718013002e055c09a841b00ce03241528e1e819300243ca91e50a2e06fc6bb40b1815e16ec7b3855102e628cc05681830a16032418480e31e4202c2071cb8516ba0f745be40b1806202c47b38299096e142c68a81830b7602b4184910d1d2e0a740718243001208bc12742998062060c28585bb015a0c242a8858d0a76095479082a305310a960b1868285333a4404d8d9a852f35d434942919b0e1f44144d2351f310a066588cad1c760dec1898e3484b30c2c27986d284ab02cc7cf8a33222201bc792417f9c6a00c47b38f951b7203ac1428cb1004e42b485b8e02815f02bc2dd856b0b1a13cc7b3817f015609540b487f303ea082432186a709560b5c4254255815e16ec2b5858d09de2172128c0ab02d2210a121c035232e019a117c0091e12279c6468d34840709cc3ce40af81563d9c3f980af207a190c358885f0ace2182057c0af22d506fe05289971915048e09d8b30815f048c2dd8203015e06fc4e940af8406048c117824309ea13cc59b8169015e2bac02d8b3a815f3d9c5188563015d090e11781230b7615442c6853b0aaa15ac7928aeb04862cdc0b480af9676145c81780af074e2cca121cf0d007108be09185bb1ece08bc2c6856b146225bc8fb86430b9a149c1d08f55007108be10181231ece13d42798b37146225bc0fa92071675080e11780388053080c01489d0840705a4101422f8062098c7b3822f23120d2c2f482930d9908be1178f670a1e142c05587f30f8621749088860845f00e41da8f54845b1ae47968cf8844b079c12c41a3827600e20cad19120ea41f44b891cd0979048e28c855f015e00e2018c031015501c68888f9e806301c411280310b763cdc1218ee1032a3cb40388225006240f432185cd231e0e84858800880e3089428c81950b763cdc7b3807109ea09541168d7f0882111c1748a3a80e3065416782250072048c5c180710949048e7b385bb0b2200c411281951dc23cb401c81230346146405987ef16da42ec493816304d108b611280311ab1) (ReplayFast.packedGroup 6 0x10e43ba400180660004020805f190101060008041009e014434b86db201e091c3a2804d0c6a06b4395864b00a6021438980f900d900ce000911b0f1e1a5c36d8033014e0bd48738000814f000488d878f030a1da402082850b6a013c02886970db6403c123874503fa18d42a9856f092e3ee4395816f02da2424217878680bf44fc35b40458432388a020c001008215dc2ab80008083010402286db00be00048bc878f017e029c8ec803880bf1ad488a40338eea10b43c3900f0002017c21d80330e2502fe00091790db6403c07187270e3602fc0c287190e4644ac21d842d0e3e1c2c0198724817f1b6c7b4815f22661c62022c0450081017e02f87e4814f02fc0d94045a2361cd436d80a701c6011439540e38db618d47dc40a7a01e017e89587448083014c02880410db61ad47d28750808300042bb855b0e99000602f80a70002010421d8722814f000406480a7015503260b180aa814f0134028810b0359000600086fa80db1e1c20b877e80bf0004036870d08761d2a020c05f014e014c0288fa50d76194c064806d0081032602980511f4a1aec329804f048e066a053c0010e26021621d877480bf000402f911b0e2610f43b4405f80be00040d9825d0a1e04a202fc0c90003017c31986ab0002045a02fc00100be3ee4396405f8002013c026805101c6021406f879700be34ac0f285171a6d017e00080e300da02143cb91150d661bd407580a70ea6017c7c0844117b61ce40ce8f44810b0004042878881f3019406f819d0cd1038e000874701f2194435980e30ed6054c3c88c810f2d038e00084390eed02160718001800200e203ac5990a9e094c84080a30791010639d912b0e6100062a880eb00da01d4027805300a2115c2dc800104ca02fc7929189027206f40ba8de7020e040c6c98e0902aa02141868041197d05d605f85510b723c941aa85510b7202fc7928f6f04ca46240de804f00a227dc0ba841d20a6031c6da8de500a2013c6f1817f167e100428f8deb1bda0f744fe84390ec105fe027805122f637a4187870082eb16e405f85511e4a05fc081817482ff16e42418485080245ea09cc5510b7202fc7928f0d009a014409c86691a9e3dbc346817f01be10746a88be31a460f843a6877b0e821dfc13585170b3505fe1aa8d4e82730134029813904ca02fc8c481b71aa504e613280bf231206dc027804d027234b20bac35506a60f1421141558b7202fc0aa4139817e15442dc8f250272037c1aa4139881e10740f18be30aa216e405f8f2503ca078409c4155880206fa09ccf6f009a0d4c166919905ea04e40aa81751a42349a0bac04d07c235942d78d5e82ab1d8421c876c8273352c6b584c91ac502fe029804d0b2e2f6405f81c3173902fe2cb8065017e078c1aa817a817f2f640298051017d0006029805100022f647fc80bf8926308a000c06d0001021608183b5212100060428401027205d40009091017e34944bb822123220d4a05fc401212216e424085ab167e02fc0aa90fb002a23b20aac04d01a200140aa907f06710556029804d1ad2359c6b083d106ce1d7a05fc5ab0802014c02689b1204e42d40028d6907a21c12000c175010a04e400087350262065421c84750b56013c0aa874b23721cfa000c4010b72115c075848320d205fc083830d017e000403a8053009a350477f8c8e82ff10042d5811b136e24ec25f851082eb462412f81af015504e639a835b0b7204e42d581a8827316e40428401209e2cfc17a8551009e01340289189021e041469581e50a3234da042c735027207b42dc855100a601340288183010a05d410f90c90f1e1c9c0d6817f0c65087e02680510eca1d7c390875505ae42fa0bac04f009a0d6c21c842f05da1c8c3b887570ede05ac16a80df1bbe05d469740858b72013c7bd80ad05ea087c21c80850eda1d5c3ba80df06120bec28a851f1bf1087e02680510e421da40d68faf24490216028842f0eba1de43c382fb0aca1454042418383da16e40c14139827207b612f81af0e621c64397804f009a01440d686331fb6091a0d7c04d00a21bf437f912b0ca218e40d641398b721cd409c8183830610e40d4c1a90df9060e02780510e461cfc0b19152827316e42a8804d00a204e4098847102aa10e40ca8f7b21921d3c0c18726832b013402887490e42060e0d68aa3051905568c487350b721c8c0aa875f085e1dbc06f912f225a14447b781e5226a34a209cc73502721c8c0aa875f085e0dd43b74139847e10e421681831ef643240ca406d807216f409c8017080201b40d786fd00a606fc2cb8bd90bd6070e1a68f70837f15447868f25037e1d5c3ba87710ebe320416a9194837f014c02884390eaa1d946438768835f00e409c8705036601b40df8ef9087206ba0dfc43b0e1506ce7cd8bd8835f10ec387406d80da1c120aacf7b0eea05543b8406d8e6a10ec0d285bd0df6098c036843903531c0c7bd870902aa1c1a0cacb110f0101b60288bd91ff201b20c1c73d16221d8a09cc777027210ec38b41398f2e1cdc09c826700a601440c1879119021aec329912b0e8e09ec39c8563228d060e0c180390b7a26640a98789085e1daa0c1c72d0f2e1cdc026805102c6060c31981ae8307014c028817f8d563e920aac04d00a232047d7912482731cdc01c805102721d1c2cc815523b21e440b4895f0f2d)) (q (ReplayFast.packedGroup 6 0x10243fb40bf817e3b72094c1c1098504661318919219d044600684fa821706646ed41078072462438a40919e3a123432e408b8a323ddc810407589de15ac4a5400d8ade003403a8573047a061c0834075832a46b2027c56f092e056c006855303fa022c484825d0a1a1a242cc86970dca1984027815300723a5c088810b04ba16640fe854f00ea424c6e48091014606e407b83888223054c0fe85990aa6153c34b86e50cc204d405190950217099c0ff85d11e2e1124079843b050e2302079c5171629022e0b68ed8809f15bc24b800d03fa056c2a9804f112606140af816d121203cc0c9808b0d2e1b6c35a8f69041214b491b86ec811715bc24b815b001a154c0fe8599009e311c28685730116340c3488110811715bc24b815b001a154c0fe8599009e311c286854f058209742b9810b09ba044411e808a8223100c83d410b830a06e42b7849702b600342a981fd02da242412e88fb125e15bc0fe89090b32153c126811923223cea079c00d04ba3d12045ccd321ee2c62006c68911261a5c36d8f6901e63ff40b186970db6224c006808b01e6142c24b8f691ffa057c26080390252054c3728661021610b436e894082171a5c36d8893001a022c079850b092e3da47fe815f098200e409481530222042c2cb896882533da480180a5201e098c74b8abf02760ddc7678a5682230034045815301e6042c2cb8943004225e2085c08b0a16125c44986970db63da40798ffd02be13044d9800d009e054c17585530ade1b9433086dd03aa250a079c08b0a16013c006815301d6154c34b86e50cc200e422b80f3126e24cc38e85971e4224c47fd8287051a0eac1d1826f025103ce0798163112503ce44986970db63da4029408b91261a5c36d8f6902fe0612006c8930d2e1b6c7b4800d030a057c7fe88ad087222ba006c04f11261a5c37286610ae6042c006869d02c60f3403783c101160a1a006c89302160034079406f80de4762079c50b092e057c26089b305d6154c34b86e50cc200e408880f302c622140378f470dba22fa088d20314d503ce218856f0d2e1b6c8078f69200603d47988193025a2424426400d8216057c21d8697085a0444372866102ea142c24b810b02be1304175804f0aa6224c0fb800d136600e40d391d9030607fa006c597001a01bc0798886834f142c24b810b02be13044d98039112607dc175804f0aa647640c188871ed623320c1c56f03a905d60ba86dd0d3505d6285849709820bac2a989b311261a5c36d8f69200615bc484812d03263d748ac41118a16125c085815f09820b3c21d88b1077a173c90189a08217224c34b86db1ed23ff42b784970216056c10481f30aa604440b6890911650446085849702b6224c34b86db1ed23ff42a988b30d2e1b6c7b48ffd0ade1ad4104820f0a5a07cc484812d1342064c91b410b91261a5c36d8f691ffa08240f9810b1166142c24b84c105d6013c2a9856f0b2e0752085c8930d2e1b6c7b48ffd009e083c104852d0a4a142c37085cd0d6a12dc4d090190a2e0e847dd8502809f04440ba8497009e042c8ba88930ade060c2cc81fd1e9206547b98a330792069c36780df233d069e4498497009e042c2b7917502ea060c0ca825f233d06560fe827b04b611720c1c6970db63da40bfc15f1ffa0732088c4f10a1a17b424b8111009e056c44986970db63da40af8ffd0216154c4d38b13014615cc11e91a503f505d608582851e25056e0b78df503090556146828703620484574415182be069480881390276098c90185e7134605343c18a6a8273480c46e400180021d6a094c0010c1d030600080c0822f00047e1410b89e208a473e41078ade125c0fe85990aa638e207ccdef1cda090473940e3830e11aa070c50d00de0d5a05fc58b19a5029e0ad8e90813f14341b5406da27a2d12033c09f002d017e0708cc680af097c8c4405197f2069c60d404fa0360612020c039006700cc0288041104e21ec055804f07ee1f3c02b887701a6019a02bc041104e013c13185bd0aa6142c02f40518082209c02b806d014a01447f6808580ca2afa028c15f01560144354864500a601b47f6884900da029402088270276427c053406d82be02ac03691b500a101b6020882700ae215c036843b0f6901b6130813b12b10146028887710f6057c4248d4310ad015e0b9805182be0104413806d014a015c3218f590c7201440fd859904b602fc74b87cf0e2a232404240518aa6010441385bd01f20984028850d01c503e643d8b0b0f9d015e0af80ab00a602ac083806d0aa6057c02088270b32096c74b80f9096a44cc3ff827b0f0607646a381b900ae355207cc599008203e4413410780da154c0af8041104e02ac2868ffd03f6166407ccf211fd901b60af80ab22c20104413806d04c2143407c806f1d2d03e62a98041104e16f4071d0e315cd02fe020914d104d01b62a9815f0082209c3e7806d03f6166412d8e9710921c54790813b010a01547c880df014f10bc43540858c6e06c2036c7cf0c6e21ec0af8b0a80bf438c91840539ffa066a020c041246101460a98fec805b02940164041809e010402881fa806700cc424405190f6491443189d90ac21ffc8d391f2809f1ed421d8856809b054421f404184d602ac0fb878b0f9e00cc424891b0f6a0a1c32d8f69180a215a019c43910ad0006000911b0ed2) (ReplayFast.packedGroup 6 0x145c4d14059807201444ba8aad21b2099400085b9048a009c53840518072219c00085b921b221340b18439158a20fc8e9819a800301c402890d901d61a5c37086e50c4e1734330807b00b2054c0c2815f011e2aa43c28af3051a426414392010322048428d800080b3014402c80510aae01b434b86e10b9a1b6c35a8093015e02444dd40af80da1f92049c0510aae01b403d86970db61ad435190d90a121f92036c05100da023e901805080ff2a945548a4b0a2e07f40ad407b80f6014434b86db1ed2023c7fe920300a201c42da86970dca198436d863521b22aa44bc8a75050e06ac12f81fd0f2501ee04780512406058c4bc407180a245e4038807b00a21a5c36d8f6900fe480c4bc89d70fc901ee047807100a21a5c36d8f6900fe436401c807b2406142c4bc818523ee054451b407f80a243640a9818502be023c808807e811f224c028407f80a2143486c803900f7007c7909203141901c60288059a4062d1202ac6970db6403c7f88d1f04910146573801f21b201445a381530a1601542cc80db1e422aac5a5851712f60d6c291859d13bd01564bd8b4b14ee2de44ef405180aa436402c805114ee25ec4ef81f7240e2d2a028c6c121b2014403280d280a301c402885a31fa62d2a038c3a120322d2a02cc05b1695015601289de80a3007c86c90c923a62d1a025c3a5001100de16b8008805f13d42b68ffe804f007c347402582d22c22011c31b0011007e01b85a7004616a42a9801f004a05cc8ef81450026074c52c911100b213140178551187e2dbc60d8c091856468c62484fd061a009c6198baf169e461461d80650b8e02dc3058bb10bb6278a013c4c500461544013804b186e036433985c9047608446ed404b861a154c0b981a522221314011855109aa31341c9804b0ba618ac30c81790c9a376c1388211019a30bc11b8bc9052a047c5f74037805e008c2a9803702e605340dc81a518d200f461f8b6f172a30cc1b4831d0cdd00de00f8025804601fc5b7401f8046154c2a8801f09ee312200fc02f004616a42d38c49187e137461b801f004a07840e74025804600bc2628b6f1892137461b84d7189a30fc01b8b95003e2fe474985530aa217142618c2b06b600940288c33169e30ec2e381e10cda306c7e5808e80a300fc04180230aa203647e0823b043608746178bc90256045a012c02316de00940178c3f186e0c5c00484c500a20ccc61982b701b219b4332816505b901460178023187e2dbc61b83170012131419c8b4f1876171c15d866d206a480c1a440378046312461f801f17f20c5c2a985a90aa2169c02a81d70b8a130c1ad866f03c2014200fc0230aa6154403885f7006205cc619801f172a069401b4071807a17da017c071005e0cd403d407f97f2008c0c58c0880e3008c2a9855109fa3122017c02f00462fe40118b6f00fe008c61b8093004601c41988c4880e3016403f8093015e008c19e8c33004a0c342628023056e062c60484d7189a0e7417f860b0bb649345f780bb00e225dc5d883f1137e11d41ec8c4481770e7463340af8046310a049c07f0aa6154404984fd1905024e0118b6f0012008c18c8c3680ff01ec2a98551065613f203dc023189101c6011807b172901660118c490aa6154427b402f80b2008c624802f0046154c2d485a10aa213dc03880bb047608f403f827f055d01fe2988539052a412a038c55300e201fc0118bb080ff154c888807f066a031c2a88bd1179a0f4c344885680ff00248d780d50aa629641814059807a008c2a985a90b4e05cc52c8c6905e60df4057402f9856008e0ca91af004600bc09e82a102e900be0118195005e03ac2a8823d23fa05040ef8c5d00b22e64586917700bb062c0ed800280b3154411e830d0aa6017462c8041015601648f391bc80bb115c186832d066a0ccc238839f18aa01fc629402f8aa20a840cc4023805e0174075830d0a6214e42a880c5047a08ec142829301da2fac5b28c010242064c099817d004608c40498bac81db0654017805d01d60c342a98551008202ac00784c302d2058c5318065237a2982062c5530aa22fcc5b98081008202ac5fe911702d217648de88510c2a20c45c5405d8b522c34597402f80ba063c05985530a6214e42a8813716e6084411e8285052608c45f18b591fda1a5c37085cd16c62ddc5b38b5f0242010c076827916d6060c0628b6510fa00bc0d281b516ae480413a8526831f02cc2a8818f1fda2d620c7c17d0d2e1b84313818e826f154411d817480bb02cc18685530aa204dc0be80ab00ba361c0b4819280bb02ac2a8817d0aa616a42d085a717520174592823b043a0a140c98ba502d20094856843b10a104de0598195061a16a42d085510b4e01040d384570a4206a45d4805d17760204013804b047a176414282930c2a04dc0908bb8835314d429885a10d2e1b842e692010a4e144c7e883a10516121a0d3c5510166154c20383e90d862efa049c5a917c6024a0ccc13b1eae47fa0cacc5b0aa214c429c823d04760a4c7e785510476154c10e80c7182e44441538c02832701045d5869682eb154c2d485a10aa2169c05981748307154c6e0417f8a2e2d520bac6c300b905b60fa820b1ed209b45f340578b32015a026c5190abe09ac02687f482b71adc37991a907f9038603785bd133248ec6a389b901c104d61328244825b)))) (q (q (q (ReplayFast.packedGroup 6 0xb42da800d0d2e1b842e6852721ce480c36d863520e62c02016ce2b088243541338d4713722c6c0164051a4061f3200ec0eb0d2e1b6c7b4800b06b6054c00e800100a2480c3f291f713ae10b40c68bc114d608e440c405181d6002c0a9801d114500b67cf8abe803b002c2cb86970db63da4285801d0b6a3a5c08b825b2406223c3f289d71171007601683af00160b9c8ba8e9920f20cec005802d00a21a248ba859700fe07c40af851f0d2e1b6c2b9823d1cfe2c1402a90111fa2024400e407f8a160b9c1c591751d2e045c12d8ba300fe264c87a4051805a002c28582e7075e45d428f85970982014474b811704b616f403f910908821214087829d1cfd01fe34b86db1ed22c147e8820f1fe2058c43f40518ae607c411e898b02c207840f38be3044603e40cd402d801615cc088800b0a16165c2b98689025a3a5c08b91e1001615cc006840909f6147c7878fd11b65002e005920322f2240c8bc843b1645002e005802d00721a5c36d8f69006608e404c920322f21f944eb8984805b002c2b98051007200cc17883af047638ac85e88fe801715cc0058893014216d434b86db201e3da40168099016e01fc05040b784ca0294107815f02023c42050d179014202dc0009203085e2bfa05bc5570b6a1a5c37286610b961b741339025013102868bc9203156902668bc920314fd024606f808584be2f545e740638a1e0e1c031838280ff166434b86e50cc2143c3b98e1900020214216807e810b0674831407f826201fc146881880d3108400040338066476428680d90b7a266444180e1032e0a4c2f44033806607bc01d8d471f9209fc11d403b8802005a019c0690066024400b858b0bda01a400b813b001200ec17680d5014101a61318033012204ec2de823b013201a4750808509fa393a04cc033038e3a8408b40919f92065c0e38090806716f409d8263209a098c2de813b016e02641318033002e16f409d81370b1607bc72740338076098c09d85bd026e130c019412587d60022084d09f000103b62878090817f3acc75684151be102862dc8485061a16e405f8dd91dba160c1848b8d06060b1c8c8801b002a042405580ed0bda036c09981250fa2059466f826d22b2426c0f780a082cb092c0e540ed861a02fc6ec8edd0606005400d82c9058e2e3418482f70b0611041f39057015a066c0768cdf02f6036c10c849d0a2609ac40d83e3103103b67c680ed08a902fe2c5830d02ca02fc184830309de1b7c80e8a590156361c0b48e2719520c7471441658afe162c18680bf06122e3418184ef09ba0b1c0cb80db024a472c4698a5902b707744c541258c3e1152050c0a102e20492050c173016604240508e4319660c7471b41598f8210e43df41518fd60ce4004414d81560a348ac403d85da00f477a850f22c504260848c98828f10040048015060602fa0a2c0ab0802035c6c3402d9ffa400c0af802c82834094000401f803e095209fc01f027d04de00f86c48267007c6e2412b803e08aa094c01f1825048600f8158823f007c7124119803e0a3a08bc01f1e41043e00f8a1c81ef007c4e040f3803e4322076c01f1211036e00f8d0281b3007c34840d5803e17ba069c01f01ed033600f8f24818b007c08740bb803e3fca05cc01f139902de00f8948815f007c4a640ad803e3eca049c01f21ed024600f8f46811f007c6274085803e072203fc01f053d019e00f854e80c30864877405982d2258202ad08509d501462da8009015601648bc83f91efa1b6c7b4805104c61fe442887c921a2029401c842d0276000484f887500aa2032028cd8700a240f447b40598072016401d80ab0d2e1b6c7b4806700fe480c052917900c2290203fc01f0b3200ec09d85bd04c2046c0e484c280cf016401d813b0b7a098403380a5023604a46a3826721aa11041da848480cf016434b86db1ed200ec05591791fe227cc030c35f231500ee00f813b0b7a098428780851e4a01948ad8e2500763fdc0bb89d480b3007c055805904c201842878e2508620002030d17910ca057c81c8a1a80b345e4453890303ea1a5c36d86d91e2a157400f900f0aae16f4130850f004e389445b800120663e241398d7d09fe104a028c9c5207a2892000c00100a1001e88e80088003016401c883f003e000486c80670b76001c03090c923a6219a030c263027616ec57d8061003e04ec14981190bd20a3c1bf91d680c3007c6a38883040a115403082a303a238aa03dccd30011001e86c800100a2051c00391b70072098c2dd8f7b1e1a2552003c867003e43640008051028e08cc2dd91b704c6001c03d82b3130200e203dc05103464362003c173122e0004028823317fe436413180b9000e04ec227885b1c590146028881c80cf0004033803900a2000403d84f508020cdc546407b800200e4200801700a226a459f8aa700f601fc7eb913913fd01fe00080390802005c0288a9f00f60004200801700a226a459f8aa70916158486c8169046a14646c08bb3223e1ca44a186a10d3e0f7c1328e9500fd01ee028800100ce2a92028c051015501b61d0805b804a41aa028c05b0f8a000486c886900a2128c0b589290336034c1df405b90d2436402c883f02a6016c433405988722132028c0510f8a4364000803900b23c340cb806d00e3162c2f6406da1b2054c0008f0d0b7202b428f85c301e6) (ReplayFast.packedGroup 6 0xcc01d8851002e010403a8017103227f4904403b8066005c16c88188067010400b8005103200cc5128075144e41bc28c895b006a249421e80ce806b01042dc809e8067010400b8005103216e408688cb124a27b401388a080573ea45c68303058e039403440058156001400b8041007216e440c8aef0f4a043446587c1001b009c0cd40058082005c01c85b910321e9400280fb029a03d432d91b9001900160208017103200e42dc80b30f4a142c21880a11ef60014015828d193e196c006c19b0c6a3da4013800d0f8100ae0208017007200bc2dc88190862028421e856d01e23d940cd81fd004e036c3e081f11b2e167407f8526800b005c21880a1192a07c40e280bb000a03f46494017807201040358059006602cc01d802b01260bb401a80170b1601bc6d64059808200ec015809305da01fc03580170b1605cc02c806f1c6d024e020802b007600d403f80ab1076012c04987c102c609a428b88548127010401a801700d6162c2f682610066143405980931b6100ae020803b002e01ac2c585ed01da0354015804100fe01ac11980ab0fe21f0410a885281ab010400b806b0b1617b4076835b006a01fc0b980591b1602cc07580d880b30164055407f81aa10e421d807f01b3010401c803b002e01ac2c580d902e6003c6c591911a0a32cc181816481b3010401c801700d6162c2f6823301563be401988d9114248d4471407f808200e400b806b0b1610ec21c85ed23b201fc28580ab0f7e211c0b1851704d101fe020801700d6162c2f682330232462468a811723c204b40cd406b81aa060c01c804100fe0834059806b002e00ec0938c9701de368406c843b0f61060e020807f041a02cc035801710a600e401d812701b2325c6d080ef987a3f846cf80e91b4501fe425820d08761ea2035c041015601fc0b4907110a202ac0b1816908760104838820d111601ac51e407f80fe010406a905920e236ec10680b31b0a2fd402a84d51b52145c43a407f808203548388dbb041a02ac688852d091a02cc0778d8500fe00dc0b9806b15c905fe23d8038824f083401a8126817f02fc000417d806e42a2028c06f1d5d00ae015804100a21032015c02b008101ae02080b300d63be209dcc9701fe3682096c2031b5501ae0358b5a823f3cb408f40e5971a0c0c095801901c9043e087812d1de1043e09d8ce9021e33c2096cefd020233da095c12b1bee03a4096413b81d203fc77340bf827602fa08fc11f1d8105ee05a8f6082f3000c8578ed307b6242a0bbc3dd10bd05d6802809282e3332c75180f901c23a7c7968e9c82df2c5c0ed8e7282cb38f40808e3682773284080813a82bb01040b9801703e22264726868b0052386c6a2834f194d053e66a8eb102023af206ac0350071028e05180d48297162c5c2854309de13cc2b58b7d020e2e0444e817b1f4e07ac2764147a3be052c56e406385da2e3419182bd00c504ee75f8df3082a3ae208fc11f19b104de09b8ccd01fe3aaa09bc10f01d2333a02ac0551b3d04b66fd8f0b082a3c1a091c0dd194d032606e8cce80a33dcc0284095816a0002038ccdb1d6e0404761406f812a127a02acc970202368201ac06f006a01c409192191f32145c29186c10c6a3da406480551616066c8db80ab23ee1f42091c03500aa03b48ec8d871f3202548dd90a9033646dc91a87d0822b3f4418481df01363b0a038c03500d501be01d803500a901ae02a801700e2065a01ac0a50b7a2afc09d8035090a01ac7df84e680d7029401a85bd02762afc242811706fe010401d83b4806b0294037804104c604ec2de8afb025a00cc55f82930b1617a408b803503ce393a01ac173006a142c035406f814a04b409d8263022a00cc2de88ff055e33d40ed81df022e0104119858b0b0600ec24e8d0909c20c24844806f024604dc09cc4b102e504de2c5846d026e003c79c84af028d04de6598e4301fe38f2091c03b0066019c1038013029e34045c8812313fa013c055800f033600dc4b5412d802e0102095ccfb19e6328a08fc0ff1d910446204847f0b1d002617c8008821f0c3c0044107862a0022080c313001103fe18b800881f30c6400440e9863a0022023c04700110126024800881c30c7c00440df8622002206ec3210011036617d800881ab102c1e440b7881603a2000c425000102d606f800081630f1400040a18b2e000204cc4cd139d025e100812a812b128c0ae402d892e15bc0164091935e2acc5278fe5156d01fe16a800880e708b4004406f81ba0002005c00b020d0106005804080ab002c7f640518a160b94039404f8a3205fa016c59903fa019a00ec0a5085a0422005c039003a1a5c36d8f691126002c901816318a2083a005c01d0016480c529400d82c6083c07f81b08017002c006806f0a1a098408f801d02710036005801d0b6a0034016843b2406439c483402d93fa480200ec00b003a00b401985b5009e0154005802d006616d402786890a3e1104028800b005a15cc019823d0b6a00740c2816f04ca1a5c36d8f69032e48ec23e807f1512029405a80950372025c12b80b080ff002c0cb923b04ca06140af86970db23c542ab8573158206e48dd901103f607f41ba8dc907ae401a02ac6970db23c54884920f22fa27f421c8b0080a315cc11e89fb03ba39ea016c00b003a06140af86970dc2173402885270742)) (q (ReplayFast.packedGroup 6 0x65c91d80b3192e03bc02a813b096e014428f846d18f63fa48a0406b80d600e2039c0f302d6055a035c0090412000c0db8127185a36540439191198239d408083031ced00c607b8226800304ac000400981960022014c4f9095a04da00dc1011ced004e7178172801300e400181af036e004c0598009040a044400d80ab1446008c6c2816902da063a011ca5903f20c0c02a401b801206bc10280130fa2361c14480aa8013000c0db83090006004c00487d10d26006c0db809b1d3e060408e40098006004c059813d1af206dc1848da11ade04ec64b8051010202ac2368da507c202ec42f87f3017a002403b401b8006004c05981b70036369c64b80ef0006004c00d80b3036e35bc64b8da100aa04ec028846d08f631ec6d28d791a760f841cd80ab01761fcc06080bc80371f44136801583fe02aa009c003036e004c02b8015003600a410e8e7c8037015c00181b7035e0f9c0fc84b305da009c0e6800f03f500560098057000606dc0d7802300a201ec00d8b8d006211c404a806b04ce0c0c184801500ea044426e8a591b7a262c0e6878d1aae086403980e9157101ce2248cd680d7000c0db81af06060c2403a811114b213740ad816e806306bc24284e10211008e009825f00ae000c0db847b043a008c1818015232201e408d4023800606dc00fccc11cee040473a401381d6008c00981e50326065c00181b719963a740808e9f003e3a9a009c00308f611b40c98197036e115c191801303ca332c6e38ea51b3a3a7c706804901120f8404686c68047064c00181b7004600a40fc81e502dd00a600181b7035e044408f402380a2000c0db81af026e008c08883088047000c0db8051026e065c00fc1ad0265006e0018197036e46440098303026d004e0018c07036e06bc63f8d05010e007c10281891575000e011801b007206e4001811902e60cac1038031045a39ec014898b0026147c0f383d9020d00c600181268047000c093802301f239ea011c003024e08b41848e76803708b4028801b02ea00e40dc81190046004a014c00302e6049c0148e14804706bc22084808027000c0b981271c2a243485281d4800705d40658023045a004c00181eb03ba39ec035830b00e623cc42f4003800608b428f4003804608b40098003061600e40dc811914b22c5c0f28031131501ae73e898b02322962001c06b002608b4001825d032e00e40d7810d0a8237240de81bb131501ae009822d000600c60ec8dc90a8208aa001c0030062080c0f780c302f100c66e38f791d3e05dc7514023845a089400d80510612053c009803909f206bc25b8023076a077401381710392080c092899a804708b4184814f044a13e425b80131315006e1d080228027051c0f081db002606a4106810d00622b72009c17503b606240f3801b03d2032c009806b1cee39ec07f8e730a3207ba07fcea901fe373a0a3c17503c2059c0d4820d021a168c2d281db028d053e111814e845b06a4115c0a7021903e607c8cc0845304c40e84225837200e207fc3dd040501ce0018e7f099239da011c02300e5006e0c4801b061503260d784828047008c07f8c3d01923af2011c2250046037466642259d6203a466a41079d8616bc74f40ff820e03fc66a42238446333c0708eaa8447037c07c8ccc82eb081c01c40a7835e00e202fc1750446017c08080a68447037c0708cc482eb330c74180f91d0d052e0078e1c802f005c0ba4091802e0242020c01702960102017c02f008105160a2804080af015c02040758082005c03a405f80be0102110c0171691029e053804081a3005c06840d781ae010210fc0171c89087600b90048437005c80b4219802e2a2a106c5b3008108266318040840f3f5c020420588560102101c0171319080600b91a083ff005c8ac41fb9db601020f8cf0d008104f600b813c83df005c4fa41ed802e252c02041e5802e0c120f1c0172435075e00b8a0283ab005c48841d3a10e01020e8d0910081073e7ff8040839b005c7e341cb92a201020e4c01712b5071659f80408387474402041c199ca01020dfd199008106f68c480408373165402041b7880201020dac58d008106ce2c38040835f16e402041ad8afe01020d5c56d008106a62b58040834f005c46241a3802e29120cfc0171031067600b88bc8333005c5484195802e22020c9c0170505050e00b81428323005c40b418f802e20820c6c0170f41062e00b881e830b005c4124183802e208a0b2c4ef008105362798040825b005c48f4127802e07c208cc4f50081045e2c58040821b164402040fd802e251a07dc0170f7503d600b893e81e3162402040ed802e24c2072c017149d027604e804081b3005c11a40d58076239a067c03b0f4d03160fe8f61085a02d205dc017103502be02085b91ae5027e01d889480a3014401c409387020312043c9711a0a01042bf84ad015d014602085b90126021c6d180510b223f5c2b58e7903be076c06581dd1d96372c28c87fa8127005c34c4087808202cc8c885b918ae48ec066907d1d5e01bc2008b3f06160542028c041002e10042dc8c571cf207c40438051019a04f2043c0170082029420285b903e2069402887730a1e051408a8087210d014602085b917021e9491d82ed00a101fe0b98e2080d7006c90a819f1b91016600b804103e239d42c58e86807700e4019c0ab000a) (ReplayFast.packedGroup 6 0x363428c81f503023b34108802d03c6474c21c80f4805b0024008802d033d00be27c8008805b00e42af85190ece286435f813101923c547d8402b82320022010c0110032083c1e883d51c3e2e6c7434019807200443218f690b9a196c293828d074208a2006c4390331002600f8009001a00e40d780190056049c2f480310f8200b40af87cd087600843cc802f033500b60558ac51c42066c5198f731f3e366c0168057010a04e405a80a3038500c60d580ab000e058c5628e2103363dcc04281fd00ae02d4051813900cd00ae055884b0f86001c0b18ac50336474c21c883c8033002401c8019109617b421d81f10f5100660048039001a00642f681f11f32008401a819a8033002401c800d0bda07c40598d9b006a066c0ee826b1b5500360068009033e00e42f681f10031003601c81af033e10ec0c68009087206448e980510155002601c8009005602ac00681af033e063c079819b03ee00c407d8d1b0306071401b8072806306bc0d282650a1e035c52f81ce801b06bc004802b015600c409a800c8063049c007807e801300e400f8211000600ac0e782ed00de31bc7448127076a09940048ef1037a0c2418182c5183e012c10d81c70002464412885328057033c21d87a5015606343d7803900621e74136816d23c6051401580d6806302ac0d581cf000e035a016c007243100ae1d780ae805310e44914023835e009a009c25d0131000e10f80028023045c00140018006004c0088001029a059408b84c505da008c0a884dd005200b4018803b024e07740ec81a51ede00ac66e8cbd19c6042c108821301963272015c04301ba3bcc76a8e6f1dd20524280839902160124015403b9986037474240319cca037465b402d800600a40008117029a059400982ed1d0e000c000814d0026059417680230052045c77b801102a213747338eef19ce020c01f8393098a049c0ee8e71034a3b5c0a48f6f1dd61404085802b84ee345a014c00102ca053403780138002053400985450a8e00ac09f84e68027000c0008117002600e40d980110401005e01d88848027000c000814d02ca004c0d980cd025e0044093800f0296048c0fd40138006000408b814d002205440d980cd02ca2e340098385020603640018001029a045c0088151024e05940d48029058e023c05682170242003c0cd8ddd1c26090400b40298002053418140118002053400883b48037027c02d80d4802300a400d80108053000c000901f029a0e840b28117026200a40b9802d1c3e03846534029800600040b28173029a407c01483a1026200b47d48e16805b19e40ea4029800600040a680110036407c08b805f000600040a680110036036401581650366045c53980291dea031c0c3815c8057000c0a68117170a01045bd80df16f9006e001800102ca06cc06691ef09ce296461240118006000406c83a102ca02ac00d843b00b61eba000c01102fe0002004c33b0011000601c802b002206a40e78471005a2e3401e8063000200c402281a9039e2e3403480b10605011660e80b6806306a40e7802d0bda00c201ec011005a31f401e402f805e393a01ec0110352073c0168b8d08e200ac2f6800101a20e1401e80e7020a14440de403d839e00c60f681fd01b500b600181a90022073c01580f1001204f401681270bda07b40308129035207b40c38e4e805b477417680cd00ca00f47b6402b8072000c0158497002206a409881ed039e00c412f8045005a11ac1638c848063000c07881a9039e011c09381ed015601440cd85e9051a00c432d8f6913ae0562028c19b01f62de40c24031892e06a428591c91366074c01889c2808f17b491d403380a602aa015c497002206a40a1822103da073c238802b01c500460d48010806328cc069402f8006097c02240298126441a011c14d09aa0ed4004401f81b2000a00bccab1c620384719401582c604b2002c00301b210ec00240078072000c0558163002a069405980d9002e001a00dc0050f4d001e22b80ab034a005400d80b3024e32540238007087600ca003c163041e3da432d86430b9a18e400381548037067c00cc43b0319005e017812702e6360a00ac01501563e6428b85230b3a0d6c3d24011814e06d2004c00302a2045c08740038022002401c8209000606dc00b84f9018e00642698008803300640018039036e0024104801709f2061c00481bf03d6089a00cc003007206dc0048209002e13e40cb81ab09ba134426a81c114b2262c0ee8030802f00e400181b7035e08141848039035e08140cb8017000606dc00c923b1fa204548934019801200e41048019096e06bc10281270a3e39fc09380ab1c2a058c28b8988803300e40d782050012065c1048003036e0f9c00c81f1024e330400d80588033000c01c8017036e3f4404d807103be39da008c017014a002401c8209000606dc0d780110032065c00f8205060e01540b08029095a008c5f180511fa211b48148113017e0dcc6ea4055801206ac05c81e7012d008e00c8003007206dc0d7801f040a0c1c0048209095a147c038401f8012444400f898b03ba072a00fc009000606dc104818709f1005e01c800300aa008c8c881b70606000c01c805500d6008c05981b7032e0994682807b002e007a011c003036e002410480231b0a325c02e8d9480ab01ac00480390412000c0db81af040a))) (q (q (ReplayFast.packedGroup 4 0x29c0178001031e02ac0b484ab0d52191431d90a9000a0d6c0cf812702e6083c054800701da03cc0ca40078012067c0d881fb1bfa44dc60a4005831e067c00280370156002c0b4817d0002001c0d1843b033a12ac3548645003a083a005c02f000b00240cf8003029a0032001c003000a00d2003c439033d001605380090022001c002802b0006003c0cf9137002a062a002c003033e10ec0c680038016007c00180050156001c0d0801720de099c1358013116d005e26282650a3e013c00b80a70b86033200bc017004e10e4837804d04ce050452e4027a0de099c0a081d6802f10bc2168ae080170014003800b007200ac8f48015898a07c428f85190b85002e0058006801f2e1491d400b8072029c00480110a1a2e140f8906f04d6066c12e8027001500160758004800f003c003800f0f32003c21d8016801f00b428c8015001e01f4133826b018a066a007c0a7001e00540558031005a146403e803302c624748e9802880670054004802d024e0084055400f802a00b400481270156003c0104015802a099c0454015806200b428c80ab006a00240938033002a09a41ea83d100b212dc0fd4033805a146405580fb02c6148c21686c102823da401940358342063a018c519034202ac0fa81811d9a00c410a80fc806302ac10a80a70156) (ReplayFast.packedGroup 3 0x7441d08013014202ac00291bf0032149c13390030416083c2ce81f302f6243c0058a5c80270024008803903a20e8421680a50212149c36486610dba066a007c851001b002400880ab005e000401c806d03a1002e05380cc800f002c00387ae8017001c21d80d4800f00bc0538039001200440558001090e0e8400d8169006e423a002c0a70012063c002819f0006001c01b814d001603cc048400b8012063c0cf8007006e0534001843b034d001e05380ab031e05a40048005033e000c85484ab0d521914003814d01ca03cc8b781a6800f02ac0c7800502d212ac3548645005e00040038169041e02943b981fe800f)) (q (ReplayFast.packedGroup 2 0x21cc0008007036e02ac002805b004a0e8432d91ab03a1001e01580018072000400481650156000c0c1800b001a2114011815303361a4c003400d8006000400481650872214a005c0030156060c4298009024e1f2c0b18020800300340004007a0461b72000c02f001200440078001000e001401c842d0872) (ReplayFast.packedGroup 0 0x2027400380030072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27057 : (runProg 6 (evenMask 217) (s27057,get4 s27057 0) p27057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h30 h46 h52 h56 h63 h64 h68 h76 h84 h87 h90 h106 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s27057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4813 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1277 121),Z5436,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2285,Z6366,Z2285,Z2285⟩,⟨Z3430,Z7405,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z339 7),Z4924,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u87 Z1590 87),(R Z5577 u117 117),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2501 u110 110),Z6688,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3689,(R (R Z7703 u24 24) u52 52),Z3689,Z3689⟩⟩,⟨⟨Z679,Z5042,Z679,Z679⟩,⟨Z1791,(R Z5743 u117 117),Z1791,Z1791⟩,⟨Z2735,Z6885,Z2735,Z2735⟩,⟨(R (R Z4003 u12 12) u76 76),Z7829,(R (R Z4003 u12 12) u76 76),(R (R Z4003 u12 12) u76 76)⟩⟩,⟨⟨(R u20 Z926 20),(R Z5294 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1969,(R Z6012 u68 68),Z1969,Z1969⟩,⟨Z3106,Z7081,Z3106,Z3106⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4832 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1379,(R Z5465 u106 106),Z1379,Z1379⟩,⟨(R Z2342 u110 110),Z6468,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3505,(R (R Z7520 u24 24) u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),Z4955,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1649,(R Z5618 u107 107),Z1649,Z1649⟩,⟨(R Z2556 u117 117),(R (R Z6769 u28 28) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3775,(R Z7736 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z713 7),Z5210,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1836,(R Z5774 u106 106),Z1836,Z1836⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6904,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4211⟩,⟨⟨(R u87 Z1060 87),(R (R Z5336 u90 90) u117 117),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2030,Z6092,Z2030,Z2030⟩,⟨(R u126 Z3200 126),(R Z7130 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4852 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1461,(R Z5495 u117 117),Z1461,Z1461⟩,⟨Z2401,(R Z6516 u24 24),Z2401,Z2401⟩,⟨Z3566,Z7557,Z3566,Z3566⟩⟩,⟨⟨(R Z518 u12 12),Z4983,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5659 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R (R (R Z6829 u24 24) u28 28) u68 68),Z2611,Z2611⟩,⟨Z3827,(R (R Z7752 u28 28) u52 52),Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5237 u106 106),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R Z1870 u68 68),(R Z5819 u117 117),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u121 Z2957 121),Z6940,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4387 u107 107)⟩,⟨⟨Z1114,(R (R Z5374 u90 90) u106 106),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6168,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R (R Z7238 u24 24) u28 28),Z3317,Z3317⟩,(R (R (R Z4774 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z291,Z291⟩,⟨(R u126 Z1541 126),(R Z5538 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2463,Z6576,Z2463,Z2463⟩,⟨Z3619,(R Z7596 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z644,(R (R Z5012 u106 106) u107 107),Z644,Z644⟩,⟨Z1739,(R Z5711 u106 106),Z1739,Z1739⟩,⟨Z2659,(R Z6856 u68 68),Z2659,Z2659⟩,⟨Z3862,Z7791,Z3862,Z3862⟩⟩,⟨⟨(R u20 Z866 20),(R Z5271 u106 106),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1928,(R Z5968 u68 68),Z1928,Z1928⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7010,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4519 u107 107)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5397 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2207,Z6260,Z2207,Z2207⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩,(R (R (R Z4793 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5444 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6406 u24 24),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3446,Z7428,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z389 1),Z4930,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5598 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6713 u68 68),Z2507,Z2507⟩,⟨Z3712,(R (R Z7710 u24 24) u52 52),Z3712,Z3712⟩⟩,⟨⟨Z684,Z5049,Z684,Z684⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z5755 u106 106) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6889,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7844 u52 52),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5303 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1975 u110 110),(R (R Z6022 u52 52) u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3116,Z7091,Z3116,Z3116⟩,Z4643⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4838 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1389,(R (R Z5469 u106 106) u117 117),Z1389,Z1389⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨Z3515,(R Z7526 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z459,Z4961,Z459,Z459⟩,⟨Z1653,(R Z5628 u117 117),Z1653,Z1653⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6796 u28 28) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3783,(R Z7740 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z720 7),Z5214,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1849,(R (R Z5784 u106 106) u117 117),Z1849,Z1849⟩,⟨(R u57 Z2939 57),Z6919,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4235⟩,⟨⟨(R (R Z1097 u24 24) u30 30),(R Z5344 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u56 Z2047 56),Z6110,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3206 126),(R Z7136 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4742 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4857 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5512 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),(R (R Z6526 u24 24) u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3575,(R (R Z7578 u24 24) u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4992 u106 106),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1701 65),(R (R Z5668 u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R (R (R Z6837 u24 24) u52 52) u68 68),Z2632,Z2632⟩,⟨Z3832,(R (R Z7761 u28 28) u52 52),Z3832,Z3832⟩⟩,⟨⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5828 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4427⟩,⟨⟨Z1119,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1119,Z1119⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6190 u24 24),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1554,(R Z5545 u106 106),Z1554,Z1554⟩,⟨Z2472,(R Z6596 u52 52),Z2472,Z2472⟩,⟨Z3641,Z7614,Z3641,Z3641⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5016 u106 106),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1754,(R Z5718 u107 107),Z1754,Z1754⟩,⟨Z2663,(R (R Z6861 u52 52) u68 68),Z2663,Z2663⟩,⟨Z3868,Z7803,Z3868,Z3868⟩⟩,⟨⟨(R u20 Z879 20),(R Z5277 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1937,(R Z5980 u68 68),Z1937,Z1937⟩,⟨(R u57 Z3034 57),Z7023,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5413 u90 90) u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2243,Z6292,Z2243,Z2243⟩,⟨Z3384,Z7338,Z3384,Z3384⟩,(R (R Z4799 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,(R Z5450 u117 117),Z1341,Z1341⟩,⟨(R u46 Z2304 46),Z6416,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3470,(R Z7491 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z398 1),(R Z4937 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1635,Z5603,Z1635,Z1635⟩,⟨(R u57 Z2518 57),(R Z6732 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,(R (R Z7716 u24 24) u52 52),Z3725,Z3725⟩⟩,⟨⟨Z695,(R Z5195 u90 90),Z695,Z695⟩,⟨Z1820,(R Z5762 u106 106),Z1820,Z1820⟩,⟨(R (R Z2821 u117 117) u120 120),Z6893,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4103⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R Z5318 u90 90) u107 107),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3120,(R Z7105 u52 52),Z3120,Z3120⟩,Z4687⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4842 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,(R Z5476 u107 107),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6500 u24 24),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3524,Z7531,Z3524,Z3524⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4970 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1657,Z5636,Z1657,Z1657⟩,⟨Z2593,(R Z6802 u68 68),Z2593,Z2593⟩,⟨Z3789,(R Z7744 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z758,Z5222,Z758,Z758⟩,⟨Z1856,(R Z5796 u107 107),Z1856,Z1856⟩,⟨(R u121 Z2949 121),Z6925,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5348 u90 90) u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6126 u24 24),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7165 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4862 u12 12) u76 76) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1495,Z5519,Z1495,Z1495⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6536 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3594,(R Z7588 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z609,Z5000,Z609,Z609⟩,⟨Z1715,(R Z5675 u107 107),Z1715,Z1715⟩,⟨Z2642,(R (R Z6842 u28 28) u68 68),Z2642,Z2642⟩,⟨Z3839,(R Z7765 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z847 65),Z5250,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5843 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6979,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4455 u117 117)⟩,⟨⟨Z1125,(R (R Z5384 u90 90) u107 107),Z1125,Z1125⟩,⟨(R u46 Z2149 46),Z6218,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3341,Z7258,Z3341,Z3341⟩,(R (R (R Z4784 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4887 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1565,Z5560,Z1565,Z1565⟩,⟨Z2487,Z6632,Z2487,Z2487⟩,⟨Z3647,Z7663,Z3647,Z3647⟩⟩,⟨⟨(R u46 Z656 46),(R Z5024 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1762 u106 106),Z5727,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2695,(R (R Z6867 u52 52) u68 68),Z2695,Z2695⟩,⟨Z3882,(R Z7810 u52 52),Z3882,Z3882⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5281 u107 107) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,(R (R Z5988 u24 24) u68 68),Z1953,Z1953⟩,⟨(R (R Z3069 u107 107) u127 127),Z7060,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4567 u106 106)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5424,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2248,(R Z6308 u24 24),Z2248,Z2248⟩,⟨Z3412,(R Z7354 u28 28),Z3412,Z3412⟩,(R (R (R Z4803 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨Z2332,Z6448,Z2332,Z2332⟩,⟨Z3498,(R Z7515 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R Z4946 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1642,(R Z5611 u106 106),Z1642,Z1642⟩,⟨(R u121 Z2541 121),(R (R Z6746 u52 52) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3742,(R Z7729 u24 24),Z3742,Z3742⟩⟩,⟨⟨(R Z703 u110 110),(R Z5201 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1827,(R Z5768 u106 106),Z1827,Z1827⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6897,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5323 u90 90) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1993 7),(R Z6062 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7124 u24 24),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4847 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5486,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6508 u24 24),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3531,Z7547,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4975 u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1666 1),(R Z5648 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z6811 u68 68),Z2605,Z2605⟩,⟨Z3806,(R Z7748 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R Z784 u12 12),Z5228,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1866 u68 68),(R (R Z5803 u107 107) u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z2953 121),Z6932,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4363⟩,⟨⟨Z1108,(R (R Z5363 u90 90) u106 106),Z1108,Z1108⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6134,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3302 126),Z7211,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4868 u12 12) u76 76) u107 107),Z268,Z268⟩,⟨Z1499,(R Z5532 u106 106),Z1499,Z1499⟩,⟨(R u46 Z2455 46),(R Z6554 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z625,Z5006,Z625,Z625⟩,⟨Z1729,(R Z5689 u117 117),Z1729,Z1729⟩,⟨Z2647,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2647,Z2647⟩,⟨Z3858,(R Z7774 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z854 65),(R Z5264 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5958 u68 68),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),(R Z6995 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4477 u107 107)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5390 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2194,Z6244,Z2194,Z2194⟩,⟨Z3355,Z7300,Z3355,Z3355⟩,(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1574 u23 23),Z5566,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2497,Z6656,Z2497,Z2497⟩,⟨Z3663,(R (R Z7692 u24 24) u28 28),Z3663,Z3663⟩⟩,⟨⟨Z663,Z5036,Z663,Z663⟩,⟨Z1768,Z5733,Z1768,Z1768⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6879 u52 52) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3886,(R Z7815 u52 52),Z3886,Z3886⟩⟩,⟨⟨(R Z915 u90 90),(R Z5288 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1960,(R Z5996 u68 68),Z1960,Z1960⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7072 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4591 u107 107)⟩,⟨⟨(R u57 Z1245 57),Z5431,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,(R Z6358 u24 24),Z2256,Z2256⟩,⟨Z3424,Z7382,Z3424,Z3424⟩,(R (R Z4807 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4814 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 Z1279 121),Z5438,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6394 u52 52),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3441,Z7407,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z341 7),Z4926,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5588 u106 106),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2503 u110 110),(R Z6694 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3690,(R Z7705 u24 24),Z3690,Z3690⟩⟩,⟨⟨Z680,(R Z5043 u117 117),Z680,Z680⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5748 u117 117),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6886,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4007 u12 12) u76 76),(R Z7832 u52 52),(R (R Z4007 u12 12) u76 76),(R (R Z4007 u12 12) u76 76)⟩⟩,⟨⟨(R Z943 u23 23),Z5296,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1971 u110 110),(R Z6014 u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3107,(R Z7084 u24 24),Z3107,Z3107⟩,Z4631⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4833 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1384,(R Z5466 u106 106),Z1384,Z1384⟩,⟨(R Z2344 u110 110),Z6472,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3509,(R Z7521 u24 24),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z431 65),(R Z4956 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1650,Z5625,Z1650,Z1650⟩,⟨Z2560,(R (R Z6777 u52 52) u68 68),Z2560,Z2560⟩,⟨Z3776,(R Z7737 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z714 7),Z5211,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1845,(R (R Z5775 u106 106) u117 117),Z1845,Z1845⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z6905,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,(R Z4215 u106 106)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5340 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u56 Z2036 56),Z6100,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3201 126),(R Z7132 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4853 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5504 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,(R Z6518 u24 24),Z2402,Z2402⟩,⟨Z3568,(R Z7559 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z519,Z4984,Z519,Z519⟩,⟨(R u65 Z1695 65),(R (R Z5663 u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2612,(R (R Z6831 u24 24) u68 68),Z2612,Z2612⟩,⟨Z3828,(R Z7753 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5239,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6942,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4403⟩,⟨⟨Z1115,(R (R Z5375 u90 90) u106 106),Z1115,Z1115⟩,⟨(R u57 Z2099 57),Z6172,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,(R Z7241 u24 24),Z3318,Z3318⟩,(R (R (R Z4775 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z292,(R (R (R Z4874 u12 12) u76 76) u107 107),Z292,Z292⟩,⟨(R u126 Z1542 126),(R (R Z5542 u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2465 46),Z6580,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3620,Z7605,Z3620,Z3620⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5013 u106 106),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1741,(R Z5712 u106 106),Z1741,Z1741⟩,⟨Z2660,(R Z6857 u68 68),Z2660,Z2660⟩,⟨Z3863,Z7798,Z3863,Z3863⟩⟩,⟨⟨(R u20 Z875 20),(R Z5272 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1931,(R Z5970 u68 68),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7019,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4523⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5399 u90 90) u117 117),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2210,Z6268,Z2210,Z2210⟩,⟨Z3376,Z7335,Z3376,Z3376⟩,(R (R (R Z4794 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4818 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z6408 u24 24),Z2295,Z2295⟩,⟨Z3447,(R (R Z7442 u24 24) u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z392 1),Z4931,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5599 u107 107),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6715 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7711 u24 24),Z3713,Z3713⟩⟩,⟨⟨Z686,(R Z5052 u117 117),Z686,Z686⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u126 Z2815 126),(R Z6890 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4055,(R Z7846 u52 52),Z4055,Z4055⟩⟩,⟨⟨(R u20 Z973 20),(R Z5308 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1976 u110 110),(R (R Z6024 u52 52) u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3117,(R Z7093 u52 52),Z3117,Z3117⟩,Z4655⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4839 u12 12) u76 76) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1390,(R Z5471 u106 106),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6494 u24 24) u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3517,(R Z7527 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z461 u12 12),Z4967,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1654,Z5630,Z1654,Z1654⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6797 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R Z7741 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z722 7),Z5215,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1850,(R Z5789 u107 107),Z1850,Z1850⟩,⟨(R u57 Z2941 57),Z6920,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5345 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2049 56),Z6112,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3208 126),(R Z7143 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1485,Z5513,Z1485,Z1485⟩,⟨(R u63 Z2418 63),(R (R Z6528 u24 24) u52 52),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3589,(R Z7581 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z4993 u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1703 65),(R Z5672 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R (R Z6839 u28 28) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3833,(R Z7762 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,(R Z5833 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z6968,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4431 u106 106)⟩,⟨⟨Z1121,(R (R Z5380 u90 90) u106 106),Z1121,Z1121⟩,⟨(R u46 Z2137 46),(R Z6192 u24 24),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3333,(R Z7252 u28 28),Z3333,Z3333⟩,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4881 u12 12) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u63 Z1557 63),(R (R Z5547 u106 106) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2479 u64 64),Z6600,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3642,(R Z7632 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z652,(R (R Z5017 u106 106) u117 117),Z652,Z652⟩,⟨Z1757,(R Z5720 u107 107),Z1757,Z1757⟩,⟨Z2664,(R Z6862 u68 68),Z2664,Z2664⟩,⟨Z3875,Z7804,Z3875,Z3875⟩⟩,⟨⟨Z882,(R Z5278 u107 107),Z882,Z882⟩,⟨(R u46 Z1939 46),(R Z5982 u68 68),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3046 121),Z7035,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4547⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5419,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2244,Z6294,Z2244,Z2244⟩,⟨Z3385,Z7339,Z3385,Z3385⟩,(R (R Z4800 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4824 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2308,Z6428,Z2308,Z2308⟩,⟨Z3471,(R Z7501 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z415 65),(R Z4941 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1637,(R (R Z5608 u106 106) u107 107),Z1637,Z1637⟩,⟨(R u57 Z2524 57),(R Z6733 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3727,(R Z7717 u24 24),Z3727,Z3727⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5198 u90 90) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1822,(R Z5763 u106 106),Z1822,Z1822⟩,⟨Z2825,Z6894,Z2825,Z2825⟩,(R Z4107 u117 117)⟩,⟨⟨Z1023,(R Z5319 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6056,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3121,Z7112,Z3121,Z3121⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4843 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1427,(R Z5479 u107 107),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6502 u24 24),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3527,Z7535,Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4971,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1658,Z5638,Z1658,Z1658⟩,⟨Z2598,(R (R Z6804 u52 52) u68 68),Z2598,Z2598⟩,⟨Z3801,(R Z7745 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z779 u12 12),Z5223,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1858,(R Z5797 u107 107),Z1858,Z1858⟩,⟨(R u121 Z2950 121),Z6926,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4295 u90 90)⟩,⟨⟨Z1103,(R Z5350 u90 90),Z1103,Z1103⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6128 u24 24),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7168 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4863 u12 12) u76 76) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1496,(R Z5522 u106 106),Z1496,Z1496⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z6538 u28 28),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3596,(R Z7589 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z620,(R Z5002 u106 106),Z620,Z620⟩,⟨Z1723,(R (R Z5676 u107 107) u117 117),Z1723,Z1723⟩,⟨Z2643,(R (R Z6843 u28 28) u68 68),Z2643,Z2643⟩,⟨Z3840,(R Z7767 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z849 65),(R Z5254 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5848 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6986 u24 24),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4463⟩,⟨⟨Z1126,(R (R Z5385 u90 90) u107 107),Z1126,Z1126⟩,⟨Z2151,Z6224,Z2151,Z2151⟩,⟨Z3351,Z7261,Z3351,Z3351⟩,(R (R (R Z4785 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4889 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u63 Z1566 63),Z5561,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2488,Z6644,Z2488,Z2488⟩,⟨Z3649,(R (R Z7688 u24 24) u28 28),Z3649,Z3649⟩⟩,⟨⟨Z657,(R Z5027 u107 107),Z657,Z657⟩,⟨(R Z1763 u106 106),(R Z5728 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,(R (R Z6872 u52 52) u68 68),Z2700,Z2700⟩,⟨Z3883,Z7811,Z3883,Z3883⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5285,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R (R Z5990 u28 28) u68 68),Z1954,Z1954⟩,⟨Z3071,Z7061,Z3071,Z3071⟩,(R Z4571 u106 106)⟩,⟨⟨Z1235,Z5425,Z1235,Z1235⟩,⟨Z2250,(R Z6310 u28 28),Z2250,Z2250⟩,⟨Z3413,(R Z7355 u28 28),Z3413,Z3413⟩,(R (R (R Z4804 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1372,Z5458,Z1372,Z1372⟩,⟨Z2334,(R Z6450 u24 24),Z2334,Z2334⟩,⟨Z3500,(R Z7516 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z424 65),(R Z4947 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1643,(R (R Z5613 u106 106) u117 117),Z1643,Z1643⟩,⟨(R u121 Z2542 121),(R (R Z6753 u24 24) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,(R (R Z7732 u24 24) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R Z704 u110 110),(R Z5206 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1829,(R Z5769 u106 106),Z1829,Z1829⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6898,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4195⟩,⟨⟨(R Z1049 u23 23),(R Z5325 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1995 7),Z6068,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3195 126),(R (R Z7126 u24 24) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R (R Z4735 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5488,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6510 u24 24),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3534,Z7548,Z3534,Z3534⟩⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨(R u1 Z1672 1),(R Z5653 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,(R Z6814 u68 68),Z2607,Z2607⟩,⟨Z3809,(R Z7749 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z800,Z5229,Z800,Z800⟩,⟨(R Z1867 u68 68),(R (R Z5807 u107 107) u117 117),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u121 Z2954 121),(R Z6936 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4371⟩,⟨⟨Z1109,(R Z5365 u90 90),Z1109,Z1109⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u126 Z3303 126),(R Z7213 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4869 u12 12) u76 76) u107 107),Z269,Z269⟩,⟨(R u126 Z1530 126),Z5535,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2456 46),(R (R Z6562 u28 28) u52 52),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3615,(R Z7593 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z631,Z5007,Z631,Z631⟩,⟨Z1734,(R Z5698 u117 117),Z1734,Z1734⟩,⟨Z2648,(R (R Z6847 u28 28) u68 68),Z2648,Z2648⟩,⟨Z3859,Z7778,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5268 u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R Z5960 u68 68),Z1924,Z1924⟩,⟨(R u57 Z3021 57),(R Z6996 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4479 u107 107)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5392 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2196,Z6248,Z2196,Z2196⟩,⟨Z3359,Z7303,Z3359,Z3359⟩,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1580,(R Z5568 u117 117),Z1580,Z1580⟩,⟨Z2498,Z6664,Z2498,Z2498⟩,⟨Z3665,(R (R Z7693 u24 24) u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u46 Z665 46),Z5037,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1773,(R Z5734 u117 117),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6881 u52 52) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R (R Z3975 u12 12) u76 76),Z7823,(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5290,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1962,(R Z6000 u68 68),Z1962,Z1962⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7074,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4599 u107 107)⟩,⟨⟨(R u57 Z1248 57),(R Z5433 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z6360 u24 24),Z2259,Z2259⟩,⟨Z3425,(R Z7390 u52 52),Z3425,Z3425⟩,(R (R Z4808 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4815 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1280 121),Z5441,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6400,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3443,(R Z7409 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z343 7),(R Z4927 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1606,(R Z5589 u107 107),Z1606,Z1606⟩,⟨(R Z2504 u110 110),Z6708,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3691,(R Z7707 u24 24),Z3691,Z3691⟩⟩,⟨⟨Z681,Z5045,Z681,Z681⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5753 u106 106) u107 107),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6887,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R (R Z4011 u12 12) u76 76) u106 106),Z7834,(R (R (R Z4011 u12 12) u76 76) u106 106),(R (R (R Z4011 u12 12) u76 76) u106 106)⟩⟩,⟨⟨Z958,(R Z5299 u117 117),Z958,Z958⟩,⟨(R Z1972 u110 110),(R Z6016 u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3114,(R Z7085 u28 28),Z3114,Z3114⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1386,(R Z5467 u106 106),Z1386,Z1386⟩,⟨(R Z2345 u110 110),Z6476,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3510,(R Z7522 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z440,Z4959,Z440,Z440⟩,⟨Z1651,Z5626,Z1651,Z1651⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6779 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z7738 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z716 7),(R Z5212 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1846,(R Z5777 u106 106),Z1846,Z1846⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z6910,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4223⟩,⟨⟨Z1076,(R (R Z5342 u90 90) u106 106),Z1076,Z1076⟩,⟨(R u56 Z2042 56),Z6102,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3203 126),(R Z7134 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4854 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5510,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),(R Z6522 u24 24),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3570,(R Z7566 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z4986,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5664 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R (R Z6832 u24 24) u68 68),Z2613,Z2613⟩,⟨Z3829,(R Z7754 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z811,Z5240,Z811,Z811⟩,⟨Z1888,(R Z5824 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z6948 u24 24),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4407 u117 117)⟩,⟨⟨Z1116,(R (R Z5376 u90 90) u106 106),Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7245 u24 24),Z3319,Z3319⟩,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z4876 u12 12) u76 76),Z293,Z293⟩,⟨(R u126 Z1546 126),(R Z5543 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2467 46),Z6584,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3633,Z7607,Z3633,Z3633⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5014 u106 106),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1744,(R (R Z5713 u106 106) u117 117),Z1744,Z1744⟩,⟨Z2661,(R Z6858 u68 68),Z2661,Z2661⟩,⟨Z3864,Z7799,Z3864,Z3864⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5273 u106 106) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u46 Z1933 46),(R Z5974 u68 68),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3032 57),Z7021,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4531⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5401 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨Z3380,Z7336,Z3380,Z3380⟩,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4820 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5446,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2297 46),(R Z6410 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3449,(R Z7444 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z395 1),Z4932,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5600,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6716 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,(R Z7714 u24 24),Z3719,Z3719⟩⟩,⟨⟨Z689,(R Z5193 u90 90),Z689,Z689⟩,⟨Z1818,(R (R Z5759 u106 106) u107 107),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6891 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4071,(R Z7849 u52 52),Z4071,Z4071⟩⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5315 u90 90),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z6028 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3118,(R Z7096 u24 24),Z3118,Z3118⟩,Z4675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1391,(R Z5474 u107 107),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6496 u24 24) u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3519,(R Z7528 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z462 u12 12),Z4968,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1655,Z5632,Z1655,Z1655⟩,⟨Z2589,(R Z6799 u68 68),Z2589,Z2589⟩,⟨Z3786,(R Z7742 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z723 7),Z5216,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1852,(R (R Z5792 u107 107) u117 117),Z1852,Z1852⟩,⟨(R u57 Z2946 57),(R Z6921 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4247⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5346 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2052,Z6114,Z2052,Z2052⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7150 u52 52),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4860 u12 12) u76 76) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1487,Z5514,Z1487,Z1487⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z6530 u24 24),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3591,(R Z7584 u24 24),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z4994,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u65 Z1704 65),(R Z5673 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R (R Z6840 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3835,(R Z7763 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z843 65),(R Z5248 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R Z5839 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z6975,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4435 u107 107)⟩,⟨⟨Z1123,(R (R Z5382 u90 90) u107 107),Z1123,Z1123⟩,⟨(R u46 Z2141 46),Z6202,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3335,(R Z7253 u28 28),Z3335,Z3335⟩,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4883 u12 12) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u63 Z1560 63),(R Z5549 u106 106),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2485,(R Z6622 u52 52),Z2485,Z2485⟩,⟨Z3644,(R (R Z7633 u24 24) u28 28),Z3644,Z3644⟩⟩,⟨⟨Z653,(R Z5019 u106 106),Z653,Z653⟩,⟨(R Z1759 u106 106),Z5725,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2665,(R Z6864 u68 68),Z2665,Z2665⟩,⟨Z3880,(R Z7806 u52 52),Z3880,Z3880⟩⟩,⟨⟨Z897,(R Z5279 u107 107),Z897,Z897⟩,⟨(R u46 Z1942 46),(R Z5984 u68 68),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3048 121),Z7039,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u87 Z1177 87),(R Z5421 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2245,Z6304,Z2245,Z2245⟩,⟨Z3386,Z7342,Z3386,Z3386⟩,(R (R Z4801 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4826 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1363 u28 28),(R Z5454 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨Z3472,(R (R Z7512 u24 24) u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4942 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1638,(R Z5609 u106 106),Z1638,Z1638⟩,⟨(R u57 Z2525 57),(R (R Z6737 u24 24) u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3729,(R Z7726 u24 24),Z3729,Z3729⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5199 u90 90) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1823,(R (R Z5764 u106 106) u117 117),Z1823,Z1823⟩,⟨(R u56 Z2826 56),Z6895,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4113⟩,⟨⟨Z1032,(R Z5320 u90 90),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z6058 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3123,(R (R Z7118 u24 24) u28 28),Z3123,Z3123⟩,Z4703⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4844 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5481,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6504 u24 24),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3528,Z7542,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4972,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1659,(R Z5639 u117 117),Z1659,Z1659⟩,⟨Z2599,(R (R Z6808 u28 28) u68 68),Z2599,Z2599⟩,⟨Z3803,(R (R Z7746 u28 28) u52 52),Z3803,Z3803⟩⟩,⟨⟨(R Z780 u12 12),(R Z5225 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1861,(R Z5800 u107 107),Z1861,Z1861⟩,⟨(R u121 Z2951 121),Z6928,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z1105,(R (R Z5354 u90 90) u107 107),Z1105,Z1105⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6130 u28 28),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7176,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4864 u12 12) u76 76) u106 106) u117 117),Z247,Z247⟩,⟨Z1497,(R Z5523 u107 107),Z1497,Z1497⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R Z6550 u28 28),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3611,(R Z7590 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z621,Z5004,Z621,Z621⟩,⟨Z1724,(R Z5678 u107 107),Z1724,Z1724⟩,⟨Z2645,(R (R Z6844 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3841,Z7771,Z3841,Z3841⟩⟩,⟨⟨(R u65 Z851 65),(R Z5258 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5853 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z3018,(R (R Z6990 u24 24) u52 52),Z3018,Z3018⟩,Z4471⟩,⟨⟨Z1127,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1127,Z1127⟩,⟨(R u46 Z2154 46),Z6232,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3352,Z7262,Z3352,Z3352⟩,(R (R (R Z4787 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u63 Z1569 63),(R Z5562 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2489,(R Z6646 u52 52),Z2489,Z2489⟩,⟨Z3651,(R (R Z7689 u24 24) u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u46 Z659 46),Z5029,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1764 u106 106),Z5730,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2706,(R Z6874 u68 68),Z2706,Z2706⟩,⟨Z3884,(R Z7813 u52 52),Z3884,Z3884⟩⟩,⟨⟨(R Z913 u84 84),Z5286,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1956,(R (R Z5992 u28 28) u68 68),Z1956,Z1956⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7064,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R u57 Z1239 57),Z5426,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z6348,Z2253,Z2253⟩,⟨Z3415,(R Z7358 u28 28),Z3415,Z3415⟩,(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4830 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1375,(R Z5460 u117 117),Z1375,Z1375⟩,⟨Z2336,(R Z6452 u24 24),Z2336,Z2336⟩,⟨Z3501,(R Z7517 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R Z4950 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1644,(R Z5615 u106 106),Z1644,Z1644⟩,⟨(R u121 Z2547 121),(R Z6756 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3760,(R Z7733 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z707 7),Z5208,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,(R (R Z5770 u106 106) u117 117),Z1831,Z1831⟩,⟨(R u63 Z2836 63),(R Z6899 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4197⟩,⟨⟨(R u87 Z1051 87),(R (R Z5330 u90 90) u106 106),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),(R Z7128 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5490 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6512 u24 24),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3563,(R Z7550 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R Z514 u12 12),Z4980,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5654 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z6821 u68 68),Z2608,Z2608⟩,⟨Z3823,(R Z7750 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5231 u117 117),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R Z1868 u68 68),(R (R Z5812 u107 107) u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u121 Z2955 121),Z6938,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4379⟩,⟨⟨Z1112,(R Z5366 u90 90),Z1112,Z1112⟩,⟨(R u57 Z2086 57),Z6148,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),(R Z7216 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4870 u12 12) u76 76) u107 107),Z270,Z270⟩,⟨(R u126 Z1535 126),Z5536,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2458 46),(R Z6566 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3616,(R Z7594 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z632,(R Z5008 u117 117),Z632,Z632⟩,⟨Z1735,(R Z5709 u106 106),Z1735,Z1735⟩,⟨Z2649,(R Z6848 u68 68),Z2649,Z2649⟩,⟨Z3860,Z7779,Z3860,Z3860⟩⟩,⟨⟨Z859,(R Z5269 u106 106),Z859,Z859⟩,⟨Z1925,(R Z5964 u68 68),Z1925,Z1925⟩,⟨(R u57 Z3022 57),(R Z6997 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4483⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5393 u90 90) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2198,(R Z6252 u24 24),Z2198,Z2198⟩,⟨Z3372,(R Z7309 u24 24),Z3372,Z3372⟩,(R (R (R Z4791 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4921 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1581 87),Z5570,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2499,Z6672,Z2499,Z2499⟩,⟨Z3668,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u46 Z667 46),(R Z5038 u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6883 u52 52) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z3983 u12 12) u76 76),(R Z7825 u52 52),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨Z917,Z5292,Z917,Z917⟩,⟨Z1963,(R Z6004 u68 68),Z1963,Z1963⟩,⟨Z3102,Z7075,Z3102,Z3102⟩,(R Z4603 u107 107)⟩,⟨⟨(R u121 Z1274 121),(R Z5434 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u12 12),(R Z6362 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3427,(R Z7400 u24 24),Z3427,Z3427⟩,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4816 u12 12) u76 76) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1282 u90 90),Z5443,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6404,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3445,(R Z7413 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z387,Z4929,Z387,Z387⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5590,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R Z6712 u52 52),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3696,(R Z7708 u24 24),Z3696,Z3696⟩⟩,⟨⟨Z683,(R Z5047 u117 117),Z683,Z683⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5754 u106 106) u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6888,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4027 u12 12) u76 76),(R Z7835 u52 52),(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨(R u87 Z961 87),Z5301,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1974 u110 110),(R Z6020 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3115,Z7088,Z3115,Z3115⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4836 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1388,(R Z5468 u106 106),Z1388,Z1388⟩,⟨(R Z2346 u110 110),Z6484,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3512,(R Z7523 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z450,Z4960,Z450,Z450⟩,⟨Z1652,Z5627,Z1652,Z1652⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6795 u24 24) u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R (R Z7739 u28 28) u52 52),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z719 7),(R Z5213 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1847,(R (R Z5779 u106 106) u117 117),Z1847,Z1847⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z6916,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,Z4231⟩,⟨⟨Z1082,(R (R Z5343 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u56 Z2044 56),Z6108,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3204 126),(R (R Z7135 u28 28) u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4741 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5511 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2407 63),(R Z6524 u24 24),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3572,(R Z7568 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z4989,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1700 65),(R Z5665 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2625,(R (R Z6835 u24 24) u68 68),Z2625,Z2625⟩,⟨Z3830,(R Z7759 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z5826,Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R Z6957 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4415⟩,⟨⟨Z1118,(R (R Z5377 u90 90) u106 106),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z7248 u28 28),Z3322,Z3322⟩,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4877 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1553,(R Z5544 u106 106),Z1553,Z1553⟩,⟨(R u46 Z2469 46),Z6592,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3635,Z7608,Z3635,Z3635⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5015 u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1750,(R Z5715 u106 106),Z1750,Z1750⟩,⟨Z2662,(R Z6859 u68 68),Z2662,Z2662⟩,⟨Z3866,(R Z7801 u52 52),Z3866,Z3866⟩⟩,⟨⟨(R u20 Z878 20),(R Z5275 u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u46 Z1935 46),(R Z5978 u68 68),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3033 57),Z7022,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4535⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5406 u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2242,Z6284,Z2242,Z2242⟩,⟨Z3382,Z7337,Z3382,Z3382⟩,(R (R (R Z4797 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4821 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5447,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2299 46),(R Z6412 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3469,(R Z7484 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z396 1),(R Z4933 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1633,Z5601,Z1633,Z1633⟩,⟨(R u57 Z2515 57),(R Z6725 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3722,(R Z7715 u24 24),Z3722,Z3722⟩⟩,⟨⟨Z692,(R Z5194 u90 90),Z692,Z692⟩,⟨Z1819,(R Z5761 u106 106),Z1819,Z1819⟩,⟨(R u126 Z2818 126),Z6892,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4079,(R Z7851 u52 52),Z4079,Z4079⟩⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R Z5317 u90 90) u106 106),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3119,(R Z7097 u28 28),Z3119,Z3119⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4841 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1392,(R Z5475 u107 107),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6498 u24 24),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3521,(R (R Z7529 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨(R Z464 u12 12),(R Z4969 u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1656,(R Z5634 u117 117),Z1656,Z1656⟩,⟨Z2592,(R Z6801 u68 68),Z2592,Z2592⟩,⟨Z3787,(R Z7743 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z725 7),Z5220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1855,(R Z5794 u107 107),Z1855,Z1855⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6924,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4259 u90 90)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5347 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2067,Z6124,Z2067,Z2067⟩,⟨(R u63 Z3231 63),Z7158,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4861 u12 12) u76 76) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1490,Z5516,Z1490,Z1490⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6532 u24 24),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3593,(R (R Z7586 u24 24) u52 52),Z3593,Z3593⟩⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨Z1712,(R Z5674 u107 107),Z1712,Z1712⟩,⟨(R Z2637 u52 52),(R (R Z6841 u28 28) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3837,(R (R Z7764 u28 28) u52 52),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z845 65),(R Z5249 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z5841,Z1902,Z1902⟩,⟨(R u121 Z2964 121),Z6976,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4447⟩,⟨⟨Z1124,(R (R Z5383 u90 90) u107 107),Z1124,Z1124⟩,⟨(R u46 Z2147 46),Z6212,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3337,(R Z7256 u28 28),Z3337,Z3337⟩,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u63 Z1563 63),Z5559,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2486,(R Z6624 u52 52),Z2486,Z2486⟩,⟨Z3645,Z7662,Z3645,Z3645⟩⟩,⟨⟨Z654,(R Z5021 u107 107),Z654,Z654⟩,⟨(R Z1760 u106 106),Z5726,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2694,(R Z6865 u68 68),Z2694,Z2694⟩,⟨Z3881,Z7808,Z3881,Z3881⟩⟩,⟨⟨Z909,(R Z5280 u107 107),Z909,Z909⟩,⟨Z1951,(R (R Z5986 u24 24) u68 68),Z1951,Z1951⟩,⟨(R u121 Z3059 121),(R Z7043 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4559 u106 106)⟩,⟨⟨(R u87 Z1210 87),(R Z5422 u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2247,(R Z6306 u24 24),Z2247,Z2247⟩,⟨Z3388,(R (R Z7343 u24 24) u28 28),Z3388,Z3388⟩,(R (R Z4802 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4827 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1368,(R Z5455 u107 107),Z1368,Z1368⟩,⟨(R Z2321 u61 61),(R Z6442 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3475,(R Z7514 u24 24),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z421 65),(R Z4945 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1639,(R Z5610 u106 106),Z1639,Z1639⟩,⟨(R u121 Z2535 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3735,(R Z7727 u24 24),Z3735,Z3735⟩⟩,⟨⟨(R Z702 u110 110),(R Z5200 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1825,(R Z5766 u106 106),Z1825,Z1825⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6896,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4115⟩,⟨⟨(R Z1044 u23 23),(R Z5321 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1992 7),(R Z6060 u24 24),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7121 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5484 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6506 u24 24),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3530,(R Z7544 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4973,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),(R Z5643 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6810 u68 68),Z2602,Z2602⟩,⟨Z3805,(R Z7747 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R Z783 u12 12),Z5227,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1865,(R Z5802 u107 107),Z1865,Z1865⟩,⟨(R u121 Z2952 121),Z6931,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4307 u90 90)⟩,⟨⟨Z1106,(R Z5355 u90 90),Z1106,Z1106⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6132 u28 28),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7204 u24 24),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R (R (R Z4768 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4866 u12 12) u76 76) u106 106),Z267,Z267⟩,⟨Z1498,(R Z5528 u117 117),Z1498,Z1498⟩,⟨Z2454,(R Z6552 u28 28),Z2454,Z2454⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z623,Z5005,Z623,Z623⟩,⟨Z1726,(R Z5683 u117 117),Z1726,Z1726⟩,⟨Z2646,(R (R Z6845 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3854,Z7772,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z853 65),Z5261,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5954 u68 68),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6993 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4475 u106 106)⟩,⟨⟨Z1128,(R (R Z5388 u90 90) u107 107),Z1128,Z1128⟩,⟨(R Z2160 u58 58),Z6240,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3353,Z7299,Z3353,Z3353⟩,(R (R (R Z4788 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4892 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u63 Z1572 63),Z5564,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2490,Z6652,Z2490,Z2490⟩,⟨Z3661,(R (R Z7690 u24 24) u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u46 Z661 46),(R Z5032 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6876 u52 52) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3885,Z7814,Z3885,Z3885⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5287,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z5994 u68 68),Z1957,Z1957⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7067,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4583 u106 106)⟩,⟨⟨(R u57 Z1242 57),Z5429,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6356,Z2254,Z2254⟩,⟨Z3422,(R Z7375 u52 52),Z3422,Z3422⟩,(R (R Z4806 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4831 u12 12) u76 76),Z35,Z35⟩,⟨Z1376,(R (R Z5464 u106 106) u107 107),Z1376,Z1376⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨Z3503,(R Z7518 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),Z4954,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1646,(R Z5617 u107 107),Z1646,Z1646⟩,⟨(R u121 Z2548 121),(R Z6764 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R Z7734 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z710 7),Z5209,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,(R Z5772 u106 106),Z1833,Z1833⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6900,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z4199⟩,⟨⟨Z1054,(R Z5333 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z6086,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),(R Z7129 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4851 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1447,Z5492,Z1447,Z1447⟩,⟨(R u46 Z2370 46),(R Z6514 u24 24),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3564,(R Z7555 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R Z515 u12 12),(R Z4981 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1692 65),Z5656,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,(R Z6823 u68 68),Z2610,Z2610⟩,⟨Z3826,(R Z7751 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5236,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R Z1869 u68 68),Z5817,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u121 Z2956 121),Z6939,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4383 u106 106)⟩,⟨⟨Z1113,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z6154,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7217 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R (R Z4871 u12 12) u76 76) u107 107),Z290,Z290⟩,⟨(R u126 Z1536 126),Z5537,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2461,(R Z6568 u28 28),Z2461,Z2461⟩,⟨Z3617,(R (R Z7595 u28 28) u52 52),Z3617,Z3617⟩⟩,⟨⟨Z635,Z5010,Z635,Z635⟩,⟨Z1738,(R Z5710 u106 106),Z1738,Z1738⟩,⟨Z2655,(R (R Z6854 u52 52) u68 68),Z2655,Z2655⟩,⟨Z3861,(R Z7789 u52 52),Z3861,Z3861⟩⟩,⟨⟨Z864,(R Z5270 u106 106),Z864,Z864⟩,⟨(R u46 Z1926 46),(R Z5966 u68 68),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7002,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4515 u106 106)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5395 u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2200,(R Z6256 u28 28),Z2200,Z2200⟩,⟨Z3373,Z7312,Z3373,Z3373⟩,(R (R (R Z4792 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4923,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u87 Z1584 87),(R Z5573 u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2500,Z6680,Z2500,Z2500⟩,⟨Z3670,(R (R Z7696 u24 24) u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u46 Z670 46),Z5040,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1788,(R Z5739 u117 117),Z1788,Z1788⟩,⟨Z2732,Z6884,Z2732,Z2732⟩,⟨(R (R Z3995 u12 12) u76 76),(R Z7828 u52 52),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨(R u20 Z921 20),Z5293,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1966,(R Z6008 u68 68),Z1966,Z1966⟩,⟨Z3105,Z7078,Z3105,Z3105⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u121 Z1276 121),Z5435,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u12 12),(R Z6364 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3428,Z7403,Z3428,Z3428⟩,(R (R Z4811 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27057 ok27057)
