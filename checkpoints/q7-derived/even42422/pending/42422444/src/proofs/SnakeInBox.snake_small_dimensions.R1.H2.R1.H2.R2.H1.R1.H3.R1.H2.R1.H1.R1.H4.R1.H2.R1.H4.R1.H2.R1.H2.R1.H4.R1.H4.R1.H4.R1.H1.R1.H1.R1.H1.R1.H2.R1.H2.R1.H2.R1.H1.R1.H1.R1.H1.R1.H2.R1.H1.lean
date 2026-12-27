import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 3422855203) (lf 8265096193911231774748) (lf 3422855203) (lf 3422855203)) (node (lf 14027399367) (lf 9150539933640156676168) (lf 14027399367) (lf 14027399367)) (node (lf 61030076604459) (lf 936849887495585812) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 15033491552) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1103478675661520916) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 101166211137574) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940553) (lf 1053967664244621323) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 918834384642424884) (lf 12550824099) (lf 12550824099)) (node (lf 66526426767385) (lf 1103512764146368586) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 909828291207708714) (lf 3326223) (lf 3326223))) (node (node (lf 120409073885339) (lf 954873077803057176) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 8412670160794827784246) (lf 12819325103) (lf 12819325103)) (node (lf 141302345375905) (lf 6051207673089068548108) (lf 141302345375905) (lf 141302345375905)) (lf 3350935))) (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 126455380754476) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291233317385788735498) (lf 8634031101774372962380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 87970997272598) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552868493) (lf 4295393291) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 136355146301546) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724066449) (lf 134703463268422) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 111061412544586) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 12482723864) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 116553870213172) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 7674521149379438624776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7674755358550294872112) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 1053962166686400536) (lf 88521223397517) (lf 88521223397517)) (node (lf 1859779) (lf 954865381221597242) (lf 1859779) (lf 1859779)) (node (lf 15369789635) (lf 7674584201973245181964) (lf 15369789635) (lf 15369789635)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 9328558104) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 116560447045686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182524299550794) (lf 8412724223781565628506) (lf 182524299550794) (lf 182524299550794)) (node (lf 7449747505) (lf 127555698081814) (lf 7449747505) (lf 7449747505))) (node (node (lf 385031) (lf 1035927979182309430) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 9150422824656682041388) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1103490771497566246) (lf 14295916691) (lf 14295916691)) (node (lf 2105569) (lf 7453277329477995986980) (lf 2105569) (lf 2105569))) (node (node (lf 954848892909928580) (lf 1008900880973791256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 1026932871938015284) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 828759097586614280) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 999913478834339920) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615939724) (lf 123155772080156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369576581) (lf 954873077803057216) (lf 15369576581) (lf 15369576581)) (node (lf 15638241445) (lf 101164465717260) (lf 15638241445) (lf 15638241445)) (lf 3227993))) (node (node (node (lf 581639) (lf 954848888546885643) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 14227767360) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1103486371437723656) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 828755800259641370) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 1008916277022687304) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8412670155297269645356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14161600663) (lf 1103496269726875696) (lf 14161600663) (lf 14161600663)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 918834384642424856) (lf 48929945346069) (lf 48929945346069)) (node (lf 855787295844155546) (lf 1053967664244621364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070927) (lf 5534689831825006821388) (lf 14967070927) (lf 14967070927)) (lf 3391797)) (node (node (lf 14966579355) (lf 8043600157037493141532) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 1053965465221333056) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008828350631) (lf 936836693356052500) (lf 127008828350631) (lf 127008828350631)) (lf 3440993)))) (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 9150566931048665137180) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 8634058121173113978952) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630361895557480490) (lf 7674737328758622568468) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 15704612970) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 128657088397396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535523156041) (lf 134705744871444) (lf 44535523156041) (lf 44535523156041)) (node (lf 1693419988264583256) (lf 909823892490108976) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7674638256168252833928) (lf 85765396856856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387172460461703204) (lf 1026920777309929524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 134706148212846) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7453376411968333201450) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 1117002666804314136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 860289795624386718) (lf 8412697182392592056374) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214564843680) (lf 6125012663782550487052) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506497))) (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 12482723892) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 9150593979034708475980) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676909) (lf 7453223278585886048278) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552966797) (lf 119852807651339) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 954857684640104492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 1103473179177041956) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1810621) (lf 114359947427920) (lf 1810621) (lf 1810621))) (node (node (lf 15944596496403) (lf 14227767320) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015642841239) (lf 126450682822708) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 891800696276959240) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 936845485422542896) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 1053965465221333016) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 8265042167208377647162) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 7453232280287582666764) (lf 15504007331) (lf 15504007331)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 116553869885451) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 136351656640566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432139) (lf 9150612004428334268512) (lf 14027432139) (lf 14027432139)) (node (lf 24696717360) (lf 909809594007109654) (lf 24696717360) (lf 24696717360))) (node (node (lf 1187979) (lf 981886979388424203) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 7527172396562072010796) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1103512761730449446) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 101166076330020) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747780) (lf 102258474123288) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638576050203) (lf 1008922871206674484) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 936849886690279432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 130857454469230) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 774704901304713244) (lf 2080595991) (lf 2080595991)) (node (lf 15369674885) (lf 1117002666804314176) (lf 15369674885) (lf 15369674885)) (node (lf 65428391780423) (lf 7674755338759085572108) (lf 65428391780423) (lf 65428391780423)) (lf 3440987))) (node (node (node (lf 1630343) (lf 1116978477548142603) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 15435874368) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 1103496267042521096) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 936849887898239002) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 981901273039798283) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 8265123224305089069100) (lf 97318457409680) (lf 97318457409680)) (node (lf 14094483606) (lf 16443572408) (lf 14094483606) (lf 14094483606)) (node (lf 3260681) (lf 127555698212902) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1053942375476805656) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 9150422830154240180278) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 8191210140627843104918) (lf 9150422815860589019164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106338197510) (lf 1117019159478976576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1044962122311188646) (lf 7453223277486374420500) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 11543150636) (lf 11476983971) (lf 11476983971)) (node (lf 15638012041) (lf 8634085142770878251080) (lf 15638012041) (lf 15638012041)) (node (lf 131407411962027) (lf 8781559987581718446100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 954857684640038923) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 126458467762266) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448841) (lf 134705744887830) (lf 5436448841) (lf 5436448841)) (node (lf 140754200461496) (lf 114361558630480) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1812127763) (lf 981870486713761816) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 900822184887795764) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 6272523563778688778248) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 1044946175633473578) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 981901273039798296) (lf 1286173) (lf 1286173)) (node (lf 21475369008) (lf 8634085132875273601078) (lf 21475369008) (lf 21475369008)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939)) (lf 3162439))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 14227767348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 9150566961834990714964) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960527) (lf 7674593214670058078230) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980775231620) (lf 125353654517812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 1053936877918650412) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 909817292534661156) (lf 1728595) (lf 1728595)) (node (lf 17248805055) (lf 828753601907441700) (lf 17248805055) (lf 17248805055))) (node (node (lf 46732801155093) (lf 15435874328) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530070) (lf 954873077803057204) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832853205) (lf 127554087354376) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 936857586492899398) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682645) (lf 1117021358502264856) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295867587) (lf 9150503897146556252218) (lf 14295867587) (lf 14295867587)) (node (lf 1876069) (lf 765688908372852748) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 123154631229464) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 116560715481146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771277) (lf 9150639028225121796196) (lf 14832771277) (lf 14832771277)) (node (lf 958515) (lf 765699907918315546) (lf 958515) (lf 958515))) (node (node (lf 1695889) (lf 1116994971498381370) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8412616112101741101100) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486623764) (lf 1103492970789290026) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293443) (lf 936838888352776228) (lf 3293443) (lf 3293443))) (node (node (lf 10256524826167014998022) (lf 116553870114840) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414164371814563866) (lf 1117009263874179124) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321435) (lf 1044943974328483848) (lf 15101321435) (lf 15101321435)) (node (lf 3391789) (lf 8191264200311683235902) (lf 3391789) (lf 3391789))) (node (node (lf 6375596055) (lf 85766202359836) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696379524) (lf 1008922871206674496) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 131407277777123) (lf 7453160227091591118868) (lf 131407277777123) (lf 131407277777123)) (lf 3162463))) (node (node (node (lf 9740205143286557491204) (lf 1138740) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6862972516324592599178) (lf 116561655005256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 7453376403172240179226) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 1053958868151468043) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 8412724198492798189612) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 134705745215550) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 909818390100131878) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1116994970222805016) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 7527172402059630149686) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818512) (lf 7010429357724455305228) (lf 193520556818512) (lf 193520556818512)) (lf 3391803)) (node (node (lf 1008894837821505680) (lf 1035913683047809052) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843527) (lf 8265060189303468556360) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915977) (lf 7674593213570546450452) (lf 136904835915977) (lf 136904835915977)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 828747003898052630) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000834017446539126980612) (lf 1026915279751708683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 128657893703776) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858317001) (lf 134705744920602) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105581) (lf 909835987118014534) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 1053928081825431576) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1035930175722176564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439131) (lf 7453151213295266594824) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490073) (lf 101166881636400) (lf 3490073) (lf 3490073))) (node (node (lf 156132597514252) (lf 1053958868151468056) (lf 156132597514252) (lf 156132597514252)) (node (lf 11880144581317376917571) (lf 9150611981338590085174) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 7181459523) (lf 909815095054909452) (lf 7181459523) (lf 7181459523)) (lf 3293511))) (node (node (node (lf 1089541) (lf 1105944) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 15435874356) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 9150593983432754987092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 7674638250666331865110) (lf 16040943791) (lf 16040943791))) (node (node (lf 647185) (lf 918834384642424843) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 8264961094718503436332) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 1103512761596231716) (lf 6107586579) (lf 6107586579)) (node (lf 17181687998) (lf 7674611236765148987428) (lf 17181687998) (lf 17181687998))) (node (node (lf 83418980732527781374738436) (lf 94562295316504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515702) (lf 1117002666804314164) (lf 1515702) (lf 1515702)) (node (lf 15101305037) (lf 828753600028393480) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 111063023157322) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 10469507100) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369609417) (lf 8634085135074296856634) (lf 15369609417) (lf 15369609417)) (node (lf 15638241507) (lf 792710506137124876) (lf 15638241507) (lf 15638241507)) (lf 3473749))) (node (node (node (lf 1351813) (lf 85765396856843) (lf 1351813) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 126456320278586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 1103472077786349576) (lf 14832738445) (lf 14832738445)) (node (lf 811091) (lf 87971265708058) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 125351036977163) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 8633995055385167888428) (lf 1450033) (lf 1450033)) (node (lf 14832803989) (lf 1103490772168654896) (lf 14832803989) (lf 14832803989)) (node (lf 3449251) (lf 7453277330577507614758) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 126450682724376) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 1026943867054456884) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321375) (lf 8781559980984648679432) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 1044949476047454278) (lf 3211569) (lf 3211569))) (node (node (lf 12819112095) (lf 1026906483658752028) (lf 12819112095) (lf 12819112095)) (node (lf 43435608825923) (lf 1026940568519524416) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407277777063) (lf 765699907515662356) (lf 131407277777063) (lf 131407277777063)) (lf 3318163))) (node (node (node (lf 900799099506311300) (lf 13690830859) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 128656283091016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 1103490769752735756) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 1044946174559731738) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 1117012563684425818) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8486529189186280128556) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 1103512763877933126) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 828759099868315690) (lf 3211535) (lf 3211535))) (node (node (lf 102815008792731) (lf 125351036977176) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 9150485880549023481910) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490641) (lf 666609716570521612) (lf 141302345490641) (lf 141302345490641)) (lf 3522875)) (node (node (lf 123156108116112) (lf 9150485866255372320796) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120453641) (lf 9150503904843137646664) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 7453277320681902964756) (lf 128108541542600) (lf 128108541542600)) (lf 3539307))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 15638012103) (lf 8265123239698251857992) (lf 15638012103) (lf 15638012103)) (node (lf 1630363545429098570) (lf 101165002588180) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 15033171979) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 119860995244116) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 134702523645972) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 909818394931970086) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 1117021359777448042) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 954863182198259764) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210304249880) (lf 134705745363024) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195157) (lf 101166478983210) (lf 3195157) (lf 3195157))) (node (node (lf 120407194820755) (lf 1008916274136809496) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 8634031089679745056822) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564942032) (lf 6272568601973985820684) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375425))) (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 128654404042796) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 9150539935839179931724) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726093) (lf 127554087469078) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293049477) (lf 9328656436) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 94562295382060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556881) (lf 111061412782154) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 999910178688843850) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 524312) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 119852807749684) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 720660611901636616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 909823887658270768) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638235) (lf 1117012562409111576) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 1035930175722225722) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 738667310608580620) (lf 15369789603) (lf 15369789603)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 100064886702104) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360931) (lf 119858981978166) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495239061920104460) (lf 9150593986731289870426) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 24696963152) (lf 7453340372176197894166) (lf 24696963152) (lf 24696963152))) (node (node (lf 385055) (lf 102258876825611) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 900814488306450476) (lf 11879702699) (lf 11879702699)) (node (lf 1794259) (lf 1103492970520854566) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 792723700276658212) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558702747794) (lf 1035922479140667416) (lf 116558702747794) (lf 116558702747794)) (node (lf 2031801) (lf 1053954470104891444) (lf 2031801) (lf 2031801)) (node (lf 8265136760400524181660) (lf 7453277314084833198088) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326247) (lf 127557308973136) (lf 3326247) (lf 3326247))) (node (node (lf 8117414155484147122316) (lf 125354795368476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369674957) (lf 981894675969933376) (lf 15369674957) (lf 15369674957)) (node (lf 15906676901) (lf 127555697999884) (lf 15906676901) (lf 15906676901)) (lf 3277145))) (node (node (node (lf 1122439) (lf 954848892238331932) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 14630469696) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 1103490769484300296) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7453250302382673575962) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 1026932871938015243) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 8486457131592242069548) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966907031) (lf 134705745100848) (lf 14966907031) (lf 14966907031)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 981884780365135896) (lf 48929945346057) (lf 48929945346057)) (node (lf 846779546229620890) (lf 1117018059967332404) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070879) (lf 5682263784414951669772) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 12819095703) (lf 9150404801462079504412) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 1117015860944044096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 87970863054868) (lf 131407143297191) (lf 131407143297191)) (lf 3490145)))) (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 8412724189696705167388) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 9150566955237920948296) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355938164155175485482) (lf 7674755343157132083220) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269899) (lf 16643981323) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465225) (lf 1103478675795738646) (lf 5436465225) (lf 5436465225)) (node (lf 206716307144792) (lf 127555161292848) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1204243) (lf 85766202163224) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 1035927976698888244) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 50033349713947) (lf 5460866824533992112136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 7674755355251759988778) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539944263818) (lf 1008918473160097816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 9150566945342316298294) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214430625952) (lf 6272586616372495335436) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3522881))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 524340) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 9150611993433217990732) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 7674584207470803320854) (lf 15906480301) (lf 15906480301))) (node (node (lf 6346382602072256233604) (lf 123154362794036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 981879282806980652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 1103478676735262756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153055660864929980) (lf 127557308776528) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 29139004465171) (lf 14630469656) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 128649974513716) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 909815094786473992) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473693) (lf 909831590682116158) (lf 3473693) (lf 3473693))) (node (node (lf 121506572230797) (lf 1117015860944044056) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 8412616119798322495546) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 7674593209172499939340) (lf 15772442819) (lf 15772442819)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 116557561364504) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 12482773050) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738507) (lf 9150621011627589025888) (lf 14832738507) (lf 14832738507)) (node (lf 974965) (lf 8191264178321450680342) (lf 974965) (lf 974965))) (node (node (lf 1187975) (lf 1026922976333217803) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 7822320301741961707564) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1103478677137915946) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 127555698196516) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 4295393304) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1026937269984591924) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576312652513787934) (lf 101164197281800) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3260715) (lf 7453376422963449479230) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 7822194192156302082076) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964864194) (lf 954875276826345536) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 61029808136231) (lf 909804096448970764) (lf 61029808136231) (lf 61029808136231)) (lf 3473755))) (node (node (node (lf 9739988966106397196292) (lf 1116978478823964700) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082649251) (lf 15704342592) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 134699301928968) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 999900282681540634) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1008922871206674439) (lf 3288473613) (lf 3288473613)) (node (lf 11879694480) (lf 8412697176895033917484) (lf 11879694480) (lf 11879694480)) (node (lf 14899789974) (lf 1103490773108179006) (lf 14899789974) (lf 14899789974)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 1116992771199516696) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 954863182198341686) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 6272559594774731063308) (lf 53332690018385) (lf 53332690018385)) (lf 3408183)) (node (node (lf 123705863954589) (lf 900805692213428252) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893181639) (lf 1117021358502264896) (lf 13893181639) (lf 13893181639)) (node (lf 1071983720075411622) (lf 7674584206371291693076) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 9150593976835685220424) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411765419) (lf 936830092259754004) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217805837) (lf 1008900883591462956) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 128657491050586) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223437) (lf 1103475377529241626) (lf 6510223437) (lf 6510223437)) (node (lf 136905574121656) (lf 12349341784) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10134659219) (lf 1008892084880637976) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 954865381221548084) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558295504352788506) (lf 6493884492663606050824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 127554758049834) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 1008922871206674456) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 8781343810401557757964) (lf 6778806339) (lf 6778806339)) (lf 3211591))) (node (node (node (lf 1597587) (lf 1105931) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 14630469684) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 8412724220483030745172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 6494019608349008805910) (lf 7449927727) (lf 7449927727))) (node (node (lf 139275) (lf 126453166161972) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1116987273641361452) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1103496268921569316) (lf 6107603027) (lf 6107603027)) (node (lf 16040845503) (lf 7453232293481722200100) (lf 16040845503) (lf 16040845503))) (node (node (lf 46732801187861) (lf 15704342552) (lf 46732801187861) (lf 46732801187861)) (node (lf 828762948696850582) (lf 981894675969933364) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853197) (lf 6272631650169745866760) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 108863999901766) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638221) (lf 94568469331996) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369609411) (lf 8265096210403906191418) (lf 15369609411) (lf 15369609411)) (node (lf 195720855199842) (lf 1044928581433901068) (lf 195720855199842) (lf 195720855199842)) (lf 3342673))) (node (node (node (lf 1155205) (lf 125351036649483) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (node (lf 15906513101) (lf 1103458883646619656) (lf 15906513101) (lf 15906513101)) (node (lf 974947) (lf 101165808435226) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 112155286831115) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 9150485875051465343020) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685304852) (lf 134705745051690) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))) (node (node (lf 10256632912558071889926) (lf 119852807651352) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1414162721943142426) (lf 1008926169741606964) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843423) (lf 7674755336560062316552) (lf 1843423) (lf 1843423)) (node (lf 3457325) (lf 1044946176975650878) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 900805692213329948) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964814980) (lf 1026937269984591936) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 128108608643271) (lf 720660612706942996) (lf 128108608643271) (lf 128108608643271)) (lf 3211615))) (node (node (node (lf 9740205143287027277830) (lf 12214255627) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633859947400709554314) (lf 119860189937736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 666609718516678668) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 7674755346455666966554) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 1008926169741606923) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 8486511174787770613804) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 1103496271203270726) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 8191264187117543702566) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 109955995140120) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 7822320307239519846454) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556769360) (lf 7305577262904345001996) (lf 193520556769360) (lf 193520556769360)) (lf 3440955)) (node (node (lf 123156108132508) (lf 1116978477548437532) (lf 123156108132508) (lf 123156108132508)) (node (lf 8486430125394151096454) (lf 8412634141893413404744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 6494019607249497178132) (lf 136904835899593) (lf 136904835899593)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 119858310889516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 9150620998433449492552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 7453178242589612261398) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81000834017453136196747268) (lf 1035922481624170540) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 96767761621040) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105565) (lf 936857584882286662) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 1116978477548142616) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1116994970222805044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 7674512142180183867400) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 127555698294832) (lf 3162395) (lf 3162395))) (node (node (lf 1279038238836817932) (lf 1117009263874179096) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630403) (lf 8634112154473037873206) (lf 1630403) (lf 1630403)) (node (lf 7181459491) (lf 936836692819181580) (lf 7181459491) (lf 7181459491)) (lf 3342663))) (node (node (node (lf 872488965) (lf 1138712) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 15704342580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 8486529211176512684116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 909828289865531414) (lf 16040911055) (lf 16040911055))) (node (node (lf 253963) (lf 954863182198259723) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 1103478676869480486) (lf 1745107) (lf 1745107)) (node (lf 140753462083774) (lf 765702102512386084) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 117108525670547) (lf 900814488306286616) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 954875276826345524) (lf 16644513974) (lf 16644513974)) (node (lf 15101304989) (lf 7453232278088559411208) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 999910180299456586) (lf 3211559) (lf 3211559))) (node (node (lf 6936696433977169445004) (lf 109961632350236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13758963845) (lf 9150593969139103825978) (lf 13758963845) (lf 13758963845)) (node (lf 128108474425509) (lf 1044931879968833548) (lf 128108474425509) (lf 128108474425509)) (lf 3490133))) (node (node (node (lf 73735) (lf 85771235524636) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 136351925076026) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 1103473177297993736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 7453223280784909303834) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 136348770959424) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 9150503889449974857772) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364884) (lf 909823889604427824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3482023) (lf 7674638259462424887334) (lf 3482023) (lf 3482023))) (node (node (lf 12282224791) (lf 128649974415384) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 1035951066443415604) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070927) (lf 936823495189987336) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 127556637098054) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 1035913683047710748) (lf 14966595743) (lf 14966595743)) (node (lf 56629748359235) (lf 1035947767908483136) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608413863) (lf 101165808386068) (lf 128108608413863) (lf 128108608413863)) (lf 3342687))) (node (node (node (lf 109960357789828) (lf 14228185172) (lf 109960357789828) (lf 109960357789828)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 936825696159399948) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 792723705108496420) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 1026943867054456843) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 9150638997438796218412) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769417) (lf 936859781019861066) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7453277332776530870314) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 128649974513688) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309487) (lf 7822338321638029361206) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025113761) (lf 8191020978444014092300) (lf 123710025113761) (lf 123710025113761)) (lf 3244351)) (node (node (lf 1335331) (lf 8412634117704157593628) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 8043735289215570313288) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093896) (lf 7674638249566820237332) (lf 136355080093896) (lf 136355080093896)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 8486457122796149047324) (lf 3422871587) (lf 3422871587)) (node (lf 13490512009) (lf 8412697192288196706376) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545429098538) (lf 7453340371076686266388) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 15435874315) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 123159530176596) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 1103492969312894996) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 936839992696242214) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027071633) (lf 10469212184) (lf 14027071633) (lf 14027071633)) (node (lf 837769598262853778) (lf 981884780365135924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691900407449987383320) (lf 16443572312) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227925) (lf 127555698245674) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 1026930672914726936) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 9150539923744552026166) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714698912) (lf 6493929530858903093260) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408193))) (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 136350985551916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509478091) (lf 9150566957436944203852) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 6272631657866327261206) (lf 15906726061) (lf 15906726061))) (node (node (lf 112710479093893) (lf 116553870114827) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 900814488306352172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322191048) (lf 114359947665488) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941725) (lf 127556906123338) (lf 1941725) (lf 1941725))) (node (node (lf 7748434236364146507923) (lf 13422362648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 123151745286196) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867210) (lf 7453178234893030866952) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375389) (lf 8191264192615101841456) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682651) (lf 1026943867054456856) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 1116994970222854202) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 1044925282898968588) (lf 15772475619) (lf 15772475619)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 102258473893899) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (node (lf 182524098199564) (lf 9150612001129799385178) (lf 182524098199564) (lf 182524098199564)) (node (lf 24696963120) (lf 7453376400973216923670) (lf 24696963120) (lf 24696963120))) (node (node (lf 647199) (lf 900822189384204346) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 954857684640202796) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 1103496269055787046) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 1044931881579446308) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 1053936877918584856) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 1117004865827602484) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 891813890416492552) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 15570763864) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615890572) (lf 128653330300956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295867525) (lf 1008916274136809536) (lf 14295867525) (lf 14295867525)) (node (lf 9003074085041039229092) (lf 7453340366678639755276) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359067))) (node (node (node (lf 1237127) (lf 981870486713761803) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 15033172032) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 909801899371872264) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7453277323980437848090) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 1053954470104891403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879694508) (lf 8634031084182186917932) (lf 11879694508) (lf 11879694508)) (node (lf 14899888326) (lf 1103512762401538096) (lf 14899888326) (lf 14899888326)) (node (lf 3211529) (lf 101166210547750) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 1008906378532012056) (lf 48929945329673) (lf 48929945329673)) (node (lf 855786745484361882) (lf 1117021358502264884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 720657313635139596) (lf 1827023) (lf 1827023)) (lf 3473717)) (node (node (lf 14966579351) (lf 8264979100320919928860) (lf 14966579351) (lf 14966579351)) (node (lf 12027736542807803314182) (lf 1035953265466703936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071984270166999238) (lf 6272631656766815633428) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3539315) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 9150593952646429409308) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 8412724213885960978504) (lf 15638077641) (lf 15638077641)) (node (lf 131407546245291) (lf 909808494495481876) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1400971) (lf 918828887084204043) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 123159932829786) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 134702523662358) (lf 6510223439) (lf 6510223439)) (node (lf 141303956185273) (lf 104465953980478) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 900805692213133336) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1053942375476805684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558297154224275530) (lf 720652915320127496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 909820589123387434) (lf 3227927) (lf 3227927))) (node (node (lf 8043618171440365453450) (lf 1026932871938015256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 21475369022) (lf 8412724203990356328502) (lf 21475369022) (lf 21475369022)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 13422362676) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 8265123246295321624660) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 828753600967917590) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 123154631229492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1008900880973856812) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 134702523777060) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248936159) (lf 15570567256) (lf 17248936159) (lf 17248936159))) (node (node (lf 29139004497941) (lf 15033171992) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 136347495432244) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 936836692550746120) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 127556101013566) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 1053967664244621336) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295834819) (lf 8486403096093294919738) (lf 14295834819) (lf 14295834819)) (node (lf 15772442787) (lf 828755799320117260) (lf 15772442787) (lf 15772442787)) (lf 3490125))) (node (node (node (lf 1122437) (lf 119852807421963) (lf 1122437) (lf 1122437)) (node (lf 1035927981061849222) (lf 109963645616186) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980237) (lf 9150639026026098540640) (lf 13758980237) (lf 13758980237)) (node (lf 958563) (lf 8781559988681230073878) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 1035930178205564986) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 8043681230626878980140) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1103490771766001706) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 7453340379872779288612) (lf 3252619) (lf 3252619))) (node (node (lf 30238650343447) (lf 109955995041816) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814629418) (lf 1035944469373550644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312102422429726) (lf 127555697967112) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3309867) (lf 7674755366246876266558) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 8486276978811053899804) (lf 6375596059) (lf 6375596059)) (node (lf 954875284611940484) (lf 1117004865827602496) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 65427854647335) (lf 8781559983183671934988) (lf 65427854647335) (lf 65427854647335)) (lf 3490139))) (node (node (node (lf 79791760533807327459983364) (lf 11543085067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 16643981376) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 1103503963624030216) (lf 6375989319) (lf 6375989319)) (node (lf 134155586912434) (lf 127555698114586) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 5435957261) (lf 1008922871206674443) (lf 5435957261) (lf 5435957261)) (node (lf 11879678096) (lf 8486484153190006341676) (lf 11879678096) (lf 11879678096)) (node (lf 122059885166742) (lf 909831586185822270) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326217) (lf 7453340380972290916390) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 102258876825624) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916332482716) (lf 1026920777310011446) (lf 103916332482716) (lf 103916332482716)) (node (lf 1585320401457315920) (lf 6493920523659648335884) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522871)) (node (node (lf 123705863938193) (lf 954848888547180572) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503794375) (lf 7822338331533634011208) (lf 15503794375) (lf 15503794375)) (node (lf 136904835916005) (lf 828753600833699860) (lf 136904835916005) (lf 136904835916005)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 11543248940) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747592) (lf 8486529204579442917448) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 129207851638955) (lf 1044949472692011028) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 1008900880973791243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 136354072559706) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 909811794976522266) (lf 6510223433) (lf 6510223433)) (node (lf 3113076) (lf 15570763936) (lf 3113076) (lf 3113076))) (node (node (lf 10403094675) (lf 1026906483658555416) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 981886979388424244) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 7453115184498247565320) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408153) (lf 909828291610361904) (lf 3408153) (lf 3408153))) (node (node (lf 1279038238836817932) (lf 1026937269984591896) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 8486529194683838267446) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 765699906978791436) (lf 7181492323) (lf 7181492323)) (lf 3227975))) (node (node (node (lf 1597603) (lf 85763786211339) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 15033172020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 8486511196778003169364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943847) (lf 7453250300183650320406) (lf 16040943847) (lf 16040943847))) (node (node (lf 253969) (lf 136347495333899) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 7822239236948668891180) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 134701180977188) (lf 5704933443) (lf 5704933443)) (node (lf 17181819102) (lf 7674593222366639472676) (lf 17181819102) (lf 17181819102))) (node (node (lf 46732801122309) (lf 16643981336) (lf 46732801122309) (lf 46732801122309)) (node (lf 855785096552431766) (lf 1008916274136809524) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853149) (lf 6493992579054663139336) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 127556637884486) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682637) (lf 10469408796) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369674947) (lf 9150539925943575281722) (lf 15369674947) (lf 15369674947)) (node (lf 1603345245797105700) (lf 828759097855049740) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 128652189450264) (lf 11074183301) (lf 11074183301)) (node (lf 58826892337187) (lf 123157785346106) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027432077) (lf 1103463281693196296) (lf 14027432077) (lf 14027432077)) (node (lf 974931) (lf 909815095994433562) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 116553870213131) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 7822338316140471222316) (lf 16040583343) (lf 16040583343)) (node (lf 1531287650886656020) (lf 134702523875376) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3350935) (lf 7453250308979743342630) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856673923078) (lf 123151745187864) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911276715) (lf 1035947767908483124) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 909801897425715208) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 8781560010671462629438) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 981870486713958428) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276964864132) (lf 1053958868151468096) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 128108608643239) (lf 7453178241490100633620) (lf 128108608643239) (lf 128108608643239)) (lf 3244383))) (node (node (node (lf 79174032212100) (lf 524299) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695816810634) (lf 123158724870216) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 1103463281961631756) (lf 14027448519) (lf 14027448519)) (node (lf 958517) (lf 909811793030365210) (lf 958517) (lf 958517))) (node (node (lf 9731940489) (lf 1026940568519524363) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 8634085127377715462188) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865737) (lf 1103503967784779846) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 936839987864404006) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 116553870213144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 8265042165009354391606) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025212113) (lf 7453151215494289850380) (lf 123710025212113) (lf 123710025212113)) (lf 3473723)) (node (node (lf 1008894837821505680) (lf 8043681221830785957916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1646665) (lf 8486421118188385828936) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 7453250299084138692628) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 9150639012831959007304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 101165808402454) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293082253) (lf 1053936877918584843) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 136354743648356) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 12349341813) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 108862389289030) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 11543085080) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 109955995140148) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066955) (lf 720658412878348296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 7453340386469849055280) (lf 3195163) (lf 3195163))) (node (node (lf 156132597465100) (lf 1008926169741606936) (lf 156132597465100) (lf 156132597465100)) (node (lf 1663171) (lf 900822184887844922) (lf 1663171) (lf 1663171)) (node (lf 15504023779) (lf 87970326183948) (lf 15504023779) (lf 15504023779)) (lf 3408201))) (node (node (node (lf 1409359877) (lf 94567060045848) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 16643981364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 936849887629803542) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 981884780365135883) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 101166210785318) (lf 14698586323) (lf 14698586323)) (node (lf 15973728446) (lf 1044928583044513828) (lf 15973728446) (lf 15973728446))) (node (node (lf 117108525670533) (lf 954857684640038936) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 981896874993221684) (lf 16644513974) (lf 16644513974)) (node (lf 14832804045) (lf 6494019600652427411464) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 127556906319946) (lf 3227943) (lf 3227943))) (node (node (lf 8117288054694580748428) (lf 116558702215196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369674953) (lf 9150639005135377612858) (lf 15369674953) (lf 15369674953)) (node (lf 15369789605) (lf 909828289194442764) (lf 15369789605) (lf 15369789605)) (lf 3539285))) (node (node (node (lf 188423) (lf 819740897712504843) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 13422362688) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1103478674856214536) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 1008916274136809479) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 8043735273822407524396) (lf 4362477613) (lf 4362477613)) (node (lf 14967005383) (lf 1103492971191943216) (lf 14967005383) (lf 14967005383)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 136347495333912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221098) (lf 1053965465221333044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1827035) (lf 1044949471886704648) (lf 1827035) (lf 1827035)) (node (lf 3309873) (lf 936859779073704010) (lf 3309873) (lf 3309873))) (node (node (lf 10671579287) (lf 1116978477548339228) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 1117012562409111616) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 855771900063236116) (lf 131407143526599) (lf 131407143526599)) (lf 3375457))) (node (node (node (lf 109960827576454) (lf 14227767307) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941055131685) (lf 116561923440716) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 134705744805900) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 909817295420342308) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 1053965465221333003) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 837769590141796404) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 1103496271471706186) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 792726998811541546) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 136347495432216) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 9150503894947532996662) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490593) (lf 1044916486805815308) (lf 141302345490593) (lf 141302345490593)) (lf 3277119)) (node (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 8265096218100487585864) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080077512) (lf 792714904183635988) (lf 136355080077512) (lf 136355080077512)) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 9150539909450900865052) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 8486484168583169130568) (lf 128107132035271) (lf 128107132035271)) (node (lf 1630363545428901930) (lf 7453376399873705295892) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 15436177510) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 125358553464916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 936830094205911060) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 909820593955225642) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14027202705) (lf 774704900767711256) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 1008906378532012084) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 134705745477726) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 7453340383171314171946) (lf 3277077) (lf 3277077))) (node (node (lf 6862900449933387776138) (lf 1053952271081603096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292319) (lf 8265123229802647207990) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564941984) (lf 7453160222693544607756) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440961))) (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 12214255668) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 8634085144969901506636) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 6493992586751244533782) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835717) (lf 116557561364532) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 918828887084269612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8265082710607389065360) (lf 16443572384) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941693) (lf 1071967772726902858) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 13690830872) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 125351036977204) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867162) (lf 101165808287752) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391773) (lf 8781560002974881234992) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 1035951066443415576) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 7822320309438543102010) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 109960491499544) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 126456051843126) (lf 127005875364007) (lf 127005875364007)) (node (lf 182524299550732) (lf 8486529217773582450784) (lf 182524299550732) (lf 182524299550732)) (node (lf 202317522141232) (lf 7674755344256643710998) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 81605370723245044590002182) (lf 954865381221548043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1116987273641459756) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 134705745018918) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 909828290805055524) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 1116987273641295896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115739) (lf 981901273039798324) (lf 34638576115739) (lf 34638576115739)) (node (lf 1576312652513886286) (lf 909828288926007304) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3195179) (lf 127558248497246) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 15369609349) (lf 1026930672914726976) (lf 15369609349) (lf 15369609349)) (node (lf 1892455) (lf 7453376395475658784780) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 1368199) (lf 1053928081825431563) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 15301640256) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 1103492968507588616) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 909828290133966874) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 1117004867103031372) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 9150539918246993887276) (lf 97318457409680) (lf 97318457409680)) (node (lf 14899888278) (lf 111063023394890) (lf 14899888278) (lf 14899888278)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913))) (node (node (lf 1261056275853262868) (lf 1026920777309929496) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12685107373) (lf 7822257256844736544822) (lf 12685107373) (lf 12685107373)) (node (lf 1826975) (lf 6051198665889813790732) (lf 1826975) (lf 1826975)) (lf 3522869)) (node (node (lf 14966841503) (lf 8486340029205837201436) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106405347334) (lf 1117018059967332416) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071984270166999206) (lf 6493992585651732906004) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375461)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 9150611967044938924060) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 8486511190180933402696) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962059) (lf 8191264177221939052564) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1663115) (lf 954857684640038919) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 125358956118106) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 1103492969447112726) (lf 53331750395977) (lf 53331750395977)) (node (lf 140754200461544) (lf 111063023747146) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1812111379) (lf 954848888546885656) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 102258876825652) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224275482) (lf 6051162634893771505672) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 8191264189316566958122) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 1117004865827602456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 8486511180285328752694) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (lf 3457347))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 13690830900) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314800843) (lf 8412697198885266473044) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960551) (lf 7453232285785140805654) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046280383705464964) (lf 125351036878859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1035922479140732972) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229187940496) (lf 1103490771363348516) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248936127) (lf 130857454272622) (lf 17248936127) (lf 17248936127))) (node (node (lf 46731190542357) (lf 15301640216) (lf 46731190542357) (lf 46731190542357)) (node (lf 855785096552530086) (lf 918844280247222324) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305051) (lf 87970057748488) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 909835988728627270) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 1117018059967332376) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369576643) (lf 9150485882748046737466) (lf 15369576643) (lf 15369576643)) (node (lf 8634112179769926238370) (lf 7453250294686092181516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 119856096296984) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 112162668904506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849485) (lf 9150621013826612281444) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 127553415872534) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 1053944576715079738) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8265042159511796252716) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650886656082) (lf 909820591069544490) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3260675) (lf 7453376408669798318116) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 112155286732824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814629402) (lf 1053958868151468084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321435) (lf 7453340364479616499720) (lf 15101321435) (lf 15101321435)) (node (lf 3326251) (lf 909831584239665214) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878649868420) (lf 981901273039798336) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 13208400242012121219110) (lf 720658413683654676) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539291))) (node (node (node (lf 9740205138888510980100) (lf 425995) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 112163608428616) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 134705744773128) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 7453340374375221149722) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 1026937269984591883) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 9150566939844758159404) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 1103492972131467326) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 7674755353052736733222) (lf 3178765) (lf 3178765))) (node (node (lf 32437673615379) (lf 1053944574500093976) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564735) (lf 1116992771199598646) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 828743704692031500) (lf 193520556818520) (lf 193520556818520)) (lf 3359035)) (node (node (lf 88521290514576) (lf 1026906483658850332) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503777987) (lf 8043699260418551283784) (lf 15503777987) (lf 15503777987)) (node (lf 128108608659657) (lf 7453232284685629177876) (lf 128108608659657) (lf 128108608659657)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8634103157169387765832) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 8781587009179482718228) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000833945388945089052676) (lf 1008900883859898412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 125359358771296) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 1103492969715548186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105589) (lf 909831589071503422) (lf 2105589) (lf 2105589))) (node (node (lf 12013707411) (lf 1035913683047514136) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 1008908577555300404) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350171) (lf 720657313366704136) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424537) (lf 936849889374634032) (lf 3424537) (lf 3424537))) (node (node (lf 156132597514260) (lf 1035944469373550616) (lf 156132597514260) (lf 156132597514260)) (node (lf 5570617411) (lf 8634103147273783115830) (lf 5570617411) (lf 5570617411)) (node (lf 6913024067) (lf 101165808320524) (lf 6913024067) (lf 6913024067)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 85771235328024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 15301640244) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478226456714) (lf 8634085149367948017748) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943823) (lf 7453277321781414592534) (lf 16040943823) (lf 16040943823))) (node (node (lf 385041) (lf 136348770959412) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 8043600165833586163756) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 134705745002532) (lf 6107586627) (lf 6107586627)) (node (lf 17181819070) (lf 7453250307880231714852) (lf 17181819070) (lf 17181819070))) (node (node (lf 83417800140907063963435012) (lf 94561490010136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855784546461073558) (lf 1026930672914726964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 7453223270889304653832) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 936859785516154954) (lf 3309861) (lf 3309861))) (node (node (lf 103914386137229) (lf 102265050841116) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295867593) (lf 9150566947541339553850) (lf 14295867593) (lf 14295867593)) (node (lf 195720855199780) (lf 7453277316283856453644) (lf 195720855199780) (lf 195720855199780)) (lf 3424597))) (node (node (node (lf 1220741) (lf 10469212171) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 134700912934920) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 936836693758705690) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 119852807749643) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 8486421102795223040044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916693) (lf 1103486374122078256) (lf 14295916693) (lf 14295916693)) (node (lf 3416479) (lf 828759099599880230) (lf 3416479) (lf 3416479))) (node (node (lf 10256632915856606773254) (lf 125351036878872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 1117012562409111604) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 8191264170624869285896) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 8781560015069509140550) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 1008892084880834588) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 1117009263874179136) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 747685509006147604) (lf 131407277777095) (lf 131407277777095)) (lf 3277151))) (node (node (node (lf 900799099506311300) (lf 13422911560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 125357748158536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 1103478675124649996) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 8191264180520473935898) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 1053962166686400523) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 9150593961442522431532) (lf 3557187603) (lf 3557187603)) (node (lf 48933972287513) (lf 134705745281094) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 127554489614374) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 119852807749656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148511) (lf 8633977046484216512566) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025212065) (lf 7674512144379207122956) (lf 123710025212065) (lf 123710025212065)) (lf 3506491)) (node (node (lf 123156108132496) (lf 8265042150715703230492) (lf 123156108132496) (lf 123156108132496)) (node (lf 48933703852103) (lf 8633995070778330677320) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093924) (lf 7674611227969055965204) (lf 136355080093924) (lf 136355080093924)) (lf 3506539)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 125355869110316) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385855918090) (lf 8265096220299510841420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 909815095725998102) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 136354877866086) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 16443179168) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 936859783905542218) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 426008) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 112155286831156) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 7453160220494521352200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7453376415266868084784) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 1026940568519524376) (lf 88521223397525) (lf 88521223397525)) (node (lf 1728707) (lf 918836583665762362) (lf 1728707) (lf 1728707)) (node (lf 15772459235) (lf 7453223273088327909388) (lf 15772459235) (lf 15772459235)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 94560952975371) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 109963377180726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 9150639019429028773972) (lf 44535388921869) (lf 44535388921869)) (node (lf 1076488969238724782) (lf 999900282413105174) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647179) (lf 1008906378532012043) (lf 647179) (lf 647179)) (node (lf 7449468967) (lf 8486340038001930223660) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 134702523793446) (lf 14295916739) (lf 14295916739)) (node (lf 2105593) (lf 828759099465662500) (lf 2105593) (lf 2105593))) (node (node (lf 85771907383428) (lf 981879282806915096) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513974) (lf 1008918473160097844) (lf 16644513974) (lf 16644513974)) (node (lf 14832803997) (lf 7453250292487068925960) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 114361558040656) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615939732) (lf 119857237147676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295834757) (lf 918844280247222336) (lf 14295834757) (lf 14295834757)) (node (lf 15906709733) (lf 936849886958714892) (lf 15906709733) (lf 15906709733)) (lf 3178841))) (node (node (node (lf 319495) (lf 837755296490422283) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 13690830912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 134702523547656) (lf 5436465227) (lf 5436465227)) (node (lf 13651122103079349665842) (lf 7453232287984164061210) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433759) (lf 1008916274136809483) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 8265096202707324796972) (lf 4362477585) (lf 4362477585)) (node (lf 14967005335) (lf 936845487368699952) (lf 14967005335) (lf 14967005335)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 900819985864507416) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844221082) (lf 1117015860944044084) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070879) (lf 127552476348424) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 127557308186704) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 6863008536317934354460) (lf 12819095707) (lf 12819095707)) (node (lf 56630151012419) (lf 1026943867054456896) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143526567) (lf 909815095591780372) (lf 131407143526567) (lf 131407143526567)) (lf 3408225))) (node (node (node (lf 1138699) (lf 14630469643) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 123158993305676) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1103472078591655956) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 936838893184614436) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 1117015862219309152) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 900819985864507444) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 134705745313866) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 1044931881982099498) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 918844280247222296) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 8265096208204882935862) (lf 12819325111) (lf 12819325111)) (node (lf 123709890896033) (lf 8781316788803793485836) (lf 123709890896033) (lf 123709890896033)) (lf 3309887)) (node (node (lf 2885984291) (lf 8043735265026314502172) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142154248) (lf 8412670170690432434248) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1925227) (lf 909828289731313684) (lf 1925227) (lf 1925227)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p34196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c21b50d780b6031c37b881f0dc601bc00390068877023c21d50d580ce0b1407250d381c60b9a868c315202d433e18a903ca19b00ec04c50cb81a20baa864d0690e91431e22f805b072a0fe41f150c3a186031a862c05b07f20f9a806d00d018d430e37d906900dd430614a90368e031c0406350bf819a037c17350bd8c02108285dc31104911b3602d86cca1731bdc0635007a00e08f23a0c23b0e821f643888156a11702548458740a097016c01f806aa05f40bc371501780b6412c3ec8741047600540039016a097016c375871120954106820823e8efb1fec3be50b7819a42d606f82eaa16709ec17150b1852a0bb2857c111039202141a4831502e64264821871ea15b1f643a65029811a40a2855c20b054d42a608990708f371e043cd50a78efe1f643915039a072031a852c051051e428e105822ca1431be406350238692031c8118172a13f42041c8509d80b603a404a806d213741a437950998222053a12cc34904b1425e0428258a12b0b1c1514771904e1dc2849c7fb0e95424612d908f812a42363a6908b8fb21bd2844c0e705d5421e07c829505c5421616282eaa107022407c829520b9420640a8786a0ff1a1c412c6951026209c41246898cde12cc27c8688a0fb096c80dd01b0e911f1e41387c68edf410c3a446e18dc21dba40ac81710291bfe37f80c68f6b209c3da507b8cea0bcc18547578e8a1d5c17050798406416682c9004a0ef0bcc184507581ee400a839c47901c91b5607a86d4a0cb19d4832507180ca078c192815ca0df03f40f7506585e64192810c0c720421d1a836c81f0e8901d607a8074a0d7203c39e5069901e1b9a830c05f20c1419e02e8150a07b017481e506586123fb41a7506390621dba7f7c67506123fbc3434fc580923f12830c03d00d5417e41086f09efb197c34a8f7d100d403e37b8745018e05c412f47e78cbe403c3f3505d80a202aa82dc08500be080c827905984b61cec82bc8210e8d4106820873ca0ab017c82750398dee207c37746d58112011c05546d38f36031c36a87008d8f1ce43a086c70da61b8c3cc9038a0a71bec06346cd818e1bdc37d86c70d9a1b8c3ca9039a07201ba828c80f0f29413e101823ca09b0e541f4504b80d600140a7504980963e9a823c04900e94116047847301c940fe81f80c6a087203c3865041901e1bea81fc6fd1f82053a81ec0c70df640ee366870d02ad1d76369875ca07300241f1503780a208b2801c089035a400a384c81f0e11407e02e901ea06b1fec3905013a0261ce2819c1c9029d40c61688332a05f1b1c3848150a05b207c39c471d90421c72815c08d059a40a610582788f23207c3c85027818e1bec366879507c1409606390238e3a408641086f8a01b403437f418b8116062a80fc111203b031c37d901b8d9a1c340a8501982260572387c70f0ff61cfa80bc14f00d640563849013903e1b8a808c8210e05403e4188806846f023411b4fb5811e3ed2806c23b20171b4c3a05009808e01d2803c741018e1b4c37f4237859a09d2117c22f004608da0c7c08b031d4016101823a831f046c0c75003809e02aa03dc06300f5400603382d10412092a400c6450db71b6c4004fff858e3e627fec025006a08b27c7c04d1f1d208e41186949ff703f403a4ff98116063a3b6c3d709d11b7e36f876c9fdb3fb43b746918cf61a427fbc213042a19b236ec6770be21a3a344c4d10f761a2436e881a9feb19f43424ff382da065a7f8c545092a15b27f7c8130ec3209c3b047638d2a15c43b188248f07083c01b46e18dc21e0c1c6476990621da23b1c8270fbd1b663b1838d0db21e1a7f6c8310ebd3fae1858fb78d2a3edc3b14fe9871a3f9e3c286d78dae209434a48099012197a7f2c7290f6f205c3db47c58f8a20c43924fe3824219b238cc6dd0e313f8641887c490231f1441888109fbf0d7c1b0830104e53f763948fdb902e1d8a7ecc031006616ba7ebc219059e09ca7eac2cd04e13f4e1658272895f205440b87e0894b129406884ae9fa3008401983cc9f9f138c26e81249f9b018c07f80749f2b0e8c7ca4fcb811e11ec1d1843a9f93044c09f4757903e1d5a7e3c36706c535461fb8d509f8b018c07e807680030024002800108c20fdc1f081511f871e5c7e0c7fb0e1d3efe1f98fbd8ba619b206ec0d701ba00da7ddc6710b6e3ee634a87eb1f6f205c414420f841a083c3364fb588fa10ea7d9c0fd1f63075c0f74faf890a03927d6c66709cd3eae07e87d180c601d20fcc81f0fa10506089814083e707e406681f29f532b1c1b38ba49f4f018c20980789f4b19dc3484fa38af63e8623b84ac9f3f0bac06f81f49f3b018c20880789f37040c1744f9982060baa7cbc4970f22207c3d74f95811e11ec21945798b0215fc35545758af215d43554f9383b607ba7c6c08f073a3e327c8c47500d210041cd83f29f1f018c080840f00ed3e36224847308653e2e34a838b104a209c3c24f898cfe13fc3444f878a820dac3554f858a821aaa7c1c4191f0314347bfc6950f8a3df641888228c1b18347bdc2cf04e93de610882709eef10643034f758cde1a1c2da88130fd3209c3f44f73850a3dc634a8753100620aa7b7c4190a253db609181889ed719bc33f86889ed312fc26080369ecf0b743244f6584220b2c1284f6385ba0a12342c66f0d093d8624884951851) (ReplayFast.packedGroup 6 0xacc03281cb0692097c3a48747101e208439e86f92262377c089815d03ca34ac07780c7209e171c75190fb08da3a7c7c88e98a2630acc04282030692097c3a388210df21d24407873d0dce1b2c0e5805f021e34ac077803d018e413c00d806f08ba171c1c983db07ea0fcc74c512980ea05448989128a26703bc83051318406075c159806502ba00c401080330216044c8958d251baa03bc01e91310406017c04281d31cee138c7388e7507f601bc371881f0e721d14802837704bd44c6692803d01de080c07b808505660224032912d04b609ec13e80af1cb60b7473c8a6b0462188c2dd861ca25f115c2bc512d8406017c04287490e8e203c41086cb0dce1cf437c801b00de413c06383db07ea171c22e83f31ce144ae07b90df0e4144a603a81511a76397c0eb806502ba044c8948deea24f00f4077805b03ae021489381eea25300f40858349039603bc02d808500ee449e0c881730e3e203c373806b21d70594778407781ee07ba03ac15100ee399476c8efb0106072c1a482bd0406097c3a687d90e4601d46db81bd837a3a24847c06503ae05720dec0830216044c0b981931bf101de0a8807721d6423c74341bb837a1aa40dd51258c560a8a875d08f00ea43ac72a51218216044c390911f9b32064c6ef50eb840643ac13f8d98a1d70acc6cc80eb222e064c87580491bbd445e042834904be1d343ec86f50e42001404a50eb832236640c98fc91bbd423e03281d721d541f612d874d0fb21bd486f8094a06f09fc13e8d9e8e4302140e58349222e05ca03bc2b31daa397c0e5834900ee3a0a03ac04700ca01d203bc08500ca075c0ae80310056008408581131bde01dc6d480eb04fe01040c9908f04b901de03280fd00ee3ecc07e8085032205cc39087fb0e96097c12e81ff04f63acc05783b9046905460a890371dda3c747378f071c863a5c10181110392020c158805f21f23714075827f04b61d1c41086f9018e41f484cd0f51d9941f61588083040609fc12d874d0fb21bd43a4880f0d9603ac02f804320b6025400d819307be38147a58f5308163f127fdc0471ff540de81b8e651db23bec71b905d8106072c1a4811100be0af41018315223d40de15983d9205e40dc7318e350396044418a87411d6e43d4743474180be07f43a05037a06e0ce471d505986723a3a81bc3150406021402f82b3206e364413f9058a0773eac0258e5aa06f0c540e78203010a017c1598349224140be15980631daa397c7178da9010a072c1a4811104fe09743a687d90e4605cc0c98e831bde03f4823501b8396017c18a9098a007017480d43d9808e03d43e8415187b205447768f1d1cde3c1c6a78e432006058c7a750038222072410180830562017c8178e051d2e03dc801827b20f940be08881c90e1b03bc02f902f20c105461ec903b1db23b5469d8e5f1c5e02141a481cb022240dc0b98e830322016c15980f720ba1d24407870d02a14176042808904be09740ff827b20ba3aca81bc349010a0acc39087fb0e96097c12e81fb03fe09ec81b8eb2a23b04440e5805b06920acc3bfc1570e221dfc1bc503b87b2017c15e903b062a386c71b8d1f1c6a020c0e583490406097c3a487470e9a203c41087d90e7a1be4391823d0b8e44747258e1f039603dc0ed81ef2247020c0c881ad02e6043c6e8511d81de031c87d846d1c8e3e447225079809e04fa81dc2bd00be44746928e651cc6386c07780850406073c80290171caa1cf40af880f1baa1d2483a827b04b50f661ec903b20f23b6476a8d3b1cbe38bc6d482b3010a0d240e5811104fe09743a4880f0e1a016c0a8c151222b058c7785079862a445470d503b87b241e41ec80830396447476c8ed51a7638bc6d482b30692016c088827f2076097288ec1cb0106017c15e911d1df638dc1a482032243044488fc25f207740ec3a4511d857a017c041911d0692080c12f8749101e1cf4802511d857a072c71a8d3f01de446e80b911982c63c321ecceed1e3a39bc7838d4f1c86371402f82b10106080c07781c9022200ec13f825b20b61d243a385c7101e208436586e70df2006c03780c707b2122c7a58f911e9941e672f8e651b22398c02f82bd010209fc83c511784be424e8498720a22b072c041805f057a0c5471b8d1f1c6a361c0778349040600ec13f825f0e921d1c3a6880f10421f6437386f90dea01bc063809907ea1174245843d1c3e391c889c10509511dfe3ec877e8ef70af40e58349200a0de439e880f0ef5444677083151c751e963c087a49f9b012c7e6510f903e1c6a845c2b101d6401413f908aa21b0204075828300860252885c2a9221303e41755107822a00da882c1d701c9440e01a83d2a203082411950ff87da13a237ec0c70dfa1fec3eb8548a043408412f4f7b811a3dea87ec063009601e2285c50b1ef943ee0798463018d43e60238faaa1ef1bf406350f580963eaa857c05f215d43ce083847501c943c608390ef88ee0392876d039013143ae0ae80211ff542ee16482ea8e0f1fec38346fb80b6031c02d86fb101e1c3485d814ea1d303ec0e250e7872a409a872c08520791e5606386fb101e1e5486250e38f221b8a369c05b010e1b4c8634805900a1e343c58390a1c31c743c950df832207ba85ec3952179410682080c6a1bb0adc80250db8f261e8641087a0a1b3023416180e4886f)) (q (ReplayFast.packedGroup 6 0x3bb476a8ed906920ae40e58fd31b5209fc075825d0e9242b483490430dea3a0c7d18d3b0076203c04a81911faa38bc0eb81ef020a3bbc248806e9fab04440ab4fa39b5203ac76a827f1cbe40bc87a8fb31d6606440ff8fa29fa73bb476a8ed900ea0c441ec8d3b1d06397c88e8e2f03ae01dc7e981ad1bdd3f4e72f810f01ee447471781cb0692449a37dc0670df51dfe0e9877e9f7f073480f4347855e0d1a7d1c2b9222d3e7e040908a9ef302048764d5180be401a418c05f208120be0348fbe8da7119c36946c780c21b1a390c2b90e411dee02f877a84b3021412c482d810e42f2415c4710a9920a6234904c904f020484e482182063e7a40fc0ff2011205e03490f2901f02048664809856e416a401c05504591fee1fe8d5080df016c037406b80b601aa038c05b00e101b602d806c80e7016c0394173810605ca11dc05f0475026604080988137020404d425b810a096a0bac08302e905de041817687cb01841f243e380c20f8a04ac08101291076043841c87c301841f043e980c20fa21f3c06107cd090602f8240847b017c11e423f80be08fa0abc05d02ad054e02e815282ab01740aa414f80ba053a20dc0870835107e043841e812f020404b47f589261102186c67506190c2e33a830a861f19d418744d58ce61352269c67309a5134633984d0861319d4184425f810a097a210c08708411a1e33786868d1719bc34544cf8ce6133a12ec08504b916de33885b68b6719c42d945b58ce216d23f9c065208d1fae40b88088e2f205c38b47e5902e1faa3d4c8270f511d4641387508e4f209c39346cb901e1b2a3e0c80f0f811cd640787348e0b203c382479f903e42e2362c81f0d891e3640f879e8f171e343c547798f1a1de23b3c78d0ecd1d563c687548e5f1e3439747e38fca1f8a3e6c7e50f991eee3f287ba8f5b1f943d6472d8fca1cb21ccc80307311fc640187f48fdb200c3f847ab90061eaa3edc8030fd91b4641886d08fb320c43f947818f021f6a3d9c7810f651cde3ec87368faf1fec3eb47c38ff61f0a364c8210d911cce41087328d2b20bc34a480d905a1a52405c82b0d29201e41486948cbf203432f478f9016197a368c8070cbd0e663c7839880371b4400d46cf8d9e006a365c6cb00351b26364801a8d8b1b1400d4f6d80be43727b2c11100ba40ca3abc055027d1d3633a90768e8f07648374745811a3f5a39ec08d1fa51ce60468fd48e3704147d14433811e10ca058c089016102be04480ae8b8b19e42e2424980ce092221ac08f086910e6047843884a3019c128424d80ce0932125c0670495093e033824e84f3023413c4271811a09c2139c08d04e509d604682748df302347bc4277811a09da347c6770d1d136e33d84da8c1b023430643f380d20fca0aec06502b901f6031807c815b022405640ab811202aa03cc06300f11a4e33b86928de3022c7b64189811606220c3c08b030d0636045818c8dcf0404824437580ce3d920dec6c10d55054616a907280eb054403a8eed037a3a5a1a3c75704b506f678382031cde020c78e82b1203238140de8dc501d609fc0208193212106f680c8e051cde031c6a78f1d01de075c783820301060ac402f8cef00ca05740188021023e047403b8191036a14ac0de80c51e9e19b40b290610dc6207c3a2900f04b6268413d827d0b3e08d476641bd837a0b5e0b28f4e837b00f4077810f0406020c158805f19da4184371881f0d8a1c6c39c801b02e605d482790050b2e12dc1a586811ef904a631386aa818f01947fd407582a201d416b80c71cca3b6477d8db70106072c15e83490406097c3a687d90e4606f2063c1291caa3a0c743805f0396020c15980650692080c890825f02ba1d243a3874d019a038440788210fb21b9c37c86f51a5603bc06380ef00be020c6cc803b04fe01bc86683f5087a12242548e9e825304a47318daf1daa34fc80c8df503ae01940ae803100420d1c0fe8eb70dee064c76a8d3f01de020c01e90610dca2084378809504f608b21a3c6f7032603bc02f81cb010600f408782b320c21b8c40f86c50e361ce400d817302ea12dc1a39128825340640eb82b300ca021487d8dd51cbe34946c8803d00be080c077827f04b61d243a3874d101e20843ec86e70e7a1d6437a9133200a0b8404a812906ea0574019912ca1f740640eb82b300ca072c1a490fb02ba0acc04283490406097c3a388210df21d24407873d0dce1b2c02f81cb0066042c390913501de031c827845d0b8e44dc0c9803d003601bc1ef83f507e6371a89bc5c708ba35d401d801b00de0f7c1fa83f31c0d44d668c81931a2943ee0428da91bde09fc087819304ba424c0b9501983ae3c36032901885af054416b8e651db23bec15e82031d121d6e03281d702ba042c89542d780ea054487d8e631a7e0b5c74347038b5600da16bc1d701ee3b54044806502ba042c08980771bea064438182d70def059478642d781de017c0e5808305664184371881f0dee1c6c063817308ba0dc407289690c720b5a381c1d700ca05740898df50322042c0488f0d02ca00f407781cb0106333c15990610dc61b94373881f1042203c362871b0e721c0c3ad817302ea04e409b82e1068e12cc89481fd20ee0a24898c7650ea7200c3a9512980be333c00d823b047a165c18b8f7ca1f701d40a891291d063954101805f010a) (ReplayFast.packedGroup 6 0x80c15781f703de14ec0c881ad03661c144bd8c850dc640b411d831119631b04355833d8cee0cf2642c0f703de06b4077913300e632148968e0b07fa3832382c20300be0abc042870504fa37a46589059821e44cc01e86e30dca40b483686c5202208ec82a825f0b2e04dc09c8681069640de3a684b50da21d7a382c0ef04060abc85c825b1bd21d24834913280373c2410182af00ea006c82c870501d634546de8203055e43d481b825b0e9224e6835912e8e0b080c15787051a2a09fc894470581fa080c157836f21ea1d1c81b819104b642b437a87d10072012404a8d751b3e043c49c401ba226006c03a81d90e0a03cc1ec8d53201e34646a380f703b207bc0fb81b30af616046aa81611a3e0c94838811d06c644de1c482d50d691c1603a81d900363c241b783d9201e346408789391a6e351c38280f703b207dc89a8d1f20830c94820513582c23552897c23b20df0c4419c49398406017c157808504fa41bc022880904b61d2439a86cb044e165c1c68785060f1fa42d9401b860e03ac00d8d991a2a43d4150903705be24e2896c70512f615e40fb512984b61d24835823b06220ce46a35127868a038c1c4445788ae02ba88ec62505450c1e7848203055e01d400d830720b3366413f825b0e9241ac11d831120b10a966cc911f054a377a183c203055e0c1c68a827f04b61d24856904320d61bd411d8311223a406468f912183920444833511d9a2a44d41528d18860f173488e90f501fa080c157903704b61d24835823b06221d1c0ec81f7128a14ec0e186a706d20c1c30d511da1ea0a82152c04101290a8615286a70541006e03a801b2226446e0ec900ea22f06b40f7401b8036444e1ec8d2a80373c2403a90f9003535661cd840307a11c1602880f7053a06cc055401b9a3203dc00d827b04fa34dc02880ab036606d43824c658c461aaa382cc6701ee07640fb897b0379006e0878203055e096c4048c6518ce03dc0ec81ef03ee06440d981b5003634dc4bd86ab0af21abc6a986411ab1006e10182af0e9241ac11d86810e6a1c14856805f010a006a3f3cf6d0e1e3d92183c2d50711006e022801b044a089c09c8597060e16cc25a87e6a1f7043c0e49066a1e7046433650ed862243761a283889e133c2474150cd87360f3a864c0fb08aa02ba778c3fd1de142f61cd83d0a17307fc01f825b219201aa84ec625054d424602181ff211b0254846825aa0ef0c9419c5003a006096a837c08504fa07fc1a34f09855e01d47848da904fe03ac8378d3b20ee3b82845d04320cd41de6d4803b00b607640429077215238bc19c81c906223bc40b18f650e163f0482f86e921ee025404c806d032212240f781051ddd41de6d4803b1bde064c04a86f320860ce418883251c5e057c7b2506f8b9a37bc0c98041012a1bbc836825b03fe43d4759504da19201ba784cf0900ea413477050618742416e1cf866c92f7014414f80af0c46251416e897aa09f07343cf504d86220764192900f1c5e37bc87c8d3b01de057c01e901580d640547b24f099e123b82823c6bf1f493c2687c8d3b01de01d40ec8f09201e37ba784c0f703b207bc0fb81b31e1238bc820d071023a0d8c1c482d51e3b1b042a986b49e1300f408781c902be1d5e035825d8dc60816384906680eb01d4188825d040a3c723a0c25f0e961df41bc45cd81fa122e02487d0840f064c7d14205840a1734743420580ea09742e68e63040a36bc3a08f070622410469f8f01007603ac0e58083199e0ac402f82070e76402c82f86eb0dfe01bc22e83f509163adc3ab8097087a12248898f0a891700ec075900b0dd601bc39d905f0506203c2488441047f1eb44064207864200ec07581cb01063344158805f062208ec11f81fb002a07f475b8757208e37d40898055028a12ec336848b2142417c10380948917122c13d85bd0469122e2e3803b01d60254379906900de0f742458f091f223c2a824c4b3099d411e01d80eb199e411c37186e5221e40440b988071fb61d3437b8136a08f1bdc03547578322064c3ab8df4a083410487a8eb6a08303ac158804303fa0a0c11d873b20be02540c88fb28e833c1c71a831101d60ac40e581110e82446c69f50338476407e39f8fc102ad1d0615890f50e823ada3abc1130ead173612e82030562081403a83110b9a364413f825b20131d248358f6c8b9b080c15885cd04be096c1a4827f1b89081612e80750622081478ecf1d1cca3bec15c83490406401e12f85cd8e9241ac11d420587b2097403a90071cc634fc1028e86840f09ec4014205856203bc80481d70622403c6fa901f040e08140fe8077032206cc37b803d021e03bc78381cb01060ac402f91330dc61b94887902d0f3e40440b98175047e04e409b84b30b9a1d7c3a645cd88ba03dc6678cd11fc21b4428685cd08c63c247888f0b080e40be256912f0951407e0eb900f1bea0ac411d900b0dd61bdc8998df5201f06b403b50099e0e072c1888e35202e057c6fa81ad20f20bfc19b500784ba0f6403a90071d2e080c15883111eda1cec82b825f06923952803c20305620c448038d4f1eda1cec80590570dd6096c13d90751c0a0b5c89950078622080c1588f6d0e76402c82b86eb04be096c1a4827b1a4a41d46ea9133200b059473a4ffb84be3f5e3a48fd3a086055a7d1c10f0e41097603a83111cbe))) (q (q (ReplayFast.packedGroup 6 0x80c02f848d22a23722246cbb90592064415b8203010a017c36a827b05320a6c12d83610c36415c8508e9f0e9e12325dcc1cb1d2d12362328f55069212345dc5155a23e0d243f9825f1b0e1d24821901aa2a7064436a8d2a9eaf037c0f7474f8ad20b2436a804704f601e4056825b07ea10f43a787b3080a125c23284611ead45460428dc51b9a0d240e58465204137e6741801b1ffe37e28a6c1031de307640f74e658576414a6fcce831cca34ec76a8eed1bf236a4074914d0076397c79186e300da1bbc04b809504f63bc477783f5087a006c08190d3229f040c254514d80360644741914b820645260f78efb81be3e62744c57b03e937e67419149003603e476a8e5f1d1206b46f78df9021e3bec390514983223a2474151438c3625ba744ce651a76006c76a8e5f1986208477780f11d123ffc7764e89a1063acc0ff82b90692097c3a490691d11208607c882105da16042bf829905361aaa744d0831d6600fc0368e891de23bba848c1e70711423629e86aa9f5f3c8c371806b000a001c3904f2386920ae4887906d1db2005412f4f1f858e421a77dc1fb03fe43047594ed98692072c0b94e8987ea03e466182eb05da038c14c8f1e9ccb397c00d8d431d0617346f78da901fe3b5487a8eb303fe38de1038df99dda36de16382ea9a8701d400d478f858e079c878425d83ce09723abc5a50c3901d6031881e803701d400d8f1482a3078c0328150803701d400d8f008e0b0ca4336439987321e3a12ec2d51f5d02ae2cf861c803701d400d8e6680eb01d412e80ab1db21c14744474785024242382cefb1cca36dc3a38d4301d200ec3828df9215238dc0e4875702c63c8a382c70502ca3c8a382ccdb0e093c8611885bb0cd93b0601d80e921191c160c9810f007603a41018083056e017c03586e30dca40b483686c520223db482a825b04be1a042cb828106961c123a3cefb056e36dc87a87471d820644140909101da3e3c790507785e60d327d3d0a91ae924e60808fa68e1b14f426d40ab8e1a0ac412e80751272398c6c88e55040609fc07581d904b61d2485690690dea41dc692803b00de203c24880ab020a39ca83bd0f50e8e396c0c8909092731c3412e8075003636bc74389391a7e41dc88c8e3521521bde37b8df4a0ef24e469f80eb228641dc71a5143807601ac784c6e30e12448249cc0eb056243d43a38eb7032207f41418043012a24e4379470d9cbe3c2476a425d80ea0f643868ed91a8609747445127806a08ca88dc78507151d5e0888756a05f083c119425d9cca3bec832911b1c6e37e40af803d04b925ee8338fc10d9d097604181c912f6044415b82030fce0c44817825d00e140be0ec8cdd07ea40bc0c881b32126449c78f502f80a603dc22a80ac9e4b11d42534f1f81ee40ba4bdc0f7056e017c0448f2101e225ec03686e30f3e3c9423080691e3d25ee79083fd1e451c361ec807512f63b5469f870d1bea446c743513f84ba412a386ce871cc6043c8328e350392057c386506581ee07640fb81ef0366410214ec29f053a1aaa4bdc97b01ee419289ad0ed0dc544ce1cd83cca0fb00d41e74f278f3e1c04371879b1e4d419600d8e549e4f01bc00483e092f73c9c10182af07b201d41b7801b1a4a39540ec81f703de403c0c881b31baa410401e8e1b02be04344bd91330dc61b94836901104be419409b4f279e12397a792c4631e4e079c7924f2788ba119407282d51e4d328e0c8813e8e0f1c1c3674347839204447e94077a26a347a00dcf090406021403a836f003603bc03b907d1946366413f8fe9068d41f603b801b1e1201d483e80cf020a03bc10182af227e450c79b8dbd04fe00ec12d8749215a41a437a806f0922203a8a1d14903b203bc10182af010a0dbc85490ed0dde1b8c8a1827f0076203c1a3806f09220e3467d8fe6a293076415790ed2292372e6ba81651b95452637186ef01de09fc01d880f012a01bc0c984911c15451e035803b1b7944fe0ec80ef055e43b4371806b00e600ec6e483fd1b9543b6101902d20da08ec876825ea0fb01dc00d8f0900ea41f40ec8203015644fc6de9145a152450e6c3914182c6372a89fc20303b202ac6de90a91b0e41bc3f3507d80ea076403b801b1e12080c0558d7520fa0c447b6900b0dd644cc6de815f064a361a83ecf090406006c03a81d9015601dc19c8dbc815703bc157808504fe00ec83e407780ee3a3c03b8075003602ac8018ddf21523a8670f81631d41400e0b28ea0815701dc00d8f0900ea02ac747897b1cfa014407782af2152387c0e481111d42400c13d914101f644fc74f5141a152387c057913f08aa3a7a89fc11103920ff412e8072a007080c801509382e6424c12f513d868a05ca055c077003625ec73e8051194603bc784820300be0abc04280751bbe043c899803d0dc61b94816906d0d8a404411d905504b6097c2cb868104f60d2c382819102d602ac3cf80fb22273a7c23284631d4e1acc751407780363c2403a81d901ee01dc8899117227737fc0b28f38a273083c11a512d80de44a68098f6ca22703dc0ec81f703de06b40d99041206f40dc724c15f02ca392282cd06900dd40de6e88e0d82c63832673c483190b0e6c1f94705826e40dc09c407783b21c144bd820300be0abc0428ce7201e01dc6ff819120b125ee07782af04fa42e2382c0f703b2) (ReplayFast.packedGroup 6 0x40543718311221e3a940b98345071207647434ea5832245347434e299bea42a471a811103920b1c843913f1d6d33b6731803d00d61b8c8878e291b5e064c7528ced1c693a9608781e321320d140b98e87039a040c787855303ed38a67318ced1c6a41947434ced807a01ac371870921f5200e0b58df906ee200c00d49c5866e0ce2401ce631e0e072c15e90d11c6a33b46d7803b00d61b8c372902d20be39f404a827b138a37d475283111c5208ec75b81fb10053a9608990bf02b9271603586e520221b8c88782bd03960b640878923026e05cc1b88e29138939f60c88e871b8f040c7d84ced9e0e0af473181cb21a238d407c8ced1b8e37d44828923036e0d8449083711c5242c475b4e2983fa412c809823a9b8f0af40e590d11c6a33b4087803d00d61b8c887902d02e6248c1b8823b03f607f48608eb699db03e40c88fb11d0d27163a6913105090dde0b5801b1a7e03fc73191431bea01d46d7819305d6450c07f80df05920ddc0dd89c50c36102631282ec86ef07bc0fb89330a76186c35381c282d737e400d8203056e10240b582c706ee33b46c8803b1b8e367e08382ea99db0ddc07c82c7210e396c16382b7216642e21bbc3771c52367c0e382c7056e33b21bbce291b3e0ddc0e382c7056e44d48254e299b3e07240e382c7056e43b4371904b00d600ec01e8e291f4e361a714c2c7210e38a48328e7c9b3f0adc101805f1b3d39de20183f29b3f39dc16380850dfe42b46cf4e779b6e041c081911299db43b43719146990b01940f180e487bb0b1c88443779e3e3b1a0b5c4091bf20adc101801b02d639bc1bb83dd038e074c72a8e77020632140818d91007601b46768de98af607da1eec40902d6006c6fc837707b9371e676806d0dc641b46cfc25b04f60b92676ce7307fa39d21eec3dd1cdd3216371906d0cbe096a1eecd9100760adc10183dd00d6097c371902d1eda0dc449143779cde321472a83770dc6412c0358e5b007a420c0d68dd486ef0adc101902d20da3db41bb825e990b395407c8e6f056e434470d81d703ee1b7e36085530d7105ae2048df9003605ac07c81030dbe3a5a3f9d09b012d1b7e5dc82b704060d241ee825e8d8b064c760865f84f60bb22cbcea5203112d60e1829305d90f7e8a88dbc8733367c1038de88697361c1038dd082df07940ae416b881237e415b8203010a017c00d906f02960e640e58bb90696371401d806b0dc61b94816906d20be40447b6825f04b60c440b5816f0502406404b86c51d9a381421e83930272133402c83d30b823d4a1a5c1cb19da2ee415b8203010a017c3f990751c0a043c01e806b0dc61b94816906d0d8a40447b6905504be165c340834b02d604e425a865f0dbe0c621ccc01b1bf2102483782b70406021402f83df07ba097c1a4834b19da371401d806b0dc640b43cf8f6d20aa0c4434083991c0a406474b4399a21e0e621eec2b7010a017c3a4905720d241ac850806b00e6415422e803b07ea0f742e38c851b8d0f7e00d8df9081241bc76782b70fe60f7c74b4f4b8c4618721efc08900ca0adc101808500be075c83a8e05021e00f403586e3205a1e7c362905508ba0f7c0728f4b05923d5427184711ea13b3e15b8203010a017c1a48faf04be06443a49057210641a483590a1209601cc82a845d07ea0f742e38c851d9d0e6608781930d8a05d42cb83df096e0e628a8c2071bfd41be15b820320de390c1a48faf04be06443a49069209601ac714803b22a141be15b848d202e0c548378f2aa2a3420c6c347f384f60a5485c8ecc8813006c3f98408a28703fc24547f38fe636da849cd1f1a8e42a484c8d19068a043c84950df83c6426469581f703de41061b490409ecb437c7b25105a0e200843e84fbf88da3efa6e6cdcd214142660f182c7064a0e2281dd0f91b0d3d960ec82c7056e080c0e4811121260d141c483111eca1c2c6e6c2e320ae09ec12d4409803610243f9c0ff020634aa204cdf9003610247378d251caa0adc3f9819121f236443a38fcd1cb51fce87c8d910fe63ecc70d47f3862a073c3f985cd1ba91fce15b8203021a053c385905704b60a0481d44099bf2006c2048dcd213234ac15b87470fe63f3476647f3856e1d1c1018207215e44143f98fcd1bd144167e68e28a133024415b8203223e34ac74b834904be1d24821901b0fe6387a6e6c2b70406350c6e68d4f0692072c10390af04be346468f874b20321df4752c31106f1373615b87472132080c1038fcd0b9a37a26a1c2b7040606440c98d431a9e0d2412f87492086406c7d88d1e9a87350c2e68e049a870adc101834904be1d24821901b1f6617346e8440988123a946958df90406350c6e64ea5881237e41018ea51a9e345439090af021e347c68c81d7222d3a962048df9040643e46e6cdc50e4242bc0878d870fe635d236ac721021e37fa204cdf9081234ac15b820307b245546e24409881206446fc82b70406021402f86d51a9e34541a481cb0112097c3a490572086428480d845d1a3e1d3e03291048dab37e415b820321f237141a4825f0e92410c80d8fb31b0d12360e581c91c8510260c88df900360b247ab84091a9e34541a4915305320a6c1b0914288132ee416482b70406021402f848d0daa37146e6911f0692012412f9057214211bc6e3840900f11b56023807908263a92246c2c9056e)) (q (ReplayFast.packedGroup 6 0x3cac081834b01be33b21a5c2a51e56080c08181ef03221b52174c15f1bfd0a9608182a5058e07640f781f70a7625bc08182a503b207dc16381ef0d8214ec83281b31aaa323c17442a582060adc10182a5069638143628dc48697040c6aa834b03ae3ec40fb81910a7612d41cc4d5582be3832152c103056e080c02f82a519da0b5a174c6ab05360ba2676c2b70406017c1a481cb06ee097c22e87490e9641ac81a8ced1a32075c0ed8d379c8e118c7254d19811207bc0728065224533b618a8f6c854b037c16482a505af0b5c70242a583960ddc895810f1c161194708407780ee0a9469546f58a7e1aaa152c01b02d6450c15242e39e563cdc797846106ed0a9672a82b704063f3407f8063103e447c1cc8da9058e0b8c13d825b215a1bd4152407782d60adc0a7801b020633b403b85cd1a4a319c69b82b700be07640eb81db1a9e347c6ab877f8692044418a877e80ef040c15b82031bde349468c807703223a940ec81f70af635546ab8161039a424a03bc1031f6201da6f7c2b71f9a39147e682b70406452c0c88dee9cdf070c6fcc36b1f3537be08190f91b6e37ba6a1c3d91a8533b600d810302d60adc101805f19da17346928c671aa637e469bc1ef03ee06440d681b1035e34543a38d371a8e0a5e08183430d861aac14b82ec9c6f154c2c14ced803605ac0a78e371a8e006c0a7816b1c6e399c00d814f02d638dc0818e6f07b2350c16381d919d939be08183d91de2350a71bc2b71c6e34947e68e45a1f2452c72d8d9103221d1a71bcd3b02060adc101805f1c6e34646fc81ef03223a9486f80769b9b118c6e64df9838e07640ed8d4f1bf2355a71bc1031f9a43e46db914b032237be1cc8da99b8a1d1c76643998e420e6408787471ae934ee1018d531ce6382c08190f91b6e37241038f4c82d705ac741465f86420e961d383a50cd905ae0b58d3b1986053c00d865f01e203a47778da921d637bc401d075035a0a6c401465f8cbe3b82717c79b07c1197e00d814f02d634ec8758def00b6397c71b8da9007639140c8865f1dda42a4717465f82063c8c377865f012939160818fb11c5f44547174e378206330c83a81ad1e3e0a6c14c82951f2607bc0f98eed0af23acc77981c71dde07fc6fcc46306ed1aee82090988813021415c902282d7006c8a1816a86ef021415c8349204105ae741801b1f9a3acc6f78e5f03fe03fc87c8e371b51053e00d8df902d6039c05b814f06ee34fc07880e91d0e3c2c6d78e6319a2102475b908300a2115c7d744099eaa07f478384091c6a075c6688fb103ee06cc2bd85810af20a6c17482c90d75102618a901b0e1e08ea1bbc14f1d0e05ac073814f21f236bc0768f0b00fa104c788414f82d602d405b80e71bf2006c20480f101d20ddc64b8e551ce636440a78dd5009e41d40d6845710070a642bc81f2829f022401e814f058e076440b90ed1ce21b8c03883fb1ce9053e737814f1c36075c64b8fb103ee06cc722414f862a04347b6870f029d0dde0b5840901d203c405b80e71bf2006c1bb8d991b92200c8048dc51b7a07648548f651b0d4026101834904be1d24821906b2036361c80c83111ed9200e6ba810f10063d546e2480384060d24390825f03221d24821901b1f620d2a1bbc16b081203c4073801b06ee200c78f900890070ddc0b5840901e237e410180b70036200c74b834904be1d24821901b1c3e044c83c81b706c22482401c20320ea06b413d829b0532096c3a4904320d63db4188901910060cf48888f2a867b07cc19e857890073d3480d8e4686ef05ac00d880306ed402674f8f55858e367a1edd06107990dde0b5840901e237e410180b3016e017c1bb8e971bbe3a7c1a4810f007a097c3a4906920d61b2c1c9807120aa0fd41ed85c71f4e3a621bbc16b081237e400d80e7016e03c47aa837703ae3ec40d981f70eb633bc722c57905360bb23adc20306921d6c12f8821862240221bbc0e7016e03c47aa80b306ee043c01e8e4519de039c809882101460bb2809ccef01ce115c4108faf836615e417582ed01c602a42554e458406017c1a4825f0e9241a4821906b0d9601c480d905507260fd41ed85c71c8a3e9e23a83f286ef38141bb8dd09eab080c7a68e0b0692043c12f87210e920644821901b1f62391a204c16b0036102469280e700ea39e66c880ed1ce601f42098e78881305ac00d880308113d4e0a2853f03813c7e0ec911688af0a6c22b4f0f9b3203b474f4ced83ee14ec4b7c1c306d60b8a401c2c72111102600d880308121dbe8a18d2a8813200c00d8df902d602dc073876f08111f9e2e68d46881302dc073914318ce353c68a87e7069203b47d881d71aa606bc0fb83610af210244b7476f812206b43b748039bf2080c0b580b701ce006c4018ced1d9f377c08787211d2d350e795820307bd33b66fc8203003605ac07380b710063a946a190f919da075c0fb853b1d8f070c1b582ec9d4b353c7d18d189a8702dc07387e721f201f46a180ed1d4a3d342098f529d4b080c857834a9a8737148578d8699db039c8a448039006447c03a8d2a900706446a1876f84063ec43f390f91b8a1dbc6c347e78406353c68f876f8692406c3b7825e86ef0c543f3416b803605ac1bb880319da3c02714c2c71f3537d6259850c99db0b1c7318ced1bea42a471a81c9022238a46d7803b00d6) (q (ReplayFast.packedGroup 6 0x3f6c83d4dcb84d23f1a6e4c59f0c2d3716299842b0a4936f629a8dbc8f4f1f643d34dbd8302149a6dbc5a3006d36a63dd881b0d09361e3db84d09aaf194c2d94d4f9a9e0c2a6aac5a30b4200da6a9c66f0dad353e32b86849a8f12f42924d43830234fe26185269a7718b435a4d3786ce1aaa695d081071907ae0f681eb01c9347e16a863e833704cc0cd4d1985aa1ae268ac7f1101533be1b7838c99db09a430c4c978e5e1a52647c67510460bcc8318352977309a41ae496f847e200a410c2f306a5207e10582729007021c04084428fcf209434244438926110a3bfc083010206623b7c4b30a251d6e3d5872a8e8f017c3cc90512016414c008823c8e83021c235879e8e43022407b80e48e0714cc29546f780a602b21bcc34906f1162602a82328b0b0414744455ba0be1e4a25ac3e3091b438c037448983b6041487743dd80ba20a47e18156873319e4119434b8b4a185a19ec53b03890ba608d908e85c7156c16bc4c30a490a960ee811b030d0a6628f86f0852f162434d8584840f03fc0d8c04d1f3905ae0ee815c829f130c297854f0a4902ae08a81d5033e061a03ac6210155006e00d814f00ea3b547438f01040e34fc14c816b19a203c40748f0b100636ba0b5c2990206081c69f8e6319a20a946d7803b05ae38d40eb90a91f62406473e81f71e0e06c40d78311057a0a5c75b81fd047605ac39d900b08ba417c375809700de10f41fa8489229e3c2a16bc207223234fa152c10320ea06b478f82951f623c1c75b8e35091a0af40fe8111062a40ca14cc2070dee34fa103c0771d0d05ae041805f057a072c8064077809a3eaa03ac14f003605ac03b807501e203a41038e9f1d1e395415b820305d20a6470f90a902263a5c1a4825f0e9241ac7b683110732057214cd05d1eaa3a5a103c207054a0b5c14c8dbc8537075c0fb4299a0ea06b4027829b053207cc0a4867b0af10b5e89d82a5854a364416b90051ba90a9615b8203054a0b5c8a08d87215240646e283110692401a16bc2b7040641d40d6827b05360a6412d882106790a9681b8dcb056e41943ad82d6840f372479b82071c8e058c7ae42079ce60adc832875b1e9901d603a8e5500ea01dc0b5801b0ede080c695806301ce207c88f8db71d9d01d610380750fcd081e03a8e6700ea01dc073816b029e006c17181d7054a07bc0fb853b0696081c0e1434b858e37e2152cd431a8d081e1ec8d4680eb01dc05a816b056e080c00d82a500ea081c80c90a922860c4425a8d4e854b039c69290f91cf1081e00d807701ce05ac101807503ae3ec40fb81910a76081c75290f91d8d081e88290de80eb01d403b80b501ce05ac101814f0036081c2e68d1f1eaa04443814207854a37441a58db7040e390a152c11107ba1c846db82a487bb06448a542a59c0a05847a7407580ee006c03a82a500ee05ac1ee801a854b01dc00d807500ee05ac00d80e7216a0a92381c2b70406353c1a483151ff50a960738db705490f7605a80e7056e080c8a18d1f1aa604440768d1520ea3c7c13d8d4f04b60c547eb434ba076347a03acd2b00ea3c3a152c0e7040634ec07682a485c73ce46ff81611c750a960f781911d4a43e46ba8fa31b8901de1528e55054a01dc0b5814f00360b8c7aa801b029e05ac03b82a505c60d2c1ee46d5820e0b9a362c03f00dd0f765dc81070406017c74b8ea306ee11c41ee434b854a006c0a7816b00ee0d2c17145978b5a1c0a1a5c34b09c62ee4083820300be3a5c74c837708de0f7685d8ea685c70b8c1748ea121523a3a171c2e9056e080c02f80851772165c06f80cd069607941ee820300be0b8c1bb434b97720d2c74b46bb8bba19b21a5c203056e0d2412f874920860d2c70f459797723a84089815d06223a5c15b8203096b0d243a0439981be367a174d0031bbd0b8e74f84631d450a9603b816b056e053c00d82a5200a375417181d71c36058c73a42e39cce325c08181ef03ee06440d681b1035e0a5c6c887471cb50a9600d81031b6e006c1528103216a040c0fb857b0b021ae2152c01b029e05ac03b82a502060adc10182e303b207bc0d6839905d10f7e2d7866c85d3040c0ec81ef03220b1c1748dbc87330a940ec82c7056e040c0f78191035a080c8a282e9a1663b02171c10305d20b8c0e381d703b60e6479542e383de0644795820300be072c1bb872102223cdc1718e3b08c6138c79d42e982060adc101805f010a0ba406f81c703ae076c1cc83dd9e9a37347a84399856e080c02f834906ee097c3a490431a6e0d2e088831502ad0ba608182b703de07dc0c881ad036206bc1748cef052e36a2174c103056e080c02f834903960ddc390825f02221d2c3be90bb056e165c72384651c990a9608182a5096a0d2c0eb82e9058e07bc0fb857f07ba39ba174c4b50696075c17482a502060adc101805f1e560d240e5837704be11743a59035073234641ef44b5854a040c25a81d903de07dc35d9036896b040c101805f07321b140f781f7096a15fc044896e8d8b075c0ed8e49056e017c7028dd10efe383a25ac399020607bc0fb8817032215ec25a8e051c1e381c0e5846d06ed0e6608180df059207bc0fb81910af60e6425ac10f02ca1c847a743999c0a384470781cb08e20dda152c103054a0b1c0ec81ef03ee14ec1ee896e86970ba471d42a5854a080c79583df054a) (ReplayFast.packedGroup 6 0x8ea8ddc369031146e63b3830e8a97419c38987810a9546de33584ec800b03bc158879f1cde1b8c002806aa36b0fe479f4f3187fa3cc27afc3fb07f23d7a8d9c2031aa146c686f85b6a0ab0adc82a47598e661d6200ec01d0aa63aca8d7c2fb06bd3d6e32b830a9eb33d641fe8f5aa35b16742e251ab8cce13a28d4c58f0b65469e15e90d0a34b1d8418751a38a7a373220dc3950835465e4098d238ec20c22686cd171a1a064c69144b58032001c25a487b8dc61e441f0455b8ab6025a41cc6290d55036619c9046803b468c43d80d9019607dc0328027003a20e4710815f232d468e43d80d90196018c0fb8d2ea32f465c6f1487b90f620e28d0cfe70721467e1788f7ca33b01a403284e8a337437c18451998ce2382a43dd19510f5465e0a2919580d20194440c4bb09d121ee44084f310f5464e6ed815f1c39407e80f82409c770dac71d51918d7e1a3a06dc0db01960baa8c7c5350d554636033806506fe0bec19b518b8d7e1a428c4c01907d1461e2ce85e8a30b1ba43cb83f907c20024036518385623542363c6c70479460617d917f86ce0d7a8bec1fd20b30afc11e40f5892e41643d84047808e03d28bdc0dd07e545e624183f2a2ef169430f5175889a45ce1ce84328a3f147c7fc51719fee09227c2c3691f0945be28481769fab07247ea516d80ba074437f516b898a0eac3365169856e09028b3c1cf02ad108e299842305c503d607a80789a5734ac34551659cfa19b219ec36b03820cf408a8ff89cfb11fc30783ab0869280e2a98f1d0dbe1b0485990331cfa160c80c8329097619ec27286bb1f21276640587f10c051f2e3f887ca932b27644ca89150262280a4cac12d026626524ecc95713b204bc5a5516380ce092c01680e4860f0c1c40951618f8a06628afc4bb0cd94576024807aa2b717e434751598b2216ca84cc6550cae42628abc4c30a4a3834276515583b23a628a9c7fd0c9145460e081bf009e02ba8a7c59f04c618628a6c09310161eac223423f847e1fd28a5c62f0b2a180a8a4c36b0c5602a41535147875e0f0401b514580a602c23abc08f011a1d5a8a1c21d216319d485851419da63b843008eea8fff1f943ff513f8b3a44ee1f685e8a26b19bc41251318a8a15c2895c6810b2a3df2891c36f0d6d447e2488642a23318fc35a5117811e022c29a8528a22b125483a4e7d897639f287cc08f011a01d4044802f003e188c87c5113811200ac00f808b028a070a888c54108b542be29790aea20b19bc27887e6a1f70dbc36f50f988b6127c1e850ef86161d9c40e8684a1db18b435b50eb8cfe3dd286fc7db0ec9436e178812d06154306178830aa17f1d9c40e90b98cfe1a1a85ac4bb21fd3fbe1788feea16714dc6e648c18cfe19f446050b19f6e1d32857c08f011615442945093824e422e178886390c60c2a453c1310616424c42d48638cea3eda42dc4f3109712cc2684841811e022c298908a906f20dc42d88410266212a42dc12f025a229a41bc83710b604c4431509989a20c2c849c7670f793d4e044802b003e022c7a981baa11712f42955089803e00b4116508781a600ac0ae5083807601aa840c2eb054141e62e8866ca0eb202c36d86428eeb095c1a986050fe21dd2400c801101541be40587db0b654196153905d81aa0324175504b8b3a19b2820c01f005a08ca68acd150c0940ee40586db0c8d401e047808b200d40de1b786b89ed7206c7b550338aa6161a811c4ad08b53fae1798feaa04300ec036909b101d40761b88fe8a037035406482e69b0f361c40350159bf2133a809c66f0fcd403633f90089b3b064c6ce50098cde41fa803c4c30aba14b2802c2cb0422092a801c2c51f453fee02980ae9faf095c411906306993f0e10b82190cd93eae336821906c53e8e104824a9f3b381c1b580ac9f37119c1ca83e921b610827c9c107095539de1cd8e769ecb11ac1ca85cb07d13d762e583e69eab10d421d85331a7d3d460fe82249e9f15ac2a54f3b83be0d640c34f3982063cbe0ec80e49e57040c791c1db01c93c7e16182e69e1f11d42544f078966143a759c0651d653c062c885b49de73a64072808b06c53b1e76383409de320947b54eef85ba3e2a776c6db10313b1e0ec8ec69d9f35e40b18d609d9b187c31184329d8f07dc3618eb786723e92759c06909d53a9e24186b49d4b041407b8d76891b11841fc848d07cd1e3601d843f012d1d0602a81448ddf0b1c1c4400d88d6180415d80ed087e025c377906d0f1a107420f800d00321d040b8825e9d4712cc7c14ea1a136025274fc7e310193a6604682cd01c93a5e7e58f950c461862744c12106ae3a1e2ae8ff89d0704340888d629cfb154c27345778aee06d40fa4e7982423fe273ac785071939be02e901c9ccf01642e082329c9b0724845871f02e5392e02c80369c931b0435a4e478b4e19b2722c2af03fe09f412d4e0d88f63832721c1df06b20b341c442ed86b21ce2172c2ed019e0b9271dc5410152071270fc58f0b69052608a81868287052401081429c2319c44064e0f8be61a3a706c3a307e51e9e33a880a87ab1e9c22243cb879600941ea4e0b90161b6c3244e0781f602ba702c053089a0e741e64dff85e21d9c1844df98f7620326f7c531097a136a6eac7b50fd216cc32c84ce8c0f208c3ec86069ba3202c3f886089b9b12ec26d47738ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4a984c80b08321eac983c49108814c160b482530c114c0e33c86271f094c0609991b8a5ff0bec1bf835ea5fb094c97dc2fb06fe0d72961d2c320254be627d92f78cfe4a2297ac78507214bce33e907e98432b945ea8c2125e30b74977c4931c154bb627892eb8cea488a974c62d0c894b9e33a91a0a5cb00dc18091eaa5c70c042d1866ca5c30e7421c52df8d7e1ad27bac4bb09c9348e7ba88130cb6348a8cdc657233537fe1118dfea5bb049c6e652db824e37ba96ccc97032d4b5e1118a1c97172bbc94a8b8aa5ab088c95f52d38b5219b2968c73d06b94b2e33392caa59f0d8c1af82cd04e548de3379236a59b088c50d52cb848a17aa964c66906b94b1e17d921aa58b015c1e75237a512201c32b9236a587195c8cb52c185f60dec1ae52bf8cea37fa95ec67705f619b295dc6750dad2e0633a8b81254e2ad295cc2fb06c9456616c8390942b088c50a4fb99f72456295bc13109a14abe3b392aea56b19cc7bf52b380b20f42958c4b320294abe32b8308a55b04c484c52ab84a60aa2954c16906c14a9e1119282a54b19842f252a385de0d8a94ccae325322ad2950c3830d711a0617886810da12c2e33e8b0a9b6f17141e38db6a53f130c272529d8a4619b280ac67320294a6e5c9929515ed4a66340867120fd4a5e33e8686a52b088c949c2f10611483629a8369241946e68dc86949bff37fc34a48038126200a913c4f10266426286fc05101590c3686f830ca13342649135291901a3edc18587bb251f1974269528d843a0c22945c37f0d714a2633a87e6a50f0bec7235285874611ec21a49d98c5a2762941c59125033ee42da49d98b222762925d24b0d0949fe93e8c0d0a02269293ec4fb09fe2612408c8110a25441e04784db073a441a93dc033087549e6337867116c549de35f86b8a4eb03840ae5273858609e2080c10100f149c62789222a4df00cc012814489431284072526d82620c2a935c6770d861aaa84fd09f0d091a260988688a4cf0eac21d520f86fe1af27f6cfed20ed3fae33a8fea8c9b11fc16792668c13483c326864f0c121f2c289520f904637447f0920ea4d33dfc3b751238c5a448a933c279006a10ea932c4f109ea3042931c1dd24c3046c0c452278d0a204c3b087b5244d497e32e84d0a4bb04142565197a32e1a2a92dc6d7100e204c7ed8f5b9eb61a1a92cc47f22d610ea92bc6591ba149562c7906ea4a71254321525186de45fa927c5951ba149360ae84eca49746944095249806e0c0c923c4c70cd9491609981311215490e2638124a483016411947dd9fc21f7291fcfdb0f9148f60128232a4770fb48fa512b85e244aa91cc0df03ed12be2b984af0d1548de7ed830aa46b19bc3398b50a467075407252319fb64302917c4ef09e23062916c2c305d548963389224a45708441658278a45304540a3522789a2197418552258b223742911c8250d15488627784f11671487e27884f312b903d607880f4867b14ec19e4409839610221bbc1cb06ed3e7e02f8f9ea30b03c48c24f4f88c63d3a246c0f109190f760e883dc86f30ae41bc46d381e21b4a8f0c62523c14876081829aa383010c8e0516f839a45ba90dc67b22bd3d4601f8f509ebb11bc7ae5219820e3c3a2bbc1db0aed3ce61638f38a0671b048194e4d8222393212cc2b904b120b6233882c9057074c415482980c220a2413c03b104d22662988898a3ff084c8ff51d583c247528a7c625229d43e629c90f89f3b03ec7ce4d438a6a350a0b5c11b02d516160ed858488af03ec22b480f81d2203a90bc5cb11093e263378f889b9318846e4451f83c2147a90ac6c31f490a660f082988e8b18443a252138d7e1ada37cc2cb0df148461ce8434896b172c25a520f8cb2144a906c1812417149c904c66b06c53dc604180851041238e24282cf01c921be249856c851321bc1448675010e0204401c80b0f5611123adc8030eb61dfa469c6990d6922660c091ec911b17b4347487984120922144c6750102021414486290c4e223443c8f71050d21e616e88d285130a2433a8081010a238c31588991ee20a1c16e88d885130a24436862b10f10a26042808104460a243aa86750d29481e17d832ea40b0b14127520380620084119520180620d941ae8ff706d2130c0c451ff863e09328fec209049947ee1d28fa6a3f3167c31085c49d9b3b3430c4eed8c923bb434551f781de12d2363c47f059e184c31f44b5896a1b1a8b4c20322d147d6261855d09c93d7e2ae8d3e9eb33cf47a486011e0936766ce8e589abf16742f24d5d81fe0baa3fdcf591aba1fec6af4f599ebe3d62750c03b1d41147e091851ea3e707f415e823aa3e31aa43528267055147be1058230a3db12f4293414983c205228f5c66d20c247a62d48036a3cf175c8bc473d84221cf2750c0e91d4201aa8f2c1230a463fe2807c1d7201d270e31185ab0852185a4d9c9b31386088c4da51e382260c840ae51e184d20a8a8efcff723bb0b1412551dba0a20f82183c67d0b1e0c1c34350598b9641628ecc54103891cd63798735044d475e0d080aca30707f48c14e9f9d3e15ca8eac5210311474e1888e429c6f1b0471b51d1872215cc3f18788a39f19ac19b51cd821a419a8e5c1d120cd472616e8390836706cc35551c78aa23fe28e2c5510959470e29f8dcca3830a0c04c51bf8a921e0438951bd83fa) (ReplayFast.packedGroup 6 0xbec1bf931525f64a2c909874526cd1da650e82dd14c91c1e09888628da3130c336431b88fa10d20b9cd43026b4d249978173246a04d418d8b3c8b9f20643f685ce86372d4c55592f1164504d69978173026a4d245a28b5f246a2cb49788ab2826b4d240b9932f246a04d418d932f11ba12de59d8aa925e22c82110c59d04410c6e9978369169212cc5ae8b3f083220344118f830f9a1f642a2933702d24d4c97f831b0da212dc5ad44418262216a0b9d349026a05cc2208a948d1317942cdc2d30491123e1f68414888319d440687ad091e12cc2cd86890e0e2a0420c8f830ad61102383d32f091e166c34484b30cea20343e6836918524db47c181690a8a4bfc25b8c4a8d13313427989b08b374ac4247d32f0cea20343d68c39187e308c20c87f482e705cc24792ed265e2a0a247d32f185a2674143c4f9255905ce9a48135091e4bb414384b30cea0da440688230f9a1f6453f84191f063dbc2a2816926a64bfc18d86d102e612dc579431b8ca619fc33e8603171e18b42f7822187da17920b9c675101a1f342598f6f010605a47c185450832201c7ed88230ed20da40c883450d123934368870705e23df418488630636166c110805f02e51c1e25b8b8e8da3165492786d104a64a8a143c675184e203440588070f9a1d4c36d8815050e42e45c845998a1e12e62a286b8850f2bd4259836925fe4bec0b482530ede143c2a28be105ba483c143862d087e191a25bd3530bde0fb42f484e50e7a4822247d32f0322123c2cc87eb1512106497584ff0cea201c7ed8345104a22444478ab505e219fc9498863008a237c32c84b70972374409c81ff0e0d237e33a88071fb64a4c02282f1101a1f348cf859b02e5209633a8807102a42e420c92eb0cea202c36d8b6b104a3e0c2b58f66904b19d436b8785100e3f6c32c865d1ba20c2413e83908fd7123c997867506d24bfc97d816904a64d8c61046cf8b3a17bc89d4599a65e19d456a86d70f0a47245e5448fa65e19d41b48191068a23b44758adf186e307c20c880d100e1eb43e68fdb091e2dfc178867f06160c24110821f02e619646e88281088905ce7c187eb1ede07342cc810f02e5123e97f92fb02d2094c9b24135a69204d49979221104a1b3c46f8b4516722d445ab8b650966106424748df826a4d2499788250d9e488491a88df16022c167788b04960348d45808b0d1de22bfa586c4b3091e412420c87bb1ed62c32580cef11601237e09a932f14611b3e9108b0716be2d243678b52826b20949a481348f7312cc20c84ef091f123c26784410f561ee209ac34503224cbc5bd81350cea4bb446f8c0b184a13bc2478e9e91bf19d436b8785256213bc56991c91791237627892b08d9f19fc3674135a61219d434a8767101a1f345c384f524ca4d345f88c03159e237446f841905e219fc259876f10c60c247c18f7d021e04d410f81cd0b3205ca5bdd32f1fea19d440687ad16f630c46008c3f1846123c5f6c41908812dee5bd86750dae204c5f684fb21722dca776c419088211142b5828124ae14325f6d2f716e62ad42478b6b05ba3bb25bdcb7b25f22fb27fac67518722dfc6d4c67f20fd1b3e6d4904882e705cc81a86ce970f19d440687bb25ee41245c34825a6924d5c9979221246a0bec1b492ff25f605a49b4854526763dfc5ab88251fe93dfe7bf8f06a6772cec5988b47169e4cec5a44ff59fea40549ae8b54a6af4d249ab932f26d619d41b492ff25f605a440687cd0fc64db49b485451e0e3094605848f09de15b29b4d20f059e4da29b6cc2926a2310c7b78c4c815f06fc0e180f7015d4c269848c4ca6d70da46188c3f1846106497f9305a60a4bea9b4c27326bf008c01a83cca6af4d5c33a92710cea4d7c9115357a65e4d5a9b3c4df0cd94d9660f8c2d186e4d8e20c8608a6bb12c4825c67920954d6e34a87670612195c3f34d438aba350a9a4c3b926b615049ae8f5f26914d669ac89aaa6c313c49afc4f509f2260a9aec18126b64d269a4935d25622a529aeca9b09de29ea9a4d35b06d215043139023078e0ecc9a4932f26ba13c4806934ca6bb19cc911535ba65e2a2c9abd35726694d261a19348a2573f2c2724c4b8cea2e4c6259351225631329acc4f309ee304a9abca8509f629c29aacb9309de2de29a9c6690b464b3a9a7d34f17a14d4662184b3187148869108b3916be13bc5a85221a6a2488427d8b30a6a32cd427a8b48a69f13ec5e0534d96fe13d45ba49ab93562624277899aa6970b7470550238112023c06480d720454d261bf920700ce1cf49a3d32706b909ae014821b04d603929a2c08b005a4b3a456c8ad11564caa9a1c493092a2cba99dc419091e4cea9a0c437267f11f423f92dea67b16543178604a67715b43ee8510a673124c321533796a62cfc7b78b5ca66b19bc911533386be0d840469326a663022c0468360a65f0f241da8369265a12ec971919526554cb606480d303ee3d4a995c369264e00dc994c17d259d4c269848c42a64f0c041818036a64b022c04481c2a647168c10d532183ee070293acfcb086e49d4276531f892a3d9a98ec1bf03864c6e07b81f6a6330b0c13948998aba226298bc2cf0d6d4c5617d837f25a20cda989c6990d6d4c4617d920f06fe0d743a2866ca61f208c7f08f6ea5c719e497153098cea30a49848c12a61b0edc256530b8bda)) (q (ReplayFast.packedGroup 6 0x13fc4ab47f5826a0c343f58b63063214fc4ad830d0fd604d45b183190a7e12ec55584db21262e62186c7eb107a0bbc17d87f5061a2d746268af51722088c85f8308861b1fd441e830306020bbc33583190a7e2ad455684db024e04f4456830d1126225c4a080370a020eb456748ad863220f4335853f155a136c09e8ab50fea0c044aa88ad0a020eb459a4aad955a0c6429f895b10792ab641e87f5156a0bec5568b06956b1fac3fa8b5f15622bda556c6711de10c36111830d1e01251647592748feb1fd441e836906324cb44a2853f12b70bbc335894f9842136a4a2c303060219ac56288998a7e13ec27f919509b6253409e83ad006d20f618c8899107a14fc4a28aab185a2ae24a2cb3f1131250e8cd85b49157169c8f44899913220f46138369268a0c6433d853f115612ec6e6813d23d60c1c5ad4899907a1fac5af483d907a1fd455684ff11320c644a292d5155625a241ec7f5155a13fc44c8c2706d24d1418c867b0a7e2ac46e684bb027a20f48f58307128522663fa8aad09fe24dc4ad85910fea2ab427f84fb113219c418c894d101a0edc3d687cd100e253c3f28eed0b692ab656287f49133226418c8aaba31a486c33d8369268a4bec8e18219027a418499548998fea0c645558899167e2adc49f867f09fe4a22555c3190fea2264555895309fe2ad23fac31909761fac1b48aad0ce21fd433d8671100e1a5436b880b0f161f7c3f88b3b04462bec56392fb2622094c2a28571072219045c34aad863214fc3f58671155a1fd2570c5451a752ab633888071fb62cec1118abd05e24b7418547f595662f6c59647ef86fe1fba38ac05922710c6618c8715026a2a5a38ac715026a0c643fa89a989e24cd23facae117a60b745fb471586321fac09a8c3d026a1fac5b18c490ce620343dd8d43188a11044d743198fea1c5418c867113522ab436b880710263f6c7ad8131128126a618c87f50e2a350c3388369169e2c145ae822326b613e44d44b058b2219c436b880710261f945aa8b5309662c1485c8b06969f0c645a7836f18492d561118f00969f19c45f092a716491fd618c8c3715be1c541b48bd11692088c3fa8b7f25f6094c5aa8f628e2b350c18c87eb18864d4438a87eb189a0da45af85910ce2201c7ed929b160b4bfc97d816904a62c0e40688230f9a1f642878c4b0c091c5618c87eb0ce20dfc5af8fb725350c6618c871515cb13c4562c67124452ad63388b0504464d6a38ac3191a8619c43f5871515662bbc40387b70882251a38ac3190e2a0b7433891a093331f3470847158e2a1fac5968671100e1edc220897c8e2b1fac6a1867106d22d5c4cc86d7262a1c544d1814b026213cc0b349998ce22d5c7db8b8a8ed7159435a43199a8604d41b48c3f0ce20c643b5922309fe24f23fac59121d51dae56286710ed64bfc97d816904a6208c3ec87f50c5a2e1c5a78999044613fc9ad47f58ce220343e686d710261e1435e854519b61fd23b5c76b16062e045c1476b8ce236a218cc36f06fe0c645ea8c2515c90c66338859119f62aa455a82f10cfe1b5c94c92f71efa1dac27d84b106322b2c0a590fe99f730943388b211bfe2daa66dc50f0caa1a1a625c5450c5a1af261fc6710fd62b9c61f92a716a11d7e448875e985b0bc456ad2dd10c51fbe17d92d1240d1fa63f787e90f161ff456a838a984f0da40189328984b19c477740a5814a4762349c3390d2530860938862983f0bc49364c0f89263a7a5fbd2e716952fd62798131100e218c3db925e97e304c48dc4bdb8dae2f2e3c291c8971f0da40df931d01be07647ef4b878b2218125aacb551e012dee7d592ce96ab1d543f74b438cea2b5a59fc67504462cf64038b3b9fb61f94184865b0b692016402864896571ffc3244a998dae0dbc3fe8a98958b2b145ea4b0d8d7e484c580c4850d71128601180310289126624c84a095e719c47dc4aed8ce63ee256ec13121152b6607e807c8fd71afc33b87eb1d6d2b165e98b21158a2ac633892a694ff19c494147b9809e0512322c059045904d66a1813482e717cc8c8413582e64c0c35f8134896f13f46004173a65e19140b984b716ba2d4c59f8b49096619cc55686bf164a0b7453f44b7896e2d0c5588b4f1656124c16e86731c1512de9a087b9168e2c845548b3b05ba106424984b719f6336c7c9810721a51ee635f86730f722cf45558b2309262374317888d16a91ee633987b9163e2a9c56bc6d70ffa0b747c58ad586de2a6697492128f7312cc33986bf09261ee456a8a991c1e2a9256ac6bf1c1e2c7254cc8dd1f062a26316854525bd29fe36b8f830f0a151481b838a94d70b7446e8f8b0c5a0dbc9094a5f85ba2982476c2dd14c523ae23e843691bf0b7440048dd85ba40ea448cfe10a1d223e24987628c8b350c32247f587220b7456e476980a6070a322c1730ed21afc98191910be617b433a888f0dae1ff4448864517b61fd45e146458c8a124c3218f670c5e2bb2448c67510461f644488a5f0832452c534489190461f6436b87fd0c8a1064249914b1ece2882322c64515921fd456b464585ba3d9c32284950c5e2fd2447c67514d61b5c3fe888f09263d9c511488f95b24c7c5fb482585de4a323fac62f24a51fb616e86448ed305cc8c886bf260619d42f985ed153229fc3b486d70ffa382c32284910c5e303a3f5c6bf06d2) (q (ReplayFast.packedGroup 6 0x2d7601a803316b92d561b5862516a94ba607e829a989f16742f685c4988f08441658248837f4c740eb81be809301240a24c3b988e30ec2788c4e8027004c00c8d50a5cf12ec27352d58a56149c18dc39d0635497e310925ea5a30b4c1274d238a623d7a4a1cd230ca6250a691cd230d0d440e02c9103046937f609884f31bfa2d3c0a243ab8cce149c29583ab06354b2623e8432a55b19ac2734941a55a2504278893ca55b13fc27c8ade8fa715240ba871d0fa51ffe32187ff0b654a9e2188524a547131c2744b878b221f6c3f88b870b6944ae7da912aa53701645d452998d861a3a5fbc55d17ed4a360329333023600da944c5cb1e6947de15891f6a507122423a84e484db09b41308134836706d40d952798c560b92861c05b218549d62ed8e76a4db023416580e4a4d7119c1ca83e0843309d413882190c2d499608d91d4a4bf167c30c51ed8a6247b292bc4b90add494e1b784b8a49f03bc037523984f6025291ac6e900d948862d28ceca4333f740cb520b86d20d7a904c4170c2d48063098434a3d304cc86051e185e60d3a8ecc4c30aba13b28e0c66906652e1e5c3821d04a60a8a5dcc367177146c633e9008a33f33b413492c899db1894676519b8bc62c128c2c46123090de60e583788c9b184c326519586ce47828c9c0eb2381463620392188aef03dc2bb4d198d7e3462780c52f1e012ade29a8ab69efb18a47be513b8cea49e289cc301240140fe02e903e9f5f03ec7d7406b8e7e1ba403580070479280e29b8a029a33346435a50f3809201e2877c63d0d6d43ae099907aa1a7015c1e650c9820a41ca85fcff3214f3f7483d43198d6e0b3c18c8361024206221c7c2dd071d424e179907f825a43ba81bc6df1fcb0dbc7f444d1896604bc2688fe51fe53fd61648f2a9fbf013403d4fab9c9a0b9a6d8c08b011236c27c4c15909d233ec2734f8382b20cca5b9cbe1248d2bee04580890192034c57d48e18cd60cc21a3c3470e3d0b8e29a82e290a3214427d84ff108d2146428850111c12c0e25984d285c72c0c29582e303c203925b6cb7316d93df62d182290b893dae06792389ec307547fc4f5b85fe3fe2781c03702fa4cca142c25705093c062a78d3e9dfb464c6934ec384a641da75dc08b011a0d8a6dcc69d038936c606480d326412ea60478ba89b47368c77e8db905023b0a6d1cda304fa0a0c6d84da39b4609fc75d4ef186860cba776cbe10da12ade0bf8ab69c9b0b0c1648618984f167c2e28059184d388610582768c8b08343224bb383be3fe25d4c39d006d2e9e5d38ba909ea2eca5d3c4f1174d38466f18e2102bf057c6974e0f859a09e25b2cb65156537fe300825a9ba30ea42194b73a69a13ec5b946d98db20c226e0c675246936a6168824a9a77043c76c90a706f133ee24083f299bf0d244904b798a6a132c0bf8b79063614aa5bcc5351606149c21a817f01b905ee0bd852696e72dcc5ba84f116f1336e7b08a7a989b2f843364c4b807a01b261fc2f31fad2e9e27d8ba6986f3c64764827d1e0530b619084e896cb2c6c12b8b6495972b3c2788aca984f167c30e90a30b892f8617e8be0984b014c8644c2195a62bdc2778ae697fb03841f94bf789862c0a5f0c2ff006d129e23b84a6960b0b4c1254981960a260427f8bfc960b13e42788982800b017c00249ab960a4c7225bd359135612dc61c4bd5a28e2f4626382ff0cd92e3e29f8f69006e04ec26d4b8b815244425c4cd4b1d4237025c0c4e516f719ac1974b6da6aa2e125b0cb6117922f5c2778be296c34d3c27a84f117892d76182906096b7015c0a24b558a7649aa5a7c11721e52cee06880e103ed2c26091866c960b076c0df4b038a6a149257dc1f7037507a60ad81e895eb19b408e84e89577080c1bb4ab999be382a55bc4cb0a4d2ad60ad84ec955b0dac2cf862504d2186455681810a6a482c3598360955b167c31282690c32187423f91730b3e1894134861d011e18641b580a90a820f1c8a4842905520b2411482eb0196040c01b817d03812aae29d81bc93b305a41ab84b90a2126b64a88501166124ee4d684f509f224ea4d6cacb0a0224f2186c1350a76280c09a853b06d2154c36f8eb307060e04889830c92b746c4184494f89d205bc27248ad85063a82186c6c10a760c3444cc5830b16155c0f54897826a224e1bf86de912318b478e47eb8d86154c3f586de907b106433889d91e391fae29d92150b0e07b476347e79122208a251c6c30db9126e1b4838302f20d7a18cc381262e0d72186c4a30936039209ac30d026a1f9c3f58c4906320bec8068b8c8feb14fc26d4319861a1f9c09a831916b21fd429f8c2c8f971f2c7b747f595562e323f3c30d0fd604d43f38c510fea13fc4d647f5826a1fac18687e718a22d8441e82fb0fe920f63f3830d026a2d8418c87eb18a22aac3fad2f7172d1f9e1b487e7063204d418687f51a864cb417d830306020bbc335853f0cde20f436b8695112e218c3c2876716da2aec5c48967024e0e3418484ff171e0dbc944839102d2194c32a88ac907b19bc44c8ef116111f9e18c8aab107a04d418c867b1a8614fc3fa830d06d212ec3368b7b0b1a05a433786d70f0a204c449889716da259c27f838d0fce4d6c1c8836f0caa2aec456c27d1605225e178894e91272e247c4899e907b0c6455587f50cde0c3409a8b091de2) (ReplayFast.packedGroup 6 0x4f6c6b854158bb6092a109cd611a1650641094cdfa812359237dcd6b1ace35b4150827d1425084e6b281d91ae2076c6bd81d51ac6084ca0e8d7f08e20b0437d80ef2829084e6b281d91ae207546b182130422337c6b5541f819a06c2a0ec0df27ef4fdc1254cdf86ca337a1f3c7130f360f9aa0dc7d70f2d5066767941783ae3592a0ad0b71ad9504e62380851ad5504614582e68df7044404181c701be1beaa07c3110491503607890c2a18b171c862540b82061d3aa04cd7d01fa06c2a03c34902ed50160e7805d062a407c829903d20d60054120501f801e004480f5403855a0b141638d691ae2080c18a940184821c3c7ea51c59afe038c067846508de11c42358d771ae635ec6ba83ef07da50042d291c51d9950061f68fcb0a9e3e829ffcd61065a35c29fec1ff056e08f29fdc1031ac94fe60ae8d6085d307440e68d611ac60ba46b24375a7b60dd49fbc5d91af94fd66bb93f3880e35f22f0c5e10cd94fc62ff8278a7df021415c90529c97418472553618c824d829f6c6411ad94fae07e8ea51a164f8401f93e2a7d3102c6be53e78bb635f29f2c6411aed4f8e078806ea7c30fdc6bc53df864e35ba9eec46f07cd4f6e1918d6ea7b3101403e51b3810a46ca373c6e71af94f5e2e5846f20a241ac1f193d5803241629e9c0f3057e0fe425a52f788924bda9e8c5211f954f3e0e981cb1af614846b153cd9ac2138c6bd50d19ac23b3c86853cb9c4e35ba9e4d05107cd4f1e6858ec787f635e2713cd65211e046c7138d631ada07340e58d7b1ae23b1c3598ea5278b19046bf53618d6635fa713c16b1ac6072c6b28d7102063b1a70ec77323c1373e20191e69b2f0dac04e81c4896f12dc4c0c98126c2244e28084fb1325243e487891309e2246a6c2cbdf09e22f4a6c0cd971bb5349e26e8ff695533a4c69381631c39272e0b181651b9d27264e4828104fa36124e4cd8104fe389a49ecbd713e604cc596493797c20cc2483c907126e272c09889c8926f04b40978aa8920f24f44838133126d05ee29a817aa7874e2463353c18cf244029dfc1ad277d40860749020a77f013c0a3538980a619e433d9388a77b015c0a35389873a4e22641c6770686320a635c91f125204cc4824c5598d607b462a537d86860cc2674c677067633a2502c05326f9245e48b8a050262276a9ddc1e10a2e062a9dcc66d06aa18728cac21d23294ede0908186942b28ac50a8a668897112c28a9310a76b008c01a83d0a51f04cc9478862a767124c2b953b18266218a6cecd9d1bc548de0969236a75f0b749d748a785e6229a9d7c66f23414eb6044808d21394eae34d869d1b61379e140827f1bcd3e1e3158f86a2ef023c0469176a1c308cc1504fc7a0a249aa69ac6270772408a689c2fb1d753446046808b05f63f1a687cd111a6a343c13e8d129a6b09fc1408d349a7b21e48d64d33811a022c1bf92b8905320a4870916e9a23344469982831a794d9e2d293669b6f189c6db53a99c1a3e9c22d53a7806a00cc182536d8b3a4db29d2c59f006609a41818ced00ea3f1c23f818508654e8e046808f00e94e861348367232a4e7e15480f901594e762ae86b4a73719bc400539398de4e4c6815397a136203a9c8c3f9272233da9c9c3f919ed4dee0c8855aa6f303c40778ce0a5d304340a94fef8cfe3fba893c059224e0f4254bd2d7152d467633c86770bed323620385fc83db19dc0f688378686327a0f6c837191a13e427f8165233a03f497481ed26f607ba974c67b1509467641b81650cee0d0c62f4c8d82ca05848ce81ed0cee0d0c6468c9f25d2317a8ced39326f107b633b834319d2327c62f81ed036120de41b8677126920de33d892909e224b48ce8837272d4e66871926aa72f1a8436f8f1d1c6e40cc16a937b21914e560ad84e6a72719dc27c8131025e27729c8c05926f94e3e15f82b119c94e360fe938b856208f27cbcf9724d54e2622683d2a70f115437b455b81da49ac21f855aa70b417c04b5383839e47329c0c103055531265068133187130f661e922f189130ce27a8c32a6ff30349178bfe986713ec619537d8cf219ec85e537b8cc6076c0eb84e6986b30d427f8996a6f319dc33d8b51133604b450349a789e213e44d35377940e04c44ee4837824e1a84351867b264a20da8cec66323394dd631285a50c3149862ae9260a6e716949b8c6350c314dbe33d836b0de94db662385eaa6d7088c4a1536984ca3f1a9b3c6350bc941f6011907ca6cb015c6e653638c5217129aec6bf11192dce5b980369feb12147fa535b8ace1ae22f3c6350bcd4d662618dd08eb303bc15781ff007e09f4170875904494d5e35286a7038100a601a802d0052008c1b49346a6ab19ec29886aa9c0f014470353539b9a4d4602b8fc8a69f015c859529da53a0d8a8eac62504d20d841ae86690242475430e53378ce619d44a84d97a66e365a2c9c2830032002439d8733044e164c83744b588de12d29a6c0e900dd2c06580863ea6930b3c13c53458b0604142c3533b8ce61b5a99bc1931ca54cbe54e8a3d0446289239ac04305061cd48c9532b9fee092a994c031027d4c8601d8094a63f2d3c09f4589841e162298bc11102e94c567e18270a62311f48b953099f861ce2981c39508ce0f8a97cc03b00d94bde2399210a5d7008497552f185f20d3a976c0850106362a975c033079d)))) (q (q (ReplayFast.packedGroup 6 0x2d40e681cb1af635946b8825d28120b446bf8d0b1ad2138c6b98ec709690546015802702aa05440728d651d4a0c4c6bf940b27d90c5e2e386d4862700cc08d811d023e0544015802702aa039463a93f71ad235f483c93c701ce0c4c6b8805f1ac6020c060866d0d6635ec0e690f70fae0c5c6ba860f28550c5e0e685090a9905469fb8d690d760c5c6b5811b1ac6047c0a88d73090211ec2418d7b0a5a35d46bf81cd0a1218042108a9282a305446bb93f71ad21aec18b8d6b08ba017c08d8d63010603043a58d7f090a11fc6bd8d75039a4f84873474b8406117408d8d63018241642e5874323661e6c0e6874b1af60e5423e8d7482a31aec18b8d6b08ba03441898d7127ee35a408d8d63018200ac23a815108ee35cc6bf8d7b0b9607348d946bba7ee35a408d8d63023e3db47a78d771afe11d423b84731ae635ec2968d750b96142466f8d0b01de35b46b28d7907f62024603849d24390c5e1898d71062e35bc1928e26862f11749fb8d6900be046c6b18083018243dc37f90530e0240d480590510f4a0c5c6bf86bb08f611cc6b98d770b964f543a5c45d27c20f8a35dc11b1ac6020c060845d27ee35a402f90f7206a1c043d283171afe414c82880d1021600840188d75084209e41a2916f1af6120423b8d731aee172c1ca90c707c6342c1fa8078884335d46bf845d0106030402f87010f4a414c82885ff1b9210842848d7b090211dc6b98d770b960e541f184910839108622e80330042108420f8395087a35cc1e78379880635f218bc45d021600c4241848508fe35cc6bd8d750a1245bc1ca93f086274fdc6b4805f0236358c041811d0182042c018836f03961d2c7a786bb206a0c4c22e8483090a11fc3808d731af635d43d2850922de0e541a48f5d08410c4e3a5811f023a31d48f986bb206a1d2c7a7811b1ac6072c1b793f71ad2047c08e810b006600c49e3942d062635d4a1382731f6a35ac2839406862700cc3a58f4f0236358c0e593f71ad2047408f93c70d761df481a836f021600c46398c75157609cc6b5834906f219b40bb8317062616342854abb80be31d42ff866d0c222aeaa16c74b1e9e046c6b193f71ad200cc08e811f278e1aec81a836f021600c463a8d7b285a35d48b783491ad63d54139542d9ac6509ca15c43b086a50a62998526a84f017c2ff861315772aec6b553c798ea4f1c6bd84691aea349e693866ca78f31d42718d73284e119c6ba46bb8e963d3c08d8d6303964fdc6b4805f0106047c08e80c1006643dc9e38d7b0d7611842718d728d7700cc08e811f0e96046c6b181cb010603049fb8d6900be3d3c87b845d0e7e0dbc0188c750d7635cc2338d75284e171c82a8d6b0c2609caa13c63f2837183c33646bb98ea1aea9e3cc7508c611b46b986bb8d764fd48bc4f4f804e00ac0aa80e71eda039423c8d768e97046c6b193f71ad2009c01581551afe1d2c0738f6d01ca35dc23a847708e635cc6bd8d750a123d3a7aec5ff04e635aa7a7cf65283620aa3a5cd7f0236358c0e593f71ad2017c04180c10e96507487b90530fae41447a78d731eba3f7e1fa8fdf278d3d3e08d8d63039600cc013802b02aa138c6bd8d7910563d3c28385091aee35d47d384991f291d2e6bf811b1ac6072c1b793f71ad2017c041811f023a03040858033006231d433685a504e635ac10183490e96097c3008d75283a43dc81a81770a0e3ed435e541d823a046c238846f1af63f3c6b9474b81060304085874b20ae40d4850817708de11ac2838d731f9635d2139c27922fe09ca9fbd3df27ed4fc6210834527e1506663a866d282f17546be53f780620922060c0c1055a00c412480c127ee35fc160941ca7ef0304156803127ed4b2e2ef866c8183009c0158d69057a0ac46b88d6d01823ce46b251f3a0f235f2060cd69057e35fc23f8d75090635cc1ca84851af60adc6b582b11ada0af46b880c1017a0ab408580310c6e09cc13c828b068a0d646b38d6303fa45bc38f86cb007e507a7aac6110cd9349e23f860f1ea930460e98e27064a35c21f5cc751a4e35ec10a8d790422008c93a8d7f1ad6034423d83eb1aea187c3008c1100f2342a608c56b07fa3c7460851c785fa4b2c96950c588ca11bc2358d771ae635d40478816a10b119416090529b8f35c40e98d7b1aca040c6b881cf1ac2072c6b1811b1aca05547138dc7064207dc0d1835d238d41ce1649072901318b46b485c71f320b94161827b26ea35ac404860125ee35d23cac79503a635c47ff8d648f2b0fe47b6846f00c20aec042879f0dc642143ca85cb1ad2400c3628d668f2b021415d846f00c23db43ca508580c23db4380879b218937fe15d8dfe86ef0ddc81fd0851ad10dde2e384611eda01840aa85cb1afe1214164863f0d6617fc6b880db21b203946b5808b04060ddc6b14e83a7ce35a2109c6b31ae1071e805916882ab05546bb81c708c635ec0ed8d64838f35940aa8d771eda084c6b481c72812075c0ea81d91a1635846b18e831ae2020c15e8315283240fa7b6c0f1283d1b5673b8d7c82ab35f40aa8d0b0826033403e415582aa35c40ec8d6482ab0554a0b8d6082ab50641098d69062a071c0aa87112016084c6b48315038e037c8d391f31eda03bc6b38d6b1ada0a2c36a54259f8609e2a11c44909515086077941f9aca50246854213a82e084ca0f8d7ca83b) (ReplayFast.packedGroup 6 0x20c0038d7300ba030422e847f08f21c046ba8d770f36031205cc1011afe05446b081c90106001c6b9805d018235b4a1084210e021e6c05c847f08f235d46bb80c5872a4f841f040b99ada50840a88d6103920304041805d08421c043c090a120ae02e46b480c5062a35c4188814d020235fc3598d7b0d7635ac05c8d69040605446b081c9018200cc0aa854d0a0e14246ba843b0bfe437412f46bb82a235840808d7f1ada031405c8d69062a35c43598d7b28420724060808300ba108438087810066153428385091aea184c21d442182a2358405c8d69018a0c546b881011afe001c6b9846d07bb1acc6bd40c59ada05340038d73004e00ac0aa83dd1ada508406243dd88ba118407283139d4a35920a6d421020235fc05c8d6902a235840e480071ae60304085803301c60b541678d711ad60c541a48313018a05dc23385071aea18e421d4101817235a40a88d610392001c6b980c10b9611bc0a683dd1ada508408083150e4635c21eec14d000e35cc05c8d690b9605446b082c3280635aa0a6c0071ae602e46b485cb02a235840858027005605541ee842101ce3db40a680e51aee0c5423b84731ae235ec6ba90dd105110860038d7308de02e46b485cb02a235840e4808300ba030437f870120161e6c3a54101800e04046b943dd800e35cc23780b91ad2172c0a88d610392020c060810b062240f40a6c0071ae605446b0810b004e00ac0aa80e71eda03946bb847708e635ec1ee8d74817300c405c814d284247746b6414d82d202e40a680310daa03120a6c0071ae60544018846f1afe0b4c2108250817300c405c82d127b6092205cc0b91eda50846bb8d6d058a367a05cc5c71ae235f42ea85d90172001c6b98d7f020311bc062c1511ac2020c0e4810b018240f205cc0071ae635fc23781511ac20724041805d0182042c019803106221bec6b694210492311c850870101c635ac38e879b069205dc2838ecd087635d41ca83e880d711d46bb400799be342c08085c7000e0c440a88d61018200cc63a80c51ad20c546b8806b016a07440e4814d1af6358c24081210246390c6b58203047a40b437186bb00e501ae0628d69018201ac08085c702a2358400383151ae21c8c6be81010ba6001c18880330042009c015803102aa31d405c4723858e0b346b68d6b284246ca062d3e7020101aea0f81511d9e01aa05cd249071101ae05c80c50202171c0a88d610182042c03590668e1f35c474c8d6a82a705446b08027005605543874101806604041f9815327e91c3e3c781071ae2435418a8d6882a704040a88d61004e00ac1bc8d7b02a6073c6b28d711e724d846b6415380661c3c6858f6d02a611946bf8dcf1af91c3e01981010f490de626381510a8a139a0a9c03302020fcc1fa81511ac20304085815320ce39bc7e080032469054e0a88ece820305446b080c102161174240847b08ea35ec6ba8d7703a2021c7b68e6f19be3b3c685400782a23584060810b000e1174240847b08ea35ec6ba8d7703a2021c7b6903c800f00841bc80071aee054c0808d0a82a71c3c6b6942100660de41f985c702a20304767815300d73f040358e828e1f001c6bb803306f20fcc013802b02aa1c3c083881720e643648e2400780660de41f985c702a203047b68d7919be342c55d81531d9e0ff46b687111f821c8c80586e91ad201b40038240957735e406081530e223f0480583fd0dd22a4c49c8d68952749d46be47238062055438782c50e452026404806e9273493c404c0070475054e0a88d6102163b3c0a9470f82a2358402e80c1021600cc40482c5058e0b0c6b48d711ad6073c0428fd320a63db46bb93f307e6171c8b3870f22d12026013802b02aa1df69fd80e48e4743146bf85e304951bee1628031281d1b9e060810b006240f436ac3110499108617f924286271c7c835820304630c5411d41518182042c0198c750236047408f8d630106054418984211afe0b2416a82cf05a635b46b88d6b1ad250841a4805f046235cc2718d7b1a4e35d48b78469204908c60a884211afe0b4c6b482cf1ad6080c01082c91afa046c6b182d51ae20d2408e83650626047c085803118ea1bec11881770e4642b412c827b1e4108c60a884211afe0b4c6b482c91ada030402f94210626046c6b180830a0e08c4850846708c235d47c68d76846305442108d7f05920b5408e811b059e0d946b18d711ad60d2401082d31ad21bec1018d7d0062415c12c827b0b8208c2210c6d50e7605442108d6d058a35a41618d6b04061b9c82c8d728dcf05442108d6d02360b1c08e862d1f9e1af236ac11b1ac605442108d6d058e35c41618d6b06920b146b482030626038c060810b0066415c38e825f02ee17fc3008507087635d2210c4211ad235bc08e811f00620c9ca0c824c88435084189815101c6046c6b18083006610846bd84710daa342c3738d730efa171c3d2d3e907e51df63738d732842033c8c18d6727d243f2373d4210b96460c6b386410dce35da36ac31300be046c6b180830182414c82886ff20161b546b985cb0e97462482c46d58626046c6b1808301820544071811f023a00cc63a83170d770fd44178d7c862f0c5c86b4421a83a508401084211a1619046be89391aed1086189805f0236358c04180c120a6138c6b98ec727ad0c4e0a880cf0236358c06080270056)) (q (ReplayFast.packedGroup 6 0x554231847108d235dc6bf8d7505aa41120a6c0651ae6138c6bd846308e205320abc4730ef905462e5815080cb337c6858ec700ca35dc03580c11ad20ac466f8d0b284212d40a8406587ae01ac0608d690562337c685942102aa4f4c1bc83f908c235fc0ab8d6b011a0b3c07280651ac20afc4198292857f073c1708d7082af03046b48cdf1a1601ac9e98d7f07ae0de40ab8d7105aa0afc1708d61190a022c6b181cd07b90b860e883dc857f03046b4808508c2337c68583f900d60ac4a10829380b63c9a0abc0c11ad2080c042846119be342c1fc806b0562508402d8f2708c2337c68583f900d603046b482b102ae08ec3a1902d0dc6493c0048e2e82af073c3a540c180d603041698d7f27ca055c2068d7c84b3021402d803f04fa07fc03786e30dd641b43ae8e45212e0b841b986310f3d055e6be8c7502ae35cc2ed8fa7074e416c8ff8d6e82af03041658d6b010a0b446b882d31afe0ab4035942119be342c02d846f02ae35d497b839d08923e342ff925f079e4f3c02c86ff1ace42b4722415781820b2c6b582d31afe1804071806b19be342c12c8d671fbe055a12cc2091ccd03060338155018235dc8228d75052609646b94293818235dc033815508ea03940178d7d0bb6101c7d34259818235dc033806b19be342c0aa82591af611dc93680e51ad6054c6bf860105260fd40ab8d671f4645dc444429399be342c763887684b3337c6858ec708ce021c0608d7700d6508466f8d0b02a635fc15a82e90d9a430c2e3803f1f46359a060cd7d00d603042ec93c4818303046b9806b05b205549f6824b0daa458a060c3eb0bb60554241916280d735b46be83e3018235dc0358d69058a176c35d406b818235dc7b68d6d07c601a403581551ade0a4c86c825908ba120423d84831ace35ec6ba8d7f03fa021c8be82bf20161c8c6a842939ade03046bb8f6d1ada0f8c034806b1afa337c685805b02aa35ac04282b720aa41ac80586fb0526039422e84810dfe35ec391cc1122da3582149cd6b011e221c1498d748df735ac0428f6d19be342c02d82c9058e35fc6b88dc721090a4e2e985d70c3e35fc300888884b31bec6b640c19ada05546be83e308ea1c8c6b4806921b235ac1018407095a03040a98d7f231a01ac17582e524f20b1c13d8d7105261cec39f90570fae37fc12c8d751ac638346bf85d326ea3a5c9e88507105635ea149c2e527fa45a46b38311052632c46b74723858a176c8b143e3a07e35f43a3872307c635d43bec40d28450f8e6b9874702a635fc237806b072a3f7c1f1879320ae0bac17282c304f635ac1018dfe8e970c449e58d608e8f35cc6bb846119be342c1fc8f6d0e4601ac02d87471ad60bac6b782c71ae2371c9e493ee8e8f055406dc0db21b11cde1fc93e280d735f485d8d7f00d635a42e58d730b8e39dc391c0e305d51c469cc806e86ef07f401f93e3044e1cdc375406b858a01ac6cf8d7680d7171c8028d6b02aa42ec6bf82c522c601ac6b98cdf1a161e541bb8d7a80d70b1435d806a8e0301343e846fb85865042373c04d082201ea1bccd731ad20ac40308f6d08ba19046bf847f090a35d46bd8087072a4f84813800702aa07446b28d612812342c93587990f36402c376837910111b566bf847f1aea12146bd93e1072a021c0308f6d08ba08446b582af204e0ba617481d103a64ffa35dc6bb090635f41f5c3eb28291aee9fd815522c515362408a92884300fc073806e86f30c440ae4249873635f43208dcf1afd071e6b081cf21a106161fd8d7308ea39da0abc03f056a508425a806f1ad21b8c033906d02aa0ad472284b51ad649b46b441538c5a0546243814d98e641d2062c39b1b9d03062548539095902e67fc8d62804f001c016801f005e023c6ba8d7d08ce35cc2eb840722f5001e63a8033000e35cc05c8d630242048c013845d08de11b42338d7f1af635d4290941b0875009e013802b02aa0de46bd815302ae35fc24280e5062635940038d7327c2055c6bf83791af6502468581511ac2030402e8153029a031479381cf0425055e6b2815302ae3e646b64157800e35cc0c28d6906f235ec0a9802700563594a0484891a164f4c6bb4153830a35a40038d7302a23584060824902a610846bf85cb280a35c416382cd1ada35ac32090551aee1d0c3cd8f651f1a35d20a9c0e3030a35a41bc8d7b000e35cc0a88d61021602d47b694211aee35b40a982c90586055c6bf8d6b0e22172c0e34421830a35a40a88d610182042c16a82cf1ae235ac0e7831521c909260c28d6906f235ec05c8d6302a23584060810b0a4235d40438249084235fc16a8d71039e433a210c2490172358c1bc8d7b0a4235d428381851ad2001c6b981511ac203042e594051f3635c430082cd1ad5092607183791af605446b0810b016a3db4a108d771ada054c16482c302ae35fc6b5870b0f4209220c2c1850172358c09181212831092605c8d63000e35cc2838521105a35d20c2c185058a35b4a1081511ac20b446b881cf059635ac04286e6830b02e46b1812300660084013802b006231d4124824b282e31320a6c027005605540738f6d01ca11dc6bb40c58172358c0198031010a021c6b580c51ae904063099348818b11fc3098279030a10ea009c74700260fa205cc0b9020235fc013802b02aa0b247a7877d020235fc0a88d610392) (q (ReplayFast.packedGroup 6 0x473261ac0f70ded30462008f248f0703dc8eb405580aa1e0a5fac057027d2fc613f9320979f014c1ce844d079d2e2e2399422968f077c74c481f859e184c40f4b3d827a04ec455424f85a2093a570c66f1577202c36b87db1026355c3434a938aba14c48fa92851a8d27261d08690938704d43158f848adb1b5c24a87df20ea2b842b64299853213a210dc2450435269e29c81bc8fcf05b43f343178ce60c5a4cbc3ed1ee9256e3158d36907319e441c495988f2030249cd3450952160a26ac13309a9164e0998196844b11e4256412b83fa017c141804301021cec2c9905f0e661b24886822505ee04ac4314917865e0572217c2e3085e03940bdc55f02f52226338867317fd20ce2d285a904f11c8e39189c91b0520c625e88410cf642cc2a78f01029e4d3c08a8eb325ee139c14b9019054a139417d91eb1c1920b608181f6905713a4089894e905309bc10d481786620ccc168932a84a30b4412848098b7e17e23e5c4190f96180a3ffc6731b0d0e8625d8dcd00ae0f3c1d0839b09ca13a40f291e324351f763118f848f4b1e9450c47d78c5a190489886bc8f4b13cc48e47998aba130c6e247958cea2cf23c7c67517e11e0633a8bf48efb0bcc4ad475d8bb24b422abc5570e9718ec35a4747830e06340f085248e7f015c93783d08e4702444e48e25050638ca387c2d121211bfe0678f568df700c401a935f1b6e0f4237ac9170dea04bc09989588deb265c0968b4c8dd744dc35c46d588e610ca0fac0c901a607d2366c4ef0cea1aee24a8e9e8cab325c7f94631822a0622300c11503aa06222e5c0f7015b013c05645a78ade1f74286454d8c3a0aa423f9174896b00d41388277059e270a241c3590a3d11be025807a88431894134836705510fae33a8f8a87cb19546c343e38b4e0fbc2f243dd8a0224b21d3ca8d06eb0dd41bcc6df06de19bc7f443758caa280c5e7901514062f3c27c897686e746ec1ae4317825e361a18ac033004a04fa189c12f0262275a174c2e913fe04b45a342e9825e04c44ea42e195ee124c56d42d5934e30d215fc08f08fa3c8a034c0691b76369413e8db2852707847fc425f85f63d6a124c5a50b3e17d211dc5ab20b502e62c787fe80cf019c05c4231820e3e82109c2f120fd071e316925e830b47e496a41718c4a09a430e415588563d2a0a9c6230c5604d20a8c3690cf61bd20a6c6731efd032e3158b8a81830b54797406b889a4b82034c0691dfe0a047624069850609fc75e40658d3636e2013c0531751005607c828d1e3d003e311834a800f0d6479d82ed1ff214d46cb40059aca001401381031ada0acc6b882af1ad60ad46bf82b106ea35a2002c065004e039c66f8d0b000a3594752846308ca001c6bd8d7f1ad2071c1094007800e35cc231854d1af5001e0138461062500160028d69000e35bc1918338800b019466f8d0b1d9e01ac6b68007001e001401380651ac2359475281d11af64d84003400580d635b40328d6119be0014685400f80ca358401380e719be342c0428083017635ac6b191d3202d001e01380e719be342c02d80651ac235c40e7800f20a641ac82180071ad20c54118801522cd001e00380651ac235c40e78cdf1a16016c01380e7001e1e7c37180cf1aca21e40608d66801f001c0328d611ae2003c6b4831510e5003ea0980079ae2009c0348d69029a0c4c00380851ad608440438d75004e032c94d8d67001e0c440328d6119be121c035810901821b8c38491668183009c06880c0829b05341898026829b01946b081cf19be342c02d802701ce1e7c37180d1019603240038c75090e01ac0848d6f063e02e46b380c1a7d62a4c6b940b98412392a035d3fb004d01a60328d611ae2073c01380e719be342c8d38cdf1a163b3c032c02727f601946b98d6d00d209246bb4069804e04146b240659ada01946b482b100d21b8c3c8902d1fbe01ac0a8823d00320f92035c0690dc61e447ef8d6d00ca35a41588cdf004e40b40038d77021211841f0801904760c448474069800e05540ae8cdf1a1635b40328d69004e032c064800718ea0c440348d7b09be35e41fd84211ace0a4c1078e4a80d30ac466f8d0b004e11b46b28ea527c21cdc49c80091c5e1d0a032c00702aa4f7c0ae4027804e35dc0328d73049201aa013c15300ca35cc01385c71f21009e0a68d751afe01946b9847502aa01a415f818505c23a646b58601018235a4101802700d60ac400390550e76415c3d0825f068a12a421e841f0a0e05c405c4185829a35d404380651ae611d4013806900d603046b482b1284205540c291b305d21c3a0c2c06b018235a41589421029a35d40438cdf1a16009c0328d7308ea0c5c6be85c7030a35e2174c02700d603046b482b12842001c0aa883106220c549fc42e19ae2073c0e993cc857f01949f98d728527001c0aa815d064235ba0a6c0651ae611d43be8d7c804f01946b9814d1aee009c15f8d7f08d635d49f98e0c829b0a4c6bd806b018235a4158942119be342c0a681c71ae201946b9806908ca117c6bf8d75011e097215fc15500ca35cc03480271afe11ac6ba904508ba01ac0608d690562508466f8d0b029a071c6b88e992389009e1498d7b00d603046b482b12842337c685814d038e35c40328d7300d2009c12e429380d603046b482b12842337c685814d038e35c40328d7300d2) (ReplayFast.packedGroup 6 0x2faa2b8c69d0d520d9c1b5814b031a0ffc26883530cea0af45d08975025a1952268c9f3057a27b21ffc36b06a60d9c1ff84f312da35e44dc43ff86d60d4c33a8df90882242c42543538d3a1aa41b3836b031a0d4c15e84071ae60ffc2b842bd857a1a3a1ffca35146628a4518891f09e6134215ec4bb1b9a0af41ff8315080633ea2b8c36b13690ffe25d83fe86a7101c6b9836b02960d9c3548353163627745ab816d16be161c3ef8571092a124c59c8b45076e05345a84587963627745ab816d0e4e1f1c2c38f07024e37345a843538a8a1a740a58d7316ae1ae41b78b2d1cea0d9c58d836b13ba05b43b8834f0ca21b5a0c6c14b031a0d4c51e44b983c2062a1a9c14b1ae60634366869d04f619d41a98fa917ba0bcc0b686e117ae1d641a7836f09723dfa3acc7770e5a164a370c14b031a09ec1a98fa90d9a35cc5ee816d05e6101c5f186750d3a203441187cd20c60d3c1b786b90d6e151431686350a222fac20c8bcd076e44545e4435386a6052c0c683671fd6296a1a9c67502960dac6b9818d0d9a0d9c6ff8afd1b9e389a0c6c6a90d9a25240c683530dc20bcc43181270266373453046e182da19d471343ffa6a6139a1a9c3671496101c1b38a550d3a063436e83670cea0ffc526418d86ce28a44a486cd02da1a7436e84071ae60dac1b386a90d460d4c59a8b1d0dc22bfc0c681f3129a1d64279868f166212ec6e6890905791d660b68e5886a7252436684071ae60dac1b3869d06a61d644468b268eb30d9c1b58d73080e1b3434e86dd12920d4c4a9868f0bda2d6427e895686a705b4354869d12aa0d4c51a867107ff125436b8fe9234241d43ef836f0fad0d4e3478671164a13bc24a8b210dae1a544038e0b09760af49a989910f3a1de43f283d705de16dc1ff875906a52556515869d0dba254e0b686e1144e06340f98e588dc30dc43708d70929335cc53186cd080e35cc1b38a3312922a34096869d0dba294c539907b09fa1d8472549499ae624aa366c36b080e27041b589b506d6052c4e3869d0d520d9c1b586dd136e0bcc4dd86cd10c64b744de490980ae37141f88d7e8b330e6c6b283f2862712cc2cc414b82960c4c3f0c66f24b51c5e1cd8cfa829724246b983130cde0d9c0a589490caa254a0a5c40706ce1a744aa8b17161e13fc0a587870fc238ba0a5c367080e255458b84ff1ae62c5418988150e2e1edc342816710b62c4433e814b162642d458c49559212101c6b983130cde255432a8b5292ab24246b9831309fe25546958b2292ab19bc32a4909880e0dac4eb895509fe24224aac36b080e1a0c0f98e2492a3105c4a5c635069506360c68123006635d2189c94b06d6101c4f28dff06262c844a884ff1a55252e1b5840713ca37fc1898683243e2554695894a92ab2794341836b080e37fc189921f025e34ac4e8431396920c4c4aa4d759ac2062c93180e103c22ad40ef8d7507e537a65f080370b5a486a4f2c9e506d649146f48dff824e37fa6f4ca6113cb2794093866f1ae61aa46e68e83026637a47134e978bde46b2741c36b0d52049c6e689bd080e0dac4d489c09c971f7c3c28e2f9c5e0e32719c5fb23f138be929856e9a571a743458d2b10360dbc3f192569c4f46848588695191e0b6410e872f04a60a8404881989c4b0d0c7494dff8d523732588c367080e2c5c5888495095d279699a86a906ce0dac20381271b9a294427889e502662c5a6f4c16d15052bf658d8afd13d1101e20383670d521a742a986b92066076437545558aaa4e526e7c16d186204cc5ab458796ae3fcc4ee440786d61aa434e84070aa6161c6c1815b03b24ab49be440786d61a7435186a90aa6160c2038586938b050c9a7813e880f16144e292ad09d6360c0ec84069b8f00cc01281469b8b2f4409f4dbb99f646aa4e2c58703ae360a203d299242a0e942038fa70bb627126bcc16d026635e26dccf7d228d1d7e0b6875f20f52d9e7ca8dd109d124de06a8be1126d2bf60998bb493bf2bf44ef813316cd356602c85c11ab111a6041850908d21bf249bd031126d36ce0749082932312ec90d85d309d10ba617489910266254a6d2c46b2079361e1fa806e9b074d140f785869aff174c73b49598d7238dc4ac90329a9f0e343c287870ec220546a7499ba43241ea4aec95d26ee04bc0968b5092bb266c48d813312b935c61b892f09ad71aa434e855d1ebe1ae46b58d708e0f0bcc3834d7d82663faa6bdc6730cea28c26b9c36b06ce35ac6b94d758d46178419b4d6b89861aa4351869d0aba4e747af86b91ad60e14292847f054a183c6ba84ec9ae70d9c354869d0aba35cc7af4d79a14e164a485c133121535de91887289adb130c2ae8d6c9aeb177431f4d738d7235c60ef86ea857b4d4c27442b9857a0ae47694d6f898635b669f82a509cd35ae261855d1ebe1ae433681df276d35a6332866b2849359e27d8afe9acb15947534d638e8e14aa6b0c12103192566082895893871f744e14d5786ce47526a8c1db1bd12de60188b788837119c20d4225820e08922f3c5a50bcd351e07492f89a7700ec9a645578d82155a2e5c1ad0b9518060cf86009a4f0204976418f83ba063a685c0fb270d0c661c0831884d70c041354cdf86d23c0a171c4c305c532c6108913896f300845bc4c97839634ea0afc16102bd158e2b192a098eb0bf49694c73a37e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f741864287850e29c21a6c5dd09d90a1e2678a4d11120a1c4f586950ece43ac58e4287850e0d344448551099e0d341a78533050e1afc33b862b1ad61aaa267c2870d7e0d3c526834d1112133c4c286771f0e2b0c3ce8b1c930b22241a68287069e1afc33b8f870aa31544302c36f1abd15467778a16899f1afc33b8f8715a2208c83187d90aba1e6460b82570c090d3e1a6855d11120d341438d7525be18b436b87fd069e2efc99c8bc4869f22241438fe524ed0a1e526834d11120a1c4c28ab10aa2157425b8c0110461f6483188070f6e14cc26187991ebe149460e8169082e1644301862d0d7a0dbc1a7865d099d2ac6558834d0aa226164c2888915622fe46098493096e3a7a558c889180d26166ba834c850f2ffc60c8b37050e2612437cdd50fbe1ff44378a892671154629985508fcf09e49a482cd0d6d0d36538834d0796222452687e715ae30145e18b33159a088c46f880b156218b4604862317592b5e2598b1115ae2b0c59f8b1c95af2b5c50b4b11978e2b4459b8dbd11be0bcc41184170c5a418c909836f1622305483b47e78cee1afc7c387e7166635f44fa47e78d7e222460d816d0966208c3f390630a8a49dc1b791e11fd22c7260dc6771f0e26ea60ac2530c46186a603c4b724450d361a68a70975b1d4c3ed8f630b6a094c2c68618869b22241a68a77118a3ee460e4abb8c5602a415448c591122aec53b434d91120d3460591b1180e18d44629271074d23168828f1d18050d3625988890796305446286230d2a1de46e28dcf183616944a586350c32105c1298f810a8a1af41b78bad0699373e4448aba9b8b4bcc53d4bad85e62ce2462cbaf118a2eb431a8dcf2445231600e88c50cfa404c5d385391b8a373a60acc051bfe305431a8df9256137fe60c867d1bfe37e48094dff983219f4316910520ea303424385391c6d37e69178f1d1819379e2498f369b9f3c745d34dc58aa625626dec8df15123e026ddc55312b23c726cdc369231d36462fd85c49aff007426592a7006d35d629785509ae3165c33643ab8a6221041d58597803a165a2a8c01d0aa242bc4ac8d708eb315743ac4d738c6a48826b8c5511c9102e624980b8838f094c0e34d658c6a1ad26afc55d24ed34ae31286aa988700749068dbd04ca132a302c6b90d6a0dbc316834d0cb61812469c5a50c6a234c30c4c399ec207125f4c323188d2f9e2e581ad076e050a5eac10324592f263128618977717cc94c4ba1a05a1b8c9274b7388c20f825b4c50708652d7e314936e96b30dac054862b055502d605a806c96a71b0435b4b499e12351a59ac58f0fd216d22e7c58f0b9d2cc62d28b258c6a17aa590c66b09962c6613783628ed3015c3b44b178d5e33b258ac67124a92c4e336835b2629291e33e867f148d2c4660b8fd715a12bfe30b861d059e4c5257ec2cd1ad12b5633c92e324912a662d182090b892a5e21f880e948b2a5c51a4a299b36064c6f04a27811648ca2c1c6970d42160a4f6c1bb026a3fe2031c06308dd279604080871b21147628e847d1ba10f9e1f3906693af0d9c1ae49d189d246ac33589b69383021404080871b5d26de82d8b729337020c7df48798d8243ba265c4cb099200da031c41100c5177e51282dd14d9018e02582090466018c02580c90fa1018e4cd82d310f2082402593c100c6451c58285df17a1266e02593c10412018c4db899b0496035411985bd17a926de10491fd080a012c11985bd0bc9266e4cd804b2201266e2028d5e93272a647c549598d8225624c8c4590ded25b60b8847f19d92556028823292a70b648ca494984060adc12d492b8c4a16b4133861892170d9c134909c86e719d4980436586e60d92484c47f2401238e04688e2914f020c827488d83be0d5c9db484b87f247da3ebc67b21191ef66dd8fac8abf13d42788ace8307060c2af8d3e8f3b088c85847598986139a370cde700091b660f1815c8d9b1adc7fa86b88b270b9478b4587810a0abc8294107820e12b2203ca4514920ffe2788a4086a711fc8b94313870a43ba15ec21d0db106368fc83b90bf5052e0a5836b057a271c203814b1ae60af41a98367031a2eec35483130ae230e2189cd79188506360a58d73057a2a541a983ff06ce0c4c0b6814b057a063434e85870f7a1ed43c587df071a0dbc92b84f312e1161e220897086270d4c0c683ff029635cc15e83670d3a164c39487250e5a3f6c7f08789071a0dbc18990eb176d13460758e6e831b101c0a5836b057a0d4c0c683670d4613442c381f312e20d0c0968ddb10c612ec17782f116d2205c0ac8bf48b0f1aa41a9857185e62b52268c14b15160af634e836706d606341a986a9057a13442b885870d9a24a46bc89210d9b19443c08a508ca304b485f458786ce0dac1a9869d0d52063415e84d10ae226dc48288a7137915c62688d73080e0dac34e86a9031a0af41a9858713fe07cc0a18911026215c22c3c69d0d520dac0c682bd1ae62a0c2688d73080e0dac0c6835302661a7435482bd03e6050c2b8cde309e624aa268cd73080e0dac1b3818d06a62a3434e86a9057a29544e0816d1af2266c096899287ff101c53283ff1ae6298a1ffc14b0ae206345f483530cea0ffc92a8be687ff1a74354836b029606341ff84d104f615c47d4816d17ae2fa41a98675077a2f2424a8c8f20ea094c316862f24be) (ReplayFast.packedGroup 6 0x35c5d6431981be0c6233fc1cd0fa509ae016826a885f130c21742138cfe084a37dc0230df52f0605d901e95bf18949d046818cea1a02565c621184d157e2af8c2092eb4cc45e1455f9596157c27d8ade92e725d427c84f512e525d64ba850117813bb61f684bb129d3b3e336906109ae434a752c03307de3a921eec4fb07b926161c1838113093b3629b8eb29d8f067c14b459ba27e166c1104ec58d321a741514a5f94be28624b2ca19239229821ffc3ff12c9347e36f8d1f1e392e5687193028d130fb47be859d0d1244fa5bfc17d006d078e0f186b88eeb19fc33e8b9485f30be43ba4b0b8cfe2c2a4b2c96509f22dfa75ec53f1d670fb425d882b1b993a9e60e84c3156e4932752c4c5129d280627c8a009d33342c1554e838b3a12ec9a783b515a926ee33d89ba934f19e431389a69ceb14ec3aa4e59a1f63bba12fc25f066d39261b588389c5f497c03a8e278c6e10ca6ded0051b79389610e92c29bff079419b4df989be0cda6f4c55d0a62455a6eac4c71f110df61da837c85af157416b4bab829e4a145d54dcf82322d6a6e2c5bd136d36f612582c5054536ee06780e309550df62ce83c906f936e67c4813e9b6f19e42cf8bd09afb1a6c0e04d6b84962c148a74d5595ae486a322c6690c8a1712687c5a10f79325e0c98c9699db3f645a74cdf870e156435c4c4d875a2c4261cc4bb09d93076261817a8433086430d4c19a59a28ca60ac67b097a19b2606d365006d0df633d879d17f10dee1bd837d01c90cae335832b09d92fd60a582a895134d94544495585462554153494d89f213d44a64bf38cce13842f449d182b227425d5c54f253d25663608958973b09142f4463b8c7a18ec0724b5d89fe48da590c367233d2b4e2628c0094ef08749554a7389264532526c36b098302a42a081c0897f12fc05484c093ef3f0c13b4989a4c60cda486c67120dd1f5e8b085128cab1c8c0b18d0e8ba32c0435b415382a62972143c6230fad054e143865502a61afc8239191067217e41bf86b70ba24b1a0a9c1530caa305448689f70ce21b5c3c288071fb62b844c48b39025a1e541c6830b25b22c84569490d83e624345ce49f797e62d7232ac65514b926ee25d8c008cab27dc8c886bf02a60a1c33d915b14ee19c44dd8a4d0caa12f46f78bf5022e41e47f292128cab19c44928a730caa04b4516495992b21ad24fbcc1517562fcc5708a7a921b27e448684ff13ed2fce60c927d18192eae5ae8671244629ea5cec5fd1d592d7699a8c1895a318d435e4ac381a203840f745658aca0392260c53f1bde136c260877c8e9715943a5477d9872070a25fc53f1bde136c26084bf079e2fcc0298c388ae32ecc9ad8ff8899f4c9407281eb21d2133a0a9c2870ae2054c1b4867b182a04d4996877d0976468c1e2813b0762165c567866c8efb04d4143853f0cf637343be813b027a0bec8308c0682a715c41b482870a7e3054996815325fe4bec0be82651586373409e83b1006d2b0e2b8836906fe0bec143932d0a7e19ec6e683a1066204f4830928c82a715c460a828706d24cb456180a902a614fc33d8dcd097604ec09e882b07362b249d44ac3850e1df629f84bb1b9a04f4866882a8ae315c43be8b1d15a22b0c11190b117391df62b88a4d15a21df42b8867115a22f6c5524ad1850e2b4435f867b1f0e272629f89c8966f2d741e7477d8efa088c50b4571850e14fc5d58571166d21e61c2887897e71da41e74ad1850e12ec14387f5024e2b445d78feb16712b465708c15181a306493e8ad0978f45645ac4ad1975630645e38c0d166e1a2c179881b103a465c3f1878b043a4ecc8e4839117e62b4416c8b5898373dec11b86bc95a72b4c59c4abb86d62aea60bd10b054506fe0b581be982b280c1434ad384462b4a609c283142d30262fe8d04899f14ec2674b2182d20bbc928401d803a2c82471c01d11c5289e00e8a2693a300744e844cb803a132a4acc01d12b126de00e89b695ab007456a4c07803a37a202ac01d00a91b3600e86cc926f007449b4c05803a36e259ec01d167910be00e842e968f00745a342bf803a0afa37dc01d0df522ae00e88aa980300748f54027803a009a5ffc01d2535030600e80c097f300746264be1803a35525e2c01d24912f0e00e9346977f00748644bad803a4a0a5d4c01d1fe92e3e00e8cde85c700741714b71803a2ea2597c01d1dd92c4600e8b8e95af00745f04499803a1262567c01d264d2b3600e9332959300749724ab1803a36da544c01d220d29e600e914694d700748aa49eb803a3caa4e9c01d1d31261600e8ef2918b007479c4721803a1c820f5c01d03d5122600e848884bb007412e4899803a43c2072c01d01c900de00e80368f3b00747b4431782d24b62143ca7114ba0a1c3ce831691131d8c5449074862f22644928889101a1f8c3dd812f25b205a41e58a750f0213cc42d856f062e2ccc2a284b1285122664e989f70f0224323f5c5390ea91e7644490368eab00746dd42878f3a19dc14386bf0fd6270c53b83691112231440386951fb61d544c28d4311323eec52291a105ba1e924c2cb2f1592088c94a8f6325fa2dc2462c79d050e1afc53b88890d1e17e46b98fb914f1226644c8a6b2562124c601489990de2b3a3f5c2870f3a1afc2a9928b0fd51e764628a7a8aa3165c67644cf803a1b0444c434f92b6)) (q (ReplayFast.packedGroup 6 0xdf44b2821a93ef0ed456b915e84370bf410d49bf95a600dc33583ef09d9259611b873d04ee3dec4fb8217238e138419b48d3897637349b283151b711d7679d8ff883c71a0c719401da01a078c00e853f1f4e4cd43ae92dd0fc11d7658383bd1acd0076183801d23f21d74592902489930f041d78b8e803b35848fc900d03c61a0c00e84c912ca1a0c4df8b6c899340346b091f90d061d744698407148e404a00ec5350b3e4e8c33c8369030213243b48acf00393e9e1838d6183c62e2629d93a30ea92c261b58b08937f100c8fa49658b3e19e44b289be961319e4555489182661f82381c0ff0555153631482aa89ab224483a41e38d060c1c26a81e3067647e431083b902960de41d9859f078e0f0c13d93a30cf21c0c4d38db30a9a3fcc1318037098e2d3c58485fb0cda252c08e844d05560bac0818efd1b0212dc5c44b099ac22c226d9c36704d21532381c42b02aa099c01b84cb1fc61c0a375d3971b65078e18384d515be078c18391f90dd6100c26a859f274619e47b0826714f23b262638af49a971aa415546eb860e135456f81e3060e13543758adf95be014c210496584f647e42d883f5081a104419d875d12c926fe9af8fd1060a1b424b2cec91dca3cfc1bb8d4a8dd747e434185fb0c42167c37544d5860e40948fc875d09aa234e33c8fcf098615747d38ad106aa234a26ac307202e40941e191f90bde18d478e8683204e1a2c409881d0f6a1e2c4df84d512c9405e812830723f21d74592c59f202e2c9226ad04909aa28ca4dfc9bf209226f2813d00d16d940965239008a02b105c80a501fa00a090c60b50178bae3e546e450158c5a3722805c2651add26264c4917e9feb14bc2934c7383a231ca291cd9f0a46032a7f9c2670a993f9654d893509e62a2a7b6cf6d2669174e2e991aa9edb46c416a4f318aa63cc47b64c1596f6305419b4bb7976210645db4fdf811a022406480d521013f66016802f0b5d3f4e06f83870ba13db63608f6d052d3f3e31a925e9f7f4e8c7d049a387b23f34153498f934610644c74fb980ca06ec1ac86b69f6b38348bc861a869b199c1a686bc9f531bc493184e698a307cc7494c459856311420c8c509f4f169431a85e71f7a17aa5eecbcd17d610645ee43df841e0f7a469c8d326122b427d0c6390c6e0392753cbf70aba3a9a375c6350dd6252c7ca85ea94033f0c3f3490f921e13fc50046eb8c6a311c9ba86ea9f37105c03a4f91a1da4ce23e5c59502da1f2a7bfca790bf51b5624f86d48ab31b0431a93751aca2d4c13185589eeb18bc68a41e981ca15941c381e89edb2b0c7b646bb89fa1aea7b6c6ff22313da623f86b49ecb16ac1e74f619c5e0e7403a4e279c4e1872753d2851d4d15662ac83889e073dec11b86b692d725ac4be4de59766147c35e4d6d8c32186c2d58432982b131c26f90710d7125c60c581df03c21ae24b5c97106e225aa4c5c98b1e051cde01f87368eb31b846f2470f90823052213d007084d1bae2d286350df2234c30c870f2625078e2ae8d6d0eb21a6c0f186ea803b060400e866c982b165c60a463186c618c41aec35d03be0d8a7adce0d19ce185a264c1810a6a1324218852a896b16ac25a8428987b018c5c64c33a6fe30cc61e4d6fa73e0a8a6b1c54f1add10b61d885311eb6358c21692109ebb19c49404f5b806614c42188d628ed718dc3b54e6b83a239aa214c4291e953d5e21480749e473c8c273428185020b827a7c8ab0bd53d0e7e5894f006644aa4a2c945006610e279dc1e109d53ce65c18aa09e673ef44154f319e3a11e468f4f2f8b4a2b4e9238ad3006d3cae70691791b913c9e2d2921a9e4b24ec57384f7128d3c8e0708f0c9e4300cc1e84f099e1224d427d892c9e13140427e8a9a9e0725fc2498982972f2e5c781498b892a12444c5475d988e1d7492f4ec79d8e34e2783cee502c638b26dfd40d218603a46df4f039e6646d46a54ec79dbe0fe47714d5580ae0f425d5ceb11b4e0a04769410788ea041a5cdc03d007600125cbcb971a920fdc6a24b9787f63cc25c8c3c309492e366a68f4307f23cd25c1ca8108322a525bbc2c90c7d2dd66d4833292d32f846aa483197560edc859814f1e02153c41892f71d8d259e72388ab17f1258e5ac8abb05865092213c2d71ebe109c0bf803687cb0f948094961a01a1a0c203933492bf023404490649087049c8d1459b811a022415443ff8bde166a139c0cf04e50f76078806c86f3011c10382aa860f4cd41bc900d12d2140427c84ff16ee2e0c5c88ecd077a2e6c1838b9686f34cd4806837907ba0ffc421866f2012202c32987f11e3a1d546ba862d0a72258c301841912c10f768068379266a259c50183dd077a257a5b5c1270fc1259e806837915e6259a1bcd00d266a13e45ba8b6b06f20ffa5bad33509fe14048068b75266a13fc8068a0315e62e325baca03077a2dd277fc59d24353bce5ac8bd515751a262f786889b9f0aa493982aa8acf1d5406b8d1e8acb159c2b24d518e66089a687c6ff0e411f4e07187d299bf16746874c43a22e310a1a7c541069d2fc60748bf08df700b437d4bc1817a2f02613c3f527212ac61d98ab0844317bc1104c2189ae373a5e1c1051aa12de60198b78975b1b0466f49e58106279257ec35515f915362a686188c9719c440343e58c960f92003c1df000d096615782588fa7) (q (ReplayFast.packedGroup 6 0x1b0c14b8583232249dc82384c51d363a7619284ea9d371b0c2c182972322131427284eb098e423a5c2c5d905a63e8a32fc9e302662e12262d1e71f4a00cc26284e703ae197c0ae4beb8a424b223acc67117d5173e33e85cf252d1b8637087589ccb008c9944d2f810a3992694cd291d3634b41fb8d2e9d370fe41fd8ea89a533a6c69483fd1d3919fe284867e9fdb0ecc0034e4b8cde392a5c7c369134e0dfc97d83c7171e09bc1328134971f0ecc5c74e4b8d2a4abc8044db39fda41ea0aac6290b3e2ab41348db302aa2b7a3dac13109e6392c3b087b520052d7e35f8b5ea0070c2c32e92b69d1725cc0f14a679d16299a800c22b045200da420c66910813f9e597815c803b01647fd90df045200727eec66d041e04845ff4fd180c2021c233905285630ac48de41c583fa04ac9c541c1838a070408a80489f9f17b49b14fb980b2014c6e74fa7826a09d2698c1631a613e7626e882e9f23372c334817095ab12ec1da83c915a93a4e33a91b89c0f0fb441545758aea13fc27c8a848aeb24a4278892c853f01447ce8e07053e15d2708c0cf019a0e222c3c0eb0b0d34768238a7b1d26347453884f9124934760a98a03078629d453784a509263a4268bc3571cf1272e0ec81db24ed057e70889cb1a2e057c68e4d179396345a7c4c26305513e0e07190ca9c33071470c81c29df73bec4164f2180423c827bfd16b08653dee59d925c9ee70b1c909424f849e4b449094f6d8bea3a526a2c05b00c235127b4cedf08da3b9a79dc8b71206227c61fc675187d3cc6047808d1eb2240a757d003054d3a2e16e8a1e9cd73aac75786411d15247648e82dd1245395e132821a926f0f041d7893714f138fe1548bd5055528a65148e569b5336a458292129c6719e433385a10acd2ac67be803704562ac22b3cad70ace00da49bc1591ace24dc125479d87921e7270cc1d5105937f631790749be719dc35f8f869bab165468a4dbda0023e8c1699212825315040944db987660f1c56b4beb8ce619d45a54285974a0a145f54d7f86ce4bfa0cecfdd033935e60998a8a944728ec1118a228dc3001437082831be52d065a0891c96af05b45ab4d6785fe3e0a470c15b03b623842764c4da2d610e25efc3bf18992f4e29f8768977305646034b898e1a0f3a3dec5ab0f792dae7e18d6e96bb0bec1bf8bb89683088c48f4b278b622852014c2650051282e53f8a3a93f70dfc90349f78cd626da4f7c04d07a102961e88d55014926b61338aba803b14d455b801c934b49ec7fc4995857e3da24c6c98d1cd638624c6c1c9039a38fa4c2c11516b525e602a8973806a48f230dc973171d0d760b5815d0606482a053c2231ee50286311836704d2108405380a108520224567897506ba26147d084250c3525ce1378974922b43e43f5489187ca001c5708b4113f61f84096898c90530c0441443e591220f944b98979000e2b8448a89570fc204b44d2838d06de049c337880b0db6373434d8f90922b2b84003891492f32dac859491594164cd427f891492e72b840038a3687cb001c57089950fc20f92448c00715c22c9c4f7897911222d745ef48919406001c57089ef17a62244593496582960db24abc66f1fcd25362d28bf89283141c7ca45599ae6156249dc94d13590f965a5895709f20f92414c5ad1051243e0198dd4843716a410d44298b5610a2428c4cd1bf912fe1b584be88d30734234401d803a35fa425c46110950ba60c882e884b303bc12c4841a3be0cda3f7cb0b20111dd66ab86b8899f18d478e439f8eea40220f1c17112da10ca00ec08b011e14a2003c1e3099e3f7c2ce801d0cf2001c1e489f6800f078c2ce84cf0c523a5c00e86790fde0e7c3148e970b3a4d7c7e8863526e2252c8a7839d1c0a434c0a580070556432c8b940078c6a4e740a584c30aba1a6c1558ad10a4e0bac5ea8006873f052c9af8dcf00a60e7c1e68d6f05460e6c04e82eb2176091c2f547ef83c6167426786291d2e4d8c00e867905f60d9c1ed8ecf00a60aa4155826117aa0bac06692ff0da20dfc17d904b0de201947dc85d91829133e0f184cf077a00742ce8331258e4cd44b28a0310a10df633c8841097a31d41be44cf83c6243c74b86a70d4a1a642f791f9003a167433c868305ca0d0c7658f1b0fde3c0c782827d266a25045e8874b10f22eb42a98d8316b6133a487d3350d0612dc49d89731e3a0b74316939a8657176c195481786d24bea0f1c817077a078c7b64817902e078c00e890f2669205e0f18683096e4cd22b3c159102d078e0f1853b1712159a628d01f1b792e265c481e29373447c983862d2411078e0f1801d266a0ef44dc4b6da01219f451c49b99406243e4288b0686634e8c6db8a4683c7078c00e86830662052c31491f92746167c6db890f1b6e167c9d186790aba130c36882fd14f23d6c272490f9fe63dfa0f1c1e306633cc47b641e3803a19e4341862123f24e8c2cf9145137207cc0a181e316da0f041d7840d05ca0d0c56b81090cda0cc41c3837f1f42185c8f28d81121e3142198c3311ac2056c7d04d618c2e147435e49b9803a19bc36f836f06fe35d47f48a4b14c626e45308d791455097e0c7825e96db10442e24b258a7e373409d8a46960f12ec1da8f89148f0f241da89688efb14fc010813d0ef90e7e9af83cd073e0e6c943922b269217aa4b2c59d0cf2) (ReplayFast.packedGroup 6 0x17477281651a7203d6202807880bb369c74081d7001a3c346f6804102d639740c980f502ba00ac04c802101da121c00c8edf00c20174770855b07ea01e4763405d9d02075c7868ded008205ac72e819302ba042c018801906523b740e584091da60b0c02e835d03dd0ca60eb815d00560b1c462921d0d822652006c00d1dd1096e164847f0e9d00360068ded003206c4061c0c31a7100366b38e8101ea369c00c80571dd206c40bd80f9011602340478e5d1da63b846518d39007603b4243878d001a1bcc7759051018a3b7c763926a82f734e401d8057090e0e741cd8ee11dbe3b1c9bd8fc881f3015c7ff817a81eb369c00c87011a7200ec07a81911dca0ff410b80f91dd1085e1ce839b1dc2156c76f40f99d0203d400c87011a723b940b28ded1e0e40640d7805702260ff40c88da7007603b407c84031dbe156c770808f15ae30840b7c08f1dbe015c65f84e500aa35c412d843d063503e602b81911b4e34e401d80f9079e10f404b8fe30de50406820897881f33b5c6d385c10b7e3ac41558c1281eb00643808d391dca3c1c0b293511bd9026623284631dd62ea47734095803201f202ec08104e2040413d8eeb012a0b0481c40199d0205bc77380f501a2033406787210206369c76b805d1bda03e438f801904f609fc1948ed31cba073410b82710326043c89e401981f21bcc06680cf01a21c846d380fd1a7200ec00c89c31dc6039c54b80991dc210f48b940f980ba37b406680cf01a21c846d380fd1a72404c8348d4701870594772405d803205bc77386011cba073407a805d041a033406780d10e42369c04080fd1a7200ec0818ed713863b8c0b78ee708c6404c69d8dbf0dca0acc15a82af20be3b747758ed315fa0d54138861304f62a5c770405d819a033c06887211b4e020407e8d390076040c76b89c31dc605bc77384632026039c7588d3b1b7e0a0c37282b5055e417c7758ed3152e02644848ee08033141c4e18ee302de3b9c07c8e8101fa1bf46d3816f1dce0e4c061805d0f3e3b7c00c8ee08727270c771901302de3b9c23186fd1b4e3a0407e8d390a923f8c3ea40ab9dca02ac783432981ea19a433580cf197e09ec13f832882df270c771816f08ca11847798eea86532c4c769416f9dca0e4c07a85871a7205bc78381651d020ca480c8dec8b0f270c77180ff0b0e3b5a0b7c3931a723a0407a901301a2033406787211b4e351c371870902de38b48908e891cb905be07a8329023a05ba1c9c0f50cd219ac80989c31dc6034406780c9197e3b7437e8da71d0203f44f58d391dae0acc77287370396073c72e8e2d09c63b7c0558d470dc61e445b9926b07263b845f58fdd087a096a055c16502d637b417d80aa8e6f34e401d80812026039c86140f581ea1bf46d345878c821acc77540f58b0e032406880f5019e3a044f58ed7202e34e48098737204209ec141827f1d623b4c02c91ef0b823ba23a4c45f1dc11cde2c380c901a203d40678e8113d6405c69c8ee513863b8c65f8f0702ca37b408984e309be418402a825b1dbd161e06480d101ea033c74089eb1dae270c7719003087a03d44e18ee3087e3b8428e8cbf22c9096e76b8eb10e6e426c8c940f593863b8c77380f501f315ac77240f59dce03e476f86fd1b4e3a0407e80190f3e3b8200cc0fd1a7200ec3d789c31dc6118c80980f502063b5c07e808100c2270c77184632026039c06880cd019232fc21e89091cfa3b4c1ce9173055e10d42ff80190e92415c8569069214245b439b81cd1c5a016472e811b1fcd006613f82af00c2096c72281fb00323ac45ff91db0b0e07340e88e5d023638b2484c43d073a24223d7ceeb1f7e1eba80fc50722e51cde69c87371d611bf607b8e8081f31bf407c501781fa3a027f1d0691a751bf637e87af9dae040c74046fd856a1eba07cc9c31dc601746d380f91fc501764e18ee31dce118c80980e70102405c716805d03a21bf280bc9c31dc6034406780c91d02502c7f1ced70c821ebe77580c51dd11e7e69c803b13863b8c2319013087e03d237ec79f0dfa1ebc2838497087a10fc7f1501393863b8c77283fd07ee34e476f8ee901fe031476b90038c823baa7f1cf951dc13efe4e18f9b8c823b8a779cee9018a3b7a644c6b31db9207e810919304f609fc758881f1da52c261ac8ed29387041474046ff8d7e4b7c84886b68a47322435544cb8cee1afc4e144c1a47612da197cf7d0be64d7a139c9bd146204b4494412595861bfc513874f024905fe2ca8f7482f72b5c19741299f7e18fa065c0cb1c760dac260811502522aec1e187408253032c71d836b09820454045812907664002094c0cb1c760dac260811501162d640bd83c7076600dc132812882f72d64161836b0196130471d811502f619e40c08523284904a685b8ff88197032c094817b0cf2167c5a7417b87660f1c9d19001135a00da094c3b306d6150405481c301964e8c33c859f2006048c7f140cb8c522c24054854106d619e469a8b3b019604a41d9843b078e3bcc7be8ab1099605fc55b817b03861ac441681f7022e09cc8a44ef38b823bca065c0cb020a3e6a801d0011de53e6e06583b909593aa633a8fe89d370dbc35c85450ec5365e34d869906d602749c08d969a2b19cc948419d825a067486d4bb984a63e6c28946c38cea345432d88628b0712ec5dc84e6898b)))) (q (q (ReplayFast.packedGroup 6 0x17676f8ee507ee11840bd80090ad2006407a839d07623b8437b8da701da017207ac4d7099a3b7c77283f708c200242b4800d0a061efc3e087910f6249ac77084e50a9e11f49649175087a369c07684968133026407a8d38813304640bd800901323b8c2009215277a0a6c1e181488537100423a80190951026614d8da70232015c0bd8009013210f421f8ee1011e11ec5b88f951dd2100c73b93bd20fa3a0c6b14099801a3b941fe8d470dda1ecc372905f01d200242b4849708ca117c7758ee1011e207c76b80991d010a6e772817b001a342c77180f51a7203c41fe829b040903d602b801901e9046600680190216044c08a8e2d1cba072408c8da703ae419c38987b3040a01f469c420582f6342c7718019015a3b94004856901e20ff41024119822638b408a8e5d0736003408c83f5080a2d2469c4119822638b408a8e5d0392046408b810b1dca003465f90671f821ba47408fc51a72351c1fe8ee31dd211d4417417b82f6369c0d68e8085873e3c69c42b987f63b92102c43d089a1d2424b417b82f63a020f5ced317e23b5a0bdc3291a7200ec02b8191001200340cf8e5d040a38b408990191e0207ac771817b055e03e421e843f1dc2023c21c93110b060512157cee3055e34e20f5c0e900b615a4006857b1f1a3b9c7728ee1015611a42848edf055a213c23a81ea840b00340e482050af63b9c890870b0e3a4c5c28385091f1a3b82102c111039200341028ee31a7200343718d47055f0ff477242179f2a139207ccd4701d21fca004c00901f2103477440f99dc6002407c826b1c5a0abc2308216855f3a0402b80f905723b7c15781c91cba067c91442b983ae0022157cee51dc600241fa800d0002005c371832907ba34e200bc7910e120f8400b906685371ec4834807284d7044c5ad42179dbe075e2018ee8829317f4774400984d6075c76f80f9001a3b941bd8d3907f60a6c10b8fc1055e3b8c23080f11d0200243cd86ed1a8e4efc6d34009887a075c76f805701f2003493583e11dc20024702806d1b4e1b940a4905f1cba025c8908191028238b2157c00d08aa11246d380ab1dc10a6e0eb8edf01f20034869839d05723b82135c1d701f232fc08c81131e42337c57a42178dd200341fd91851a8e3b8c22a8da683af015c07c8cbf217a0e6c1e6843d03ae397410b93bd0062042c08b81131c5a09ac2ce924684d707241cd800d1c1a0fcc67d8ce71e563b84071845d1dce4484284870b0e3a1e840bb841f068a09e48a0421781f2015c1cd83cd217a150469a826b042d09de8a0898684d700c407c8057217a0e6c1e680cb001a09ac2cf859d026a09dc7068ce7228224ca135ccbf169d085e07c8057217a0e6c1e681d71cba00dc5f080cb042e1bec0628eeb03f616c414d86fb1dca006417380df01c60b0c163826b1cee3b4c76e930b06922e9c52d429b9d6210f476b87351b4e11547cd42179ab23ba20ebc0f91309052608a819f277903e6006829b1dc63b941578217130603e476f839b09ae0a6c77183ab1a723b9415781d71c5a085c0068019197e15ac7408ee703b633ec0a48e5d22423f043748d471b4e06b40f8414980ae022c0cf8115159205221d5c2af06f70064879421780320ff48798d3883af3b9414d8ee30032085c1fe81d71dd1085e772829b1dc603e476f82af001a138c0b7cee70ad6260a07cc2af1dca0a6c771800d00320f5c1fb84bb0756044c1bd856b1d023b9c7e281db201e406469c8da7108e07c401d80ab032204f410b8ee115ae03e40b743ab89761db21bdcee505363b8c1fb82af001a260a157cee907ea3b9414d8ee3099a003400c8cbf076e100c76f837b027a04ec0d883ad1a7246147e087c30a0615ac7408ee70b96076c0cf8da71cba02ac8908ee11c5a023c15783ab1fcd0dee14d8ee908063b7c1fa8ee51dc613340068019082234e48c287c30a0615ac7408ee703b607c2157c43308724b240708c071e1a13aa14dc29b00320abc23984aa855f0abc2078d39053600646088edf1dca3b8400682b981563a042e58da6855f129414dc01905363b7c23a930c85370f0c1db8ee50032054c77483fb03af06c469c40c3a2423972055c3fb072a119c43d8d46801b006474084091a723c1c0eb81f71d02003477184091a723c1c77281651bda02ac08989c5035e32fc2bc8b5b0afe16042bd84bb08a61f4c49c40ab9d02102469c8f071dca05946f690190226075c0068ee300320a6c24e80ab0186022c0cf837b030d030e15c8ed71d02102469c8f0703ae0034771829b093a006405589d31da60abc2bd8ee70ad2030c6d380e900b6397478084691dc20e7436a40ab801a3b8c740829b0af63b9c24f856905723b5c2048d391e0e3b940b28ded2032044c0eb80c31b4e03a402d8edd122e2dec5c082b301550a6e00c8e81081234e414d8f0685733a042048d391e0e075c0068ee30032104c24f849d01b63ffc0068ee31d0215ec7738569081234e47838ee502ca37b480c811303ae030c6d380e900b63b7448b8b7b17020ae4055c0ab1fea3e5472e84691dc1104e74084091a7248747834409801a3b8c1c9c09506bb104c77443298b9a3a02061ce8107b2030a006c00d07b2003474080c3818637b48078328801b07bc00683299e0e34e20f7c0190e01017621f8f96801b3a040eb8019001a057478680211bda) (ReplayFast.packedGroup 6 0x1040758096815b3a040ed801911c63b4c0048ded021a3b6464440459dbe0074770839508ce38b400080ab07d2026438587a1083a165420d926b07ea005c0048ded021a01840438019197a3bac2e490fd1d6201143648201015a142c72e40b5816a3a02056c061003a3b8404380091bda04341ca80450d923a0405680b58b0a050477140ad801237b4022901120be3a040068191034204dc6d3821f0135026600e8ee11dbe38b400080ab24d60fd41ca8467002e00246f6810d00c2021c006801925d2472c890938306223b9c72e8edd21fa3ac40228099083a1e8c36581ff1c863b4a04cc0190116097400e8098815700246f6810d003a3b841ca8467001a00643c987970f423f0420e92e9239644849c183111dce397476e808b04ba02667219140802f38b476f801d1dc200246f6800d1a7200f404c801724d5026669c82b91dbd016e38d8e80802f1e5c3cd8fc10dda02d48e640019c5a0004771843d1dbe3a0400c80171b4e016c69c840f09d615ec253405b803a026477040179c5a0004771801d1dc23b7c2338e81001237b40068cbf1a16068472e81c900b63b5c7c78d39007a03bc77283fb00da005c371405b9a16014c22b8fae800310f40048ded021a00747708edf072a01847408087001a006421f8da700a630d47fd8783032239740e4805b01e63b5c14682951dca3b4c758800103fe25ea02dc1c9001237b40868edf1d020074770805b0e16410c38e8fd102ea0ab42848ee703b61c842428eeb056a0aec76b828d1da5016e0e480091bda00348e640278116006415680e508f23bac16082bb16123b7200ec027003a369a013ce811dca023c0048ded001a016c69c80ad1dbe0fec6a380271cba064c06180ab0015009e02d8417004e3b9c2908f8d082e016c0138ee70a4202b40ed800b03221bc493284e8815b105c02d80271dce076c00c8d39011e00240568e5d0a422f0c00581910de206240908124815b0e8c0048ded032603d40a3405b80b600649ec405b812a0d7476f8ee5001237b40068ee3001606440c98e5d1f6638b414c8ee70ad611840e880ac804f34e40748ee51dc200246f68d39007a016c00680271dc60ff403686e30dd21f0c07681f90f22118c2b58ee1001a11ec23f8edf1dd64f742e48b730a0a18cc3438547072e229c40840ed9dca009c771856b1a720ff4231800d001237b401e806d0dda1ecc24b843d22e6141c69c8ee51dc60ff40048ded001a00f403686e303f215ac2318546804f00640ab8ee880170034013805903de34e40058ed71d4209ec0e6400b83de0abc0f7814904f634e40138059001237b409c810f1cba022c0868e2d0016042c77180ed0082003400c80f91a8e10f421f90691dc20e745b88beb04163b9c76984631d02096c7148eeb1dba074c69740279dd2009c00c81b0804f009c0a4cd39001a0abc41341399dc600246f68041001a3b940a4839d02f607bc69c80f91a8e209c21e86e504f6404409c84cd036a009c02c9103079a170420a41b5801237b4020800d1dc63b940a4817b03de34e46a386e5202204e4266882704f603e421e9285004e016488185bd036a3b5c0e6c27f21463b4a0dac62100323eaa013c27b012200640138f1f175505ee1fb80f51dbd05267728ee3001237b4020800d00323b8421f81491a7205ec1fa807c82f700340048ded00823b8c7728ee1087e052469c80190ab64f6476f414987fa03e20a3c08f001237b4020800d1a8e03e421e8f9517d6141c0618e5c804f34e4758800d115a3b5a00ec44d00321bdc00491c30032113437b801d036a3a0200ec0190012014c226839d07a632fc00e8ee31dca023c37b8ffb028e3b9c2b58463029201ac7ca83530b3e24ac764802682933b9c0048ded001a32fc2838c1d156e31cc5f08fe71c59051e226839d17d63d7c988401d828e1134029839d08e63e3497b840d1bde0f4c8fc84ab053e00720a3c44d0dee470c702414187ee3b9207ac3f50032050403e80f482830fd41ce801902823e5428d814717163b8a0a3c48707ea00241578dcd009a0f320a0c3f50032112403e82ae823302040048ded001a006408681d11cde0ab45138e8081eb34e407a83f50232112415741199c1a0e7400c8f951e0247b469f8c11079a0f2c3528ee300b2313c0038cda81eb0fd400c8ee507fa3b8c7c684490a423c0425340c3801237b40c9810f0dc61b94887905f02ea00246f68193003207340e58ee71dba11f453588c503d502b6086854a8157141c7c6405d887a10fc1e680531b4d00260bd8009001a006402b805d1322136429c852f1b4e02b476f80c301563b847c6844b06a63b8c77382971ed23bac0768601028239744c68e2d1336044431983e6818702b476f8ee507ee0fec1618ee2815b017426c817b02324ef2055c019029205ec00c805d1322369c04ccee5001a02aa02ec05d1dc6026476f8ee51f1e34e41fd805d1dc63e3c69c817b1a16369c02b800d1a8e1b8c37487090f8602b42668147022604540618e2c815b3b940048569001a140a02ec0991dbe3b940bd800d00320fdc02e87b120d203d477080ad1b4e351c0a4c48b1a7102b622680ac80bb026476f805d02923b941fb8461090e015c0bd80090ad200341948d3901e2081424b8da7087a351c86983d30dd210543e185c1112214120a4c17b1b8d03d677283f71f8d)) (q (ReplayFast.packedGroup 6 0x1ed45928a70832728fc4928a2d05e203e44318add024e470c53840f981f2297449281f3032629d40a981890d7e0f0c53887b51459064e53a81890d7e29bc2528493194a3a6c7f440f983124a642a98f1d01f213120c6cdcd0d361a3a0c4c18914f6063410e800702a506365168e4b14f506260c68a7502a6269c0a58a5d031229ea0c6c569031a07cc1a18d1c831b297453d8153019606269d78a16830b0da475d8b7f259d05ee01f8ba1056105d636d87ab0fb616cc2c689b882df3d8c0e387ec82af4e9c11d414f87662ac20a4c34316e9051e4a38ab302622b9a0a0c1a11a1d04e68458b92826f3e842a84129825a2832092c3c3000d047e21e83e482330d0c4fd41118d7e4af41bf82fb1829043e29c895a821b121c10e80451c6d042e726910881ff19e42cf8155078e08a41348f57178903e682386770aa61b7c07a9071023e00cc8f384e481eb13ac95685d723f503ce0998d1481e30c8419f40ed931e26c206dc0590b89034e17d8988818f22cc85888cc81872edc5de40b5968224ba056c3b1181902ae1f692a31dd9026e341818d000d02661dc8006812f05a41b79180812b013c08a81a7027d01c6279886e80db00b4046801f011e08d4312861c80d34d6410b406381de391401f904c80bf450c003405d85ba28aa02dc0450ea9010602d8ae10081016e02082e514ce016c02e85fd045e0d0c75f8a15125e0e4427f87850f0e29143b08815008a1a1c32b84111a82059418588b10ea9017653382e506863c6a02dd3350081011629c853b11210106172822f0bbe4cbc1a18ebe804f1e54505400d801a009c0008311001e0fd46a680411b860114782400d801e009c00c800d1ace19e40288c051ffa08b456b820f0666138461284148083009c3678019001a082c49b400d804e0004188800f0116023403f8089011e370c6a68f051e7a39b407482b7001a01047208f49039204446d24045a25234ea006c00f004e1b3c4438001011a3c1415b8d4d0112370c074808b1cda023c79e93a300be4644020800d1e623d6427188551e8a3d1c27f84688083035c06a80d30192009c3678128804f006400783f50412009c2e383ed07fe0c446a2804101160234044808f1b8635347828f3d1e6a39b4074930308ce1e5c8288fc11faa39041968f2d03964fba020c679004e167400c820907fe2f4453c4027803247f47d180d5041224da00cd1910772001c8fc8aa100822a7c317859500322894540802707820ef41d78a8b0ce6011402d89c71006105c0a78a731535016e261800723f22a8433c8b790a6a2f840c28b2f02d2060452482f914b501165508a251706452c3fc878b239229b2020d1910772001c8fc8aa11502009c33c822107820ef474b859d0d9e0b4c1d78a8b0d4a19cc02084c317061d5411f8a9a80832fe48b84019a3220ee4003802723f23df40a593630c520f041de8a790b1a167454f8019012201046b78b7915422a045c1862f07aa180a020c09104a62a84540933d0fee1eb42228447082e2e0c249814f15350066314814b26c61674003858d23f20aa41298a8b0ce62a847ba8a9e801f464400c83b9000e003c013c08d0112009c3148bf4804f0224046901b00d2227a007c00b001e0f6400c83b9000e47e48c8840f07821c0407f80fd003a1cf401386990d4a162c2ef8f171d7e3be41408db4804f17148d68a991c66093200ec14b0a99003e00c83b9000e47e48c886cf0e022a7c06780d10c7e10140074019877a006402587d101920ebc5ad8a79041608341dc840517c2301406880cd019e43d41ec80630d9e464433c83430da238bc31f8d1f001e27b454f86f505aa380a00cc679080a16f47644017805600c44e8400f83de00369448f48801746441a1400992be2b5a000c00903ae0002004c01700163b8c0f78d39001a3b941fe816f00163b8c0f78d391dca0ff4007801700020e6c740801d1dc20024006801903b613744bf81f10fea0172007c1ef1a72002c77180f1003a3b840008ee9018a3bac235839b001237b401e8e81001a006421e8ee507fa01b437687b30c82125c76b856b1dce076c2408cfb01b6003c13b401780023ba40628f1c8017000400c8475095232fc00c80010016369c23a801d1dc23ba40628eeb08d63a040048ded087a114422980171c5a138c2708ee70a4a12b42b48579004e39740d19262804f043c0c9867e802f0064000800b1b4e11d400e8ee11dd20314775846b002e016c773401783de34e407480091bda00f400681d10232473472e870b03264e12005c4551e1d000600083931dbe34e415c80091bda00f400e8ee11dbe0034935879b0dda01c2000c00107ea02547634001802e3a040c8800b1b4e3b8c000804101e2009a020c01d1dc23b7c935879b0dda005c74081910016369c00080091bda00346258027818e34e200bce8100323ec4000c017000200246f68e2d021a00747708edf072a119c0308e81010e02ac93580990e161e8482f841b083a141c2ff80451dce142472e8027032206846d38041012e03ac04d86c91dae09ec0fd825526323b4a013ce8103aa07440048ded021a00747708467010e00340c58ee507ee3b8c77482071a16009c76b84d11b4d011676f801d1dc238b400080ab01321c2c82f871d24d6011405a8191018602b472e40c383223a040048ded011606845d48da71dae) (q (ReplayFast.packedGroup 6 0xa4c55a8ff8839b061c17e82ff02961894036859b006e0e6c124866916e2185c1d683b121660bec44881cd03e608941004249897630b412a42258c4a089403c8d28844b089474c4079808e1c0c03c406d830e19a412493a300d909260c382fd05fe291c1194205870e4d6a0c3c1872166486c2d5859f0b5a3c9c312814b09761fd43868dcd0d3608140ac92410b36224401b83bf03e6167c252915b04920a12102c187097642cc3fa81f3243613a41028405065b057c0ba428599b63aaa11bc037265a04fa0c3d21b030e167c312814b097619ec080859b00ae35c2100cc0b02ea2ce45d7865113f1061e09d80c2829318940a584bb0cf63aec6e58269022a025402a8bf481af412c063400b82b2131c87f800b0cee031a005c1592546100c0158021098e00cc0ac90ff0062002c2b340c3898e056427385530185031e0ac82ff006205249be40c38186056495184030802050c0ac8031098e43fc17f80c723220522063c67b03e62f440ac84c721fe00c495182ff066e21048cd8e6a818700cc0618d5525d6056417f867b2546131c29e88d31f7a002c06340c99d5a34c471140c7898e0bfc2f08d66818719e40ac82ff02860f0c66f8ece80cf19e46dc8dc480bf2ecc5fb8186803b35a4153400f82e60034699801d06de4e8c1dc800f11b622dc4688f3b029618a412d401d877205cc00690071a66035c064808f011a022c18884ab00be003c45b88ff11f2234447382f30f4e106424988630f563c2c7398443192e3d32007c00f0039017e9d18a3b119e017c481401d800e0874804867d018d00663f09335123e13fc51a400d82e600341e083af0cf200642d18b2f003900661e083af15ae19e400c89b6803b05cc1dc83bd07820ebc56b801d000e370434a8767101a1eec0f786790b4619b42588201046e030c033423782e6052c3148c511de1019e33c83c1075e2b5c2d1866d003a019c11b922b1bf2306a11bc3b9000e0ef40b982e506660d0c1964201806207bc1dc83c1075e2b5c00e80670052080411b92fb06ca1a747e9423782e61cf47784201829618a48054029805204d20f7c3c1075e2b5c33c83ed0bde16741008ad28187049c2698b5120f62ed2033c3c1075e2b5c1dc81730cf2167c59789b71c5e0844778401d87820ebc56b8173077a37041dc867906de0d3c59789b703de0074717820b04ce001c2ef8f8b12fa2f5c5f18851165900760f7837f0cf20d3c1e083af15ae26dc597836f02e60ef46e083b900ce052c3148229003a0a8c003809104a6202c41187ab20c628f483b8a550186110c5d8406786fe19e41e083af069e2cbc1dc92e103de2b5c4db836f02e60ef46e0823700ce001c99185df06463e2c5ee8f1480cf0dfc33c83c1075e0d3c5e88ad706de05cc1de8dc1043a019c36783530bbe0a121a9c3bd1c9628d44d490090cfa2d320f7c679069e2f441e083af15ae26dc597836f02e607bc80082e4850b202c7c58753050a2b1a0f7c2d9077a37041dc800705ca052c0f78f8b17c62f7411f8bcc869f16f400cc5b900310cce25b800d096e0ee40038fe4801b17041a1800c801f19e41f685ef0772005c1d783c10402003c06e8a79091e0324255432d9c0630dc0a341618dc2368c0b0872285f3311c90282a28383050c1ec85cd03810a6617c82988653169475291a31e4e14f49b28e65169e2b3c18242e78cd604749d382e7129d0c5625d84e90e2e139a17cc31502860fcc67d84bb1e450b9e5fe815c85330a640a142c3823a491a15dd2030e810ae646286cc856b2c5454f42af9a4a39cc1fc8e70855b41ec52a429f8c2218fa14dc2c91ee50a6625d882a8173295452b8a590172293a14bc1311a290a563a68a548503124c3398e9b1f1506860be84290fba165c31189750d5e18620a0c14103422b0a13fc223166909de1b58d2a84e74cfc21a425d843a392a12dc67507d642c434a82d9043a1de476182a2843f19d472c412f84e604bc09889b483ab2aa40bac21f125e05d4570893482eb1afc10f892f03aa249c48f8b1512621b7407c8af31f7624cc05a862502ea1e9a12acdcd0d361a420eac1d5049b24d410f8ae1125d075633b891f043e1afc126834f1be60754490424d923e2414126892105e6247c9d88863108624a2126c923123e087c49786710dae202c7f4878506de1e541c89213043a02d416c862d014218ac1b38b87126508d629d8e48843f087c501821f107624a411a8935049a001c10e891f1cea0dcc482424d843e14e441d8754846b24a4339821f02e603e441d823509221fac493423589aa087e10f86bf046a24a4496817301f213bc339856c846b087c1de91910bda24c41e1898b123e19d483a862f12660cc406c421f843e08d478483bd01f108d649a821f123e38940924221843a049210fc9350aea087c003821d126a4b0c48f421f926a15d4494892d123e489c48280cb06860b9448e8f1883ab02d485840658d3238fc032414183aa050200bc021002d085e3128f88840f076447042058b4a1ef20e6c4bd039908062d48b9c83ff16747e741f983be345a0f8c3bd160d07be3128ff283d710441bc41d78b3e3d920e8c1231bc90736019842c83970fd479241c78a66109a0dac133096605b43af92531c39069e6e48040832704b40cb40f9924a03e443b8e7514ea29740c98189145a03e443b86bf02a6) (ReplayFast.packedGroup 6 0x38f46a481631e7d02ae31580a922220ec421d4047808e00bc501802b0156129408e80cb020d02ae01780090682280c01580ad01550476501802b097619ec2528e3b16b204ec1d88054820f280c01584bb05b20474118810709c904760178a03005602b466d913b1c1502b600484bb0c5602a47a19110808f00bc29f8a03029636c2017ca03005600241a081f3015600241a08a0303e600bc023808b005612ec33d853d0c560ec4056811d006e1d1c1e1820f1f862f3c5fa411d876214f40b58a0303e612ec33d803102420f0c33685af023a108c0c191d90aba0b5c41785dd069a4bdc3778e6a823b12e40c581df069902b61d8808b140607cc56780ad022a468a056c67b097619b44dd8be11ed9011e5018046805f00bc50181f300120d04023c02b078a02aa017ca0303e600241a0802b029619ec01780ad0cd24c7c0238acf076202aa023ca0300120d040568d2303e6394c0158ddb02b2011c08e8187025a25ac0ad897c830f2d5c58d415b993a3fa208ec3411236278c4f989e91dfa0dc408e86d91d19056664e8d8113c627cc80e89e8805f07cc017808900da360443540ad8976348c50181f300120d0401580ad02b20f0c7b6415983e60d044a28f391d1d02b60158a0300120d040f980ab0a7a19ec501834103e612ec6e68f331d2902ae2528cdb1d2100ae00484bb0cf60edc1de83bf015a3af47768ecd1c0e3acc0558997006200ac6f7869b058604742258f2f0dba1634183913b068207cc4058e8f0fb616cc6224141a1560aaa056c14115c2050405682b4828302b41de800909760e7c5b189af17320bc44318127025a1fd450740ad801212ec75b869b1b9a20ac201869280db00b40158236809f00d400c401f95c20e7a00cc6250b5a099c026400b806e2b3c9b440098012016425d867b017240bc004c0b900da002400f84bb0cf6013c1db800b024e02b409d83bf075a05640ad803714062a4c7e188170282006489d8a9f162a311411f8c2a82b73f643364159809e02b425d83bf001604ec004867b1fbe3002056c04f001602b49b28100815b013c26c800b876e02e4004801f029612ec33d8dcd075a486c3fa86a5077e002c2cd89bb0159013e0ad804f216601b40ac853f03e60d0c74a41598976013c26d40c394020dfc35b404f8186013c31580b90976002433d8e472589030e061804f0c5602e403685f51406054c252915d0ff5030e33d80090172013c31583a52589013e05c806d0012007c0a584bb0cf605640618023004a013c6e792c70b5e061c2f083432381030e0ac80c2830f056444040c38296166c00484bb09d2139c1cd8cfb097619ec90d8967167a030a0acc14b0b3602e400484bb0cf6056402b9061079e00dc7e18abb0201056e05c806d0bf903b616b80ed1e6d01b603680b98c5200240a584bb2436412c2de859b03e101b65018009097619ec03693651b9a0404830918b0b123f7c5888fc315764b140ad86990d1e100c27490a913ae486c09d89670b1a049c909862d01723fac4868a3682b7052c036867b0d7e1aaa0a0ca351fd62952080c0c3027d01b6004801f029612ec33d86a50d3614f429f853109b21a44347921b20c202b463a86dd00da3ee45c440ad8b5e0f7c0118b6a80db3ef42ea85d3002e41c4069401d91d610dc23f815a8013007417e82ff0012022401b839b097601b42748321208d01b600e82fd05fe00240448037148e280c1d6839b008e0ec41a184a50bfa2e340a94009803a002417f82fb003e12ec0368555216620c419e813e80db12ec00e82fd05fe01b401b839b09d20c8400f82fb015a0eb4252807b172e03e2036c10105fa0bfc00e800902963d4c09f806d1b99040617f814b0c52257c52340ad829614f431580ad078641046e7401d85fa0bec00f801c80130bf417d801f001200760a593650d4a3ee2004ca031ed6002400e8b3b003e12ec33d81010281056e17e82ff006e0fbc1f1832b1e9d050617f82fd0cd21ad435c863f0e0a26fa080c1010c520bf417d801f1ad2007459d81db0e4227ac870410180124dbc0f9401d829600740c3406d8d4a08cc2cd401d82960024859853710720bfc25d867b02023f7a004c14b09761a6400e857d09ca0e6c004401d829600740c38ad6803b0bf4017806d0d320bfc17d8669003e052c33d81f3028207d40d6801d01be056c0ed81d91ad20cd44df8eae83eb1a6c0f9806d0d320bec00f814b09760ec41cd8255040e1e0c00ec1f7105a033c00e41418d360bf40f9869905f6007c0a584bb0cf60502036c2ff05fa052c0c3806d006d05066e789630b9605041cd8254830f4cb40fa406d85fa00bc34d81f317be0bfc1d88a470741007e0c382fd05fe01b45b881870cd20bf417f801f00da18940a584bb0cf6185c30e808d006e13641cd8d2b0d5a1392036c057003f37bc00f818705f601b40e6866907920f14859862502963e5430b862d00b20efc02980c511220aac0c68cdb05b244ec81d401f80da01640368053003d01367138618803f01b41e2818705f607344488def049218940a582170556007c17d84bb077e013410084e509d2056c1908899172d073600f862502964dbc051877d00b2365c10b842e80db42cc0c382ff05fa19a4312814b097601b42cd803716e20e6c30e8263039a14fc9b78d9705c6089412ac9ab156a4c72112c2ff05f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc144815110fa19d4041808724d1045604180870ede48fc60f40c182622a12055c0a906d202aa054c0a900fe020c04286bf022a4cfc091813d24ee4b7c68c8157029238440608e5082930e1c0a441578c263c0a0a4c083010a349c3908e50827b04540548123027a349c99f855d22e904f699f86bf0cee020c04086f91e061854309921303ce4c244e9851d013e36246c984dd0bd6485c6c74123822a1afc054867702463c0c30992df2426120c9844123822a04f499f86bf0cee02040428289029214840f08e79134a3dfc2a0812318c9052699f86bf0cee0204042927725be34640ef838923ca36b418e866d0c1e26948c781238346365208ac6bf015219dc08a8123029202a435f8083010e02147318f03059a055c144821882af021c04180851cc602a435f81150cee055a0a4c0a9022a1afc33b8083010e021490981491cc6055e30681b31ca905260548115027b1afc33b8123835206ac09e41158d7e19dc0438081010a36bc4f28f03022a49dc909851f0c1a1d1457f41158102021c0428daf13ca1ce40ef803100bd02a633b808701020214054814902b6055c08a8daf13ca49dc96f8d19176607e401881231eaa09e208ad33f02ae056c0a480a90306061c1b58d27034a05648a490b7022905660ac8d26822b3fe401981151f3238ec21941a581be0b2484e89a4830f055c96f418382ae056c0a4864d25bd055e0a480a902ae03840f081db03ca27945268b6682af05240ad80a90cee020c04080851be6060c47592c9006645ac0ab82931b163634326831d2425060e33b8087010202146d789e51ff239e428f80310cda011c35f81870fce167c47d88d9115e23bc3da885282b7132c0a480a90cee056c99f93411efe09a40c183571a4d060e2108aad164239f4745415b815227941b58677010e020435f82890d5606946cc414986d602ae33b86bf015502a61b586770d7e02ac0ad86bf029202a41b586770106021c0428183030e14fc9b78d2b05224d047314187810602140c381bf1192323c45441bf8106021c4cc876e830f020c04288c7191e22920c1c15b0d7e020c0438183119623d44578f7105121ddc9b787cd0ede23ba0c1c15b0d7e052404e80a906d609ec33b8083010e2d7c314832f0366060c9ae859f1ad6061c14791f90be607ac2528e051eb634941578e731cbe0ddc72d4187865e060c2cf86290cee01fc03a804d179245ac99f863903d24e9a0c1c6bf0106021c04293410fce398a0adc6bf0292027405180a906d619dc03f8083010e02140b581832682398c64a828f02b607fc442817f11ca25bc47e415b80fe19dc0a486bf03060dac051809d02d6020c043808502b623d4304890083070274051836b0ac6366c62182910ac20d841c080e482b701fc1b580a3013a05ac35f80a90106021c04293411cc60a449b7815a82d7372c134830306c20e0c09b415b8ce2020c0438085104648947f088f10ede23da0a4c6bf029105660c78f950cee46dc2768f7f01c247920a4c1ab06d619dc09ec2890d5504e603f8e74823b4ad43b741078ede1f140cd40ed8ee63dc2056c5d9160902ae144918e814309ec04ac683008101e603c936b226a1a2c27f891e80f34dac51a40558b620102027c2ad146900be09c8a34803300ac004814b0cf6280c01786250142055c03c853f009e00640b580551c320734054828d03ae4dcc6f4804c80ab00640a58079140614fc01786251b6219ec00480a102ae12ec09e813b012a08dc02a826717e900660a58079140614fc0178db10cf60024050815709762f4c69180ab027608dc02a89ad003102ae29f8a0301d9013e0a58079140614fc0178db10cf600240508157015602b45e98d23009e00dc09d80ed837e26ac97340ad805e189403c867b001202840ab8a03029602b409e813b012a050411b40ad8156052c03c8a030a7e00bc6d8867b001202840ab802b039a075c59b921b02420c148008267223902ae03c867b09762d6406583c5205d01e601780ad1e4e02ac004802b008e19ec0508157029601e49d68635125600dc0908d2301da18941a583291f2903b631293730c6a4d9c9b685fc815b028401780ab001200ac056407981560024050802f005601e4056c67b02ae12ec14c8b89062a167c173921a80f302ac33d8009005e02840ab80470c4a280c015814b0c6a4dcc8bb85a512560a2c01b82c3169e0d040f980791dfa05d2055c3c50056011c01780090142008c01083050cf612ec336859f2276280c05582d9015a016444840ad99b6382a055c053005e18940a580590555028601782691ae61894501802b0012052c25d867b015614f41438799014210a4107805912ea3ed48118b110d6203b461c40ab805e09a4312814b015a4dbc0558dcb06c219a458b40ab805e02b46a181070cd202ac0f14107815a05f4017814b140614fc6d8862526de12ec33d823b1ae20524051805900c903b613492631b960d84181838302b902b633d84bb005e2b7c10780ad0a62348c54482d6815b00bc134802b029612ec034869b09b618c47b092c50cd202ae1ce817080d309a4312876b0eea35b41c186b31f5201a47c84047a08e002419c402f801203640048307001212ec33d802f008e3a9c6a183c512c6083c0e34047805e14fc501802b001212ec1a0804716763dec0558cdb128a03b43fa90191f8a) (ReplayFast.packedGroup 6 0x30ea061c67b0e290036451800d1639000e00190c2817f000c81e40bda0c63f840b68bb9104102ee8fe82f88157077c0f09276812719dc90a86df0aa63c7494c832501ea1312043c0871506298c5198083010e024c5768297134202ac68a899d05d22d5448840ab8ce21afc277856c812702043f48c190b6d021e00c808718321e52043c91f1406298c0418a8d09fa01ac00c8080810b267c3da8c2e810728cc04280930156021c1dc8a330196020c60189f5244e0f0c5fd40b38e9a294a055c0850126020c0558019188226a461740ab951a2b1427880191505024e03f8a94810b01fc54a8a3300fe06240428040810f097400340859c96087404c408386ea402203fca3300fe03e453181750d7e2a0c3da8a8d09462eec5488b15151d02064768a1a80ff006450d807f1666054c33a83c314062fbc60188ed25dd01fe35f83bd0dba28cc4768a8f152209fc531406b892a4742034cd791479014629d91130ea9007633a8013892608fc80a907480232d144ee80931565000e43a80c30f0a0e4443a82dd00d2030c40986870cfa221434580030022133c44a84ff107d004603480c310260044343867d110a000c00484cf00d2030c409868b110613c443e40118186204c03490b910e5000e008801d11ca000c0098812800704540014013810e02043d484448007000c00e8069060e01e447e889d15ca004a00ec01d000500460018011003b021c0429224802301a4183801d11fa04540088812803b01a4183800314764dac44e801d10ce489c009401d80d2000c43a8943043a255c5e34013801223c2008cd751126280c055400381da01a418386870d1619f444281150022000c17d80690026003c083401393023bfc93f40118d0648ec260837d24fd000e03483070d0e19f444286830106021400e8003043600440098051024601a4183811d0d2e04f2028c087010a3f2ca0a8f10802701a418386870cfa0c4404380850026063c08e8697027a3f2c71a8bc11da9004e0418087010202146c5806b1cc5004603483070d0e19f44428083010e021406f80e3070a18f4123825f00fe398a001c069060e48ac001801101be0e1412f4011831e48ac13c8d6900622ecc19b4003a456007403483070d0e19f44428311002609d441980031f9619342f5400384f6004400180bd0106021c72d8e5f0482354439d401380d20c1c343867d110a0c4405980bf017602f4041808701c60e1431e86bd00fe397c5e08e1b0026138c738401d80d20c1c343867d110a0074028820b2456388481493491c1e0a3c06f80e304be279403fcfcb24ce17aa028c069060e1a1c33e888500fe021c04281210d2e04e40c7813d07de3f2c78889c10ba6175c02881d117f104f60c780170eb904e6034868301060214091c3431cc1048603486870cfa22140418087010202143a5811d1926362c731829d1ffa10ea08ec0690d0e19f4442874b010e02140c7857102424a8c01984c71f960fb4668882f1e21007608a8069060e1a1c33e88850d161a0c34d86a1062640a400e818f0ae225c49518bd10a7e0fb42ce8c32803b1a8403483070d0e19f4442807f0106021c04080851b16398c028844f003a313208ac069060e1a1c33e888500fe35d436f8bad0eaa14ec44988790aae062c022902b0291041e42984ff11f502ae3e387710106021c05581151ee2041a08ac7c70ee2231c7b880aa820f1dbc46440ab8106021c05540ed9026030e6a98068815722943b788a88153050c33d931e80b7087402d406990ea02a4034886c81530b7409192f501060204393819880d302ac023811d0152020c043808100d222a442c88a509661f5a034c06901561afc08e86770152020c0438081010a03b40f98143020e23a4424877f033a04b432887250fae374c6ec8ddf1176231c7f084b113b209a492c80c2820f041c47988d70f6a2132083c083010e020408340ed8cea04740548083010e2194934886080d302ac35f811d0cee02a403f8083010e020414480690a6e34dc4ac854501da1f3c2888865115223247b887770e5a0662076c28900d202ac35f86770a6e34dc054808301021cbc3bc80ed1ee2066442c40ed810602040cc885e80d302ac35f811d015201fc0418087010a03b4394872b0e4a3f6c3f88fe120c604543b785110a2622942a286591ee24b7c463862d0fd601a430588f0822b04740548865115223a47b881331192430444988bc81db04740548083010203b443288a9033623a2076c0a9010602040cc885910c220d408a813110ba03b4449885e823b047405580a910b222843bf872d0f1233bc6af411d823a02ac0418081024604f435f815111860d9c09c88d5033604cc6bb415182460a2405586bf027a047433b8083010e1dfc394872d1fb61e24860929323d20e441c68127043a0b641b792771bde231c1b38d370556145c28a85771ca904f608e80ab1aea04f452a88bf06fe357a09ec0ab008e02ac35f811d027a230c46387b5108904f6091828901561afc33b83671a6e14cc09e875b117104f697f8517251504e61449354824702a442b411d8152047442c80ed024621840988834824702a408e885925b603b208ec0ab010602143bf872520c618141a840ab815221a4055880d0e5a1dfa055c675116902a64458139015621fc05486bf051205440918083010e047445241238152)) (q (ReplayFast.packedGroup 6 0x33242fe80c90bae0fd41558cc10d8a1b8c3c890c72712330a031c06101aa00fc2e3938d205a1b8c92783f500c628140c440d58b8e010c0018c59195232cc4258641195e32dc2eb8cb880c3010c001816b0cf219dc2fb8c6f19c6340c66386411a12055c1fa80610d8e33fc06a817b196d035633c822f214a09ec63e8d3b21362a5a030c6770cf217dc0b593790d421a8c34b867b0d3e334c0cc8ce9062244b401e82bb0a45010e001816b0cf21a8c33b869f0472010c2fb900519c6340c03080d5196e0a8c9978a21143e19042e740d582d619e4351869f0412062a030c67904f608bc0b58ce3196e09f4669404380c2010c0644063800619e433b83f50bfa4e4a030c0610006176c2f18d030c823422021c0610006010c63785d918e21904634404380c2000c0218cf319ee17643208cf8808701842e3800302d61a8c34f80d50bb2340c9c98043055632dc9c4803f249e018c67f40d580c2171c00186790cc219dc2f285fd07ea05ac351869f00860aac9c480d5196633f401f8b95249d03563208cb91a0200fc9278063a1c6431a030c5c7000605ac351869f19c6338462e85db0bb23364672804300c631dc06482a3188e33545f4832719ae322c16081cf0da60182031c16b008632ac33c86a30cee19ec34f8091055605f2030d38919b9010e02c93c08007198c001847501d5000e021806101aa010c0018141030e063c2068062833305ac351869f0546032633c86770081018e1fa816b19c632dc67b80ef007e01bc37187910e1240b4981938d19fe331c97b80c900c5063e200804281930b440648105194d03260468c8514d62d1c64880c9224232620c3c0430802061a0bdc17b062233a20c4c16b0cf21a8c33b869f055601020c3c0d500860fd40a0816b0d421a8c34b869f030e338c65b8cf701de00fc0f687110a4633fc02b8188830f171c8ce40eb88ee139206ac0030cee19e463785f70086198c62a90ff2152317a021c1410cf219dc2fe8c6f196e34140c3819c800705040218003081a32da001c00300861034637400380860fd40cc80d50b8e05ac01f800319b233dc67580ef056601bc371902d271a33042ec8cf904b2063c6668cf5011a0b2c2448ca0800700fc06a8199008601841fa85c702d619842068ce319e217a495280ef0566329c169806f000604143718d070f220afc9818cfe8007074c0014061881a3412021c199028219e433b80f9033630240a0816b0cf219ec0ce8c5d18c2318c15980610796112422a843d18ce314c233804301d60a0c7bc81d318ae1c6c636419d81f205ac33c86a30cee19ec34f83fb19b20f2c22a82ab18f20a0c0e5419b98b232bc1fd8cb48333066433c86771919066668281878d421a8c34b869f030e015c0f6852280c7018c669400387f611b400140638bfe018a06ac69701aa1ae20c7c1d308e2000a06ac6610d2e1a7c0c7808d011e035430e85d0831f19e433b818f081a17d20c7c14102d631bc6718cb701de00fc653871b091215ec1fa8dbb00de10f422a86e518fa417c8c9418b92aa08ba0c4c6790cf60e7422483d2830f19e433d84012179050602c816b0cf21a8c33d869f045e25cc1cc83d308aa05020c1d2bf149105ae0b581831f061a7c351895f0cee0cec34b82b9193d060e33b833b0cf219ec1178cad02fb005c997416b8cca19dc0b582c7058a3bc20b5cf990cee20da0adc67b002d05669978c7e82af03e4673939282a708847f741519406005a0a4c019002d026e04d821d1c962db2076c0ed060d04de1808b18811705f40458369034209bc1ad9061006d02261b48089013a028c0b5817d02f204da00bc01701da258209eca3520ee295209ccd33171d04a627a8912803f14ec8894017802e03b489a8307099e1a1c4608e74802f005c341801f0252224c1b689a7008104a61838915003f007c07683072012133c585401f84ba224200bc0ed002e0c1c2ac801e802f0c1c2ac900d0fde0c1c2ac809b043a19bc7db93a30e9a0c3c18489df05de005a091c129146904868999186823b428c0264115948a043614a8a34820f1a943aa40ff843a05ba07ac3871bfe1ae206fc4fb09de30c2022c0450b3a0bec688867901be26da076d1350019005e2cf801681c70da430d409581260ce202dc8630cba1ffa028c79d008b08a472b401786ce19e4134896d02e203fc94e8f7e801b005c501801700121a2c33780450786003c0288a3509f64d0c006934b1549014600b804504ba0492022c0170012025200bc68b0aea03b426786c10aa62eb402d814b00a2360c022821d01c603b4345893b123e28ec00b84f914fe2d2a076c68b0d0e19f416a86870cfa038c51c40df845601e61e38006802f0fb402d814b0cf218a404c8017075e257c800405b80b601e436f84cf06de037c0718957071a2a8a06fc6df06de224c06f80e39e3a18b43379075021a392a06fc6870cae19bc51d8eef1fae2c3a03cc68b0d0601e42af800f008101e63458079275e1a0c5b0800f1b09016e345868300b6037c007855f275e2d8206fc6870cfa15a46ba86df1e3a224c36083a706de18b407180df15c62afc44d81b51cea273206fc66f0d2a4e6c7778e4b0ef209f483b8ba280b71a1c33e868b0ca619bc06f86df06de038c02d8be51dde2be2071c6870cfa19bc5578eef1651016e9b589431136016a06fc683121a) (q (ReplayFast.packedGroup 6 0x1c0a341fb800e197a0fcc007153d07de0038b6483eb001c66d41ed800e177a0f5c00712b907a600382e083cf001c49e41e5800e22da0f1c0070a0907860038ba483b7001c5f141d9800e308a0ebc00716f9074e0038ada83a3001c5a241cf800e2f320e6c0071851072e00389c6838f001c4fe41c1800e28320dfc007139d06f60038b2c836b001c5a841b3800e2dba0d5c0071535066e0038ae68313001c57b414f800e2b1a0a4c007158104a60038bb4824b001c4684121800e2af208ec00713d104360038a5a81ff001c54040ed800e2aca075c0071449036e00389dc81a7001c51e40b9800e29b204dc0071491026600389e28107001c545406b800e281a033c37f16a62eb43608d7505f645fc0cd80d30de2056c2e84059800e2a82026c08d1621011655b803c80870bec042401789762f7c03c80b31051001e0a4800701da1a0c04d8040800f001c341814900810036042896d02e237441b3817104d20492003c0ed099e03b431093a3009a07bc07c800d10261f1c6db83110b4a171c00391f901b6291c09480170766053c033818901d62b2c85181fb048a12c45f9803d082e393c7898ef70a260adca00401780d603fc18f8120800f005c0038059002e001c0768621009a1694021809903560472021c007043a4e8c0f780f9001a206c3f188130ec236dc02280b904524004086812901060fbc7f884e4802f03b40268043002d02667fe8fec80870ec4021404d809a02641ff82090d9d06ae2dd90891ffa03aa0d4c0090081042e31282a302160aa20d2c5250079068e33a88228343022421040519a220bec028904a833b03648c890470aa61b7c78e8325018a13aa02ec22300b904be0978c6a83370d9c18c41998d4a352a045cd750079000e001808a832b000c676418f800609da0c5c0031f390626001894c830f000c695418580063b3a0bec00322d505ee0018c6482ef000c555416f80062bfa0b5c003136d059e00187dc82b7000c9654159800641e20abc0032771054e0018bf882a3000c0de414180062f12092c0032539047e0018588821f000c7c340ff80060f6a075c003165d038e0018b4e81bf000c56440d580063e12064c003196102ce0018ff68143000c1d2409380064182043c0030d550216001866c8107000c33389f68103008c01285ae80c7000c616866c809b005c00c8063060e020c04086210b3e0ed41e480850062082c106870f009902161e4822c81070f0c031408180c6049400b407f8a6600f2031cae10142054400b80f90032018c578407980061c52035c0f9024212948998c3c807b298c01e8a3280c30ed41e48ad6808f13f407c403d80c2021c06c8079010a020c030807f007a2ba4040806b127d00f6030803d16be024c03086bf008e1ed40ba4093950a0a5c4ce40859882018435f808315d6006404240839686018203cc08307ea024c030c06101da2a52030ca9500f203245218061146501e606a8a8f007a01e45568a95001a204c3b0803d0196001c10e80b3146501e650d8041152a003440c86db10261d44531807901fe001a03cca95001a20743c5808114c60e2c1b7803d00824e8c00688190db6204c3a8816f0fda087431680791fda497c6dc80e30df23bc206ac5b1019301040a48a94812f0cec2c94095892203e201ec175007a020a037cfe9012e4b6201ec095152a00f4519812d019201bc2b483a70a022b8406f924b1a9e427c3428213212641fc10e881310360bd417b811f0e4e1c640b38735039e03540ca40df80de15a41d38bd90442492a06ac34702ed032604a8017152900f604a89d514121404064803d213227fa064c06f0ad2025450483a70a021a14409876113aa42cc9a78127020243044f0409580de48541fa809480df2a340378083164619d435d897680df28cc0378a8c80d713f4035406f8106018c03784950cea2222023ca83008e286a037c4950cea2f6c74f8aef0032037a031c49509f612ba030c153002d012e001810e80874e8c6db83c9180d00f6096813113fd00e62cf85a10b460f240c2400380061a7c35180390cf208bc02583990416268a01cc03903da056c001816b0cf21a8c33b869f196a4cbc1ec82aa8073000c35086a30cf6070434f816b0d4600e4155815b0cf219dc0ac403987b2000e021800302d619e433b80610b8e03240318c5d199632ec9bc9055205a1b8c01c83f50bfa338a01cc16b0cf219ec362806f195600e401e9203028a3202031c677019201842e38043000605ac33c86a30d3e018c117920312aa008c0fd80d526f20504662938b205a1b8c07583f50bfa340a0a0c16b26f2050433b869f02d61a8c33c822f12aa07ec01192030b8e03ac371902d27160d0c00041418cf219dc1fa85fd184d03ae33d806f007a051464140d581921a7c0b586a30cf2018c117895503f60a9c33b80610b8e010c0018c6918b619049c58c6f18e21d0c2fe85d70f360fd407540c98192082c02c839880d3005c03440c982d6018c671816b00c632ac0218cbb03fa317401f800326f2338433b80610b8e19e42fe83f50d8a1b8c816823d271e175c2468cd880c719dc02180610b8e000c0b586790d461a7c06a806318d2316c320938d18de31c43a185fd0192175c3cd83f5055603ae63193032785018e0308677008603542e3800302d619e4351869f26f2018c6628641198e) (ReplayFast.packedGroup 6 0xda40bb800f000600bc0008135082e19a430e808d0cd6055c1808645099217ea001c00106d205dc09a800f082e005c0178dc100060d7c00d862d0d5e0354116803d0172237c009401b9b9208b2001c0171b820da40bb880d0f9a000409a801b04de126c75d800f082e00e40b482ed0a1e151435e86371f4200cc04f80032222024c1dd83c724ba029201ec18911be076a019c3690002005c6e081770072006c09a826f05da20343e681690a1e151435e862d017200041b48177002e370446f804c8037003c20b8001005e0da40bb813500ea08b2007c0330002005c01c802f06d205dc6e0800f026a17fc40687cd0a2605a409b836106c60944334801b0c3218dc35780d5203d00ce000801700720da40bb8dc1026a3e0440685450f9a144c0b4803d008a00cc2d586170c5a014403283b303ea41d2032c26f011a29e2028c0010081011600b8dc100720da47c08545101a1f342898169011a01141aa8acf0d721a6c3b44045802e3704000803906d205dc7c08545101a1f342898169007a1b5c3c28823005e07e4007813506be0dbc02280d50d5e185c2c6805103661a040de405183f20e3c04d868101d901161b48177002e000401c8dc1101a1f34289816906be3e042a2803d026a011434d86b50c5a370440586db009a0884145404d83d241d2022c0870d5e069a01ec02f00020da40bb813504de09b404686c70c2a1af435a838306aa1a6c042817d008a2da43b4803c808b1094072809f1842070a01ec0dd01c602ba01cc4b3010500be000804100020da40bb813526e609bc13686351296003c9b68039005e34f42f34039874604d42d28757078e050200bc00106d205dc09a801726e6252c00081350b4a0da4996853f243612ec181835b0ed20e7406f401786d205dc000813503f200e400b8225031219d41e180138026074a00bc36902ee00e4007801703fe06ac33a86d70ffa02e47b383bd04f9005e000813506d24cb42d88223000212ec00b834100f217d4765403980020da40bb932d026a03b451a81bd05ba00e400b827d100900e62cf8ad4801f003c17d80012436163401c890d03fd003e1b48177000204d46e0803d241e18b4022880b0db6013400781f50c8501361b4817700020dfc01e813515a2370440587db03f246a40ff404586d2344c17d849b1f42205c309817704da04e404f8093222212645df80a4807b0da40bb8dc1000200f404392ff0302205c1298169026a15143568045027207fc0a6819b14c206d416e80a6808b0dfc119814d0086066c0da859f167e07fa01ec36925fe06040b4869b0a7e4a2c2a2814d0105002e0c0823b05050006000800b15e607fa000c00b04f60da40c880590c4a35cc0d08b5d04d2022405d85f712160cec0008f051b860adc1018ec11f9a3532014c4190cea201c40688231fb61f343ec86031eee196432d82531ede0c240b4821d06c2425460b401588fe098a005c3690c52034c0658aad001600a4022803d002a0bec9458817241e126c129804d03f218ec74b80510126434c6cb404d8c5a19d46ea8058802b0cec01e8369008a18a40698aad00b2005406880e11f060a8c155825304ca028c026806503f1013606586290c763a5c9b6839b009a44ca032c67502fd005601e83690c52019400a82aa80cb18a40058029007a046455680cb04c60da402281770146027425580e502f20e0c56683af03ea0a1c79b401586d218a401e800b0052046460b8aad0196098c0bb80d300b20b647c9801502d6060c1b78064830719d410383eb0832379c0ed4065819618a435c86bd00ca2ddc2ce8e97030905ae00a8bd506d2002c014835506b635f435c411986d205dc136838105460b2435e403d86d218a40bb80d3023209b4960803c823308ac1148369008a034c08c859d007a0bec0b5411984520874069824b0232060a022c62912bd00a61b4862902ee4cb41b486290a8a05dc0698675155a01640658029008a07e410981cd03b24ac40f7827484271064751823f150901165568059051e10648a587f1042500a61b4862902ee2ab49b783c9076a1ac40148b10807b08740c1400b955a032c1b48181047620e400586b106be19ac18d8258801708ec0c08369051a011401e808f0752002a147c0cb01fd002e3b4800a851b060411d825c8517076c99c81ce851311f4131412d83a204b40e342879e8214247344285877a2e42141c18b041200f2039c3f500e5078e1fa81e281f30fec07c427f89ee03e213ec49501f109de1fe80f884eb13bc07c42678a0e150a131c507086d097e2838ff8807b149c01e425d8a5200f212cc52b00790956296803c849310ac01e4247886200f2120c519007908f628a803c8303060401e423b8a6a00f211cc5310079077e297803c8317130c01e40a18142062a033cb5d00cd040602b810080bf077c02f4237859e0a7a052c0a5079508ce3338d608463487c2b9422d83f2089658a81fe83df07bc34442219b82237a04bc49303a100be2f784a503ea07b404b40118cea004463d4007805e001c51a421ba116075a10cc1c7062e35fa040c0810109084e6e0880a841f3fa450a420193ce276c4f882012235083651a8a55148a42c2104c55d0079081e7c581ce84031dc43b0874d14ee41da003c007189107fe0038a9c8307001c0c14123800e048a008c007002100be003802e828f)))) (q (q (ReplayFast.packedGroup 6 0x1c0068a610e0e0932006c001000e0bcc00681eb10c50036104800f0006124c000800705e6370434a878b10161eac0068863024e004c0b4825d082e110c04881c30d3a3a6c1c640138002370400188071fb6001c3a6821d1046418c40586db23c2323c1b78e9b04a61af431688dd0c8e066c16c8ec4801b001c00187810499001e001856900360742001c007000601640d5808b001a07fc41e80fe801b1b040008235001a07447f580090031003636082350116000402c800d03f2004c06986291016450c3d58e97012a2fb2009c67501a500360458419000218bc8a587f10f4e202c06d864f0f95001e00181ab0002001c0068feb0012051a006c00701161b0402c800104ae1e9c95d8c3f0fe21e141b790ed1eee47240e74007837a022c02c81d1083200041a281f701da1b047818007199e005414486b4800f181c8918eee800706ac06986c1000609ec004814b0026061a001c00303ca28d402a81ff00661d52001c1ab0172087c07540018002007c086400180060434004800100b2003400381eb06ce4bec129837f01a61b0c31682090d79001e00080d3001a005c00392850316082427240078002022c00380d30cea1a543b3880d0e5a009c03481e703f601ac10492bf043a062c0d2825506ce1a9434d82810d720b641ac82a2804f000406990c10132065c0c58209004d003606986750002016400680290832006410c801680530004069867510161fc4133836715e607fc41c803d002e00ac014403d86ce4c146bf402b8c5a1abc3018f770cb2094c954930e8053000400380d30cea00a42a286bd06de00ac0698675101a1eb45f6856b256100ae7f48a608053223c003400d8002034c02c8067001a18a40ff883d002f006410d400d8002019c1b3805902a2003406983671e3a18b4014400d802e075a001c27b0c4a043406983670012000c00981508007189400180d31ae619d45ae86950ece00340ff80ff03f2163c06986751016001c249802a807309d4824402f962a08fc4a881f880571f6c36d85b512a61922005c00b000204d2013c16904a9007e0048027001604d41b4801f020e000a013c0d30012020c0f58d148033076409981c68013009c0048019008100260138009067e009c126802b005e42cc1e181f5094a380401c8d4902ca3cfa01cc02b15b200ac013802f21660f0c0fa84a51d2100be00c802f0b8616f42e08645243500be01783c3004e093401580090682280c25281f51c7a3cfc0b18d491f8a3a42017c3c3004e0f240178eff01e2002480c802b004e280c14281f51d2100be0138009005e1a9c843811300562f846c8402f87860f240049087022613645f08f0d0012406406681dd015200648a8402b804e0ef40158040804f002406c40119b3a343413b8a28801300440048027077a17b448784bb07920ed42dc8969005a45ec03190468013009c008800909764a64347818d0d321a6c34e8645076a4d94036904b03e1004600883c9004d004601384bb007242cc0088afb00c2035c5234011804e00e41e190b3005e00240f980b1007a093425281f51bc20044696812d02460594607403d805e01ea01cc027097600e408b904b018e00e60138331027e002444b8027024e0ed44b481e51fd60492017c3bd004f002425d802f0d4a1a6c354853f047214f40d48691007219c440686950e5a1e2c0138a15016a083c1b780430721009e7ae80270b1a00f4042404393660b7450886510326284c0b491ae807300bc29b853f03e6002425d80c305ca299c73d8c9b007100f633482fb00c625040b7402f805e28dc0048dcd005e19d40938a671d2600e68d08a14805f280c25d81a91b9a24342c680430b22040401c8a3b10e200ba01cc90d0cb6373409381a9001212ec2c6804306161d943ed8591007a1a443478039005e018c046808f018a187a01ec4bb121a163402185910352373400493ab005e00e651185b6805f04ec02b80090976301c2cb84b5073a0eb40b786991391006e51a81b51b8220343f1843d003608c2005c00b00a1005e069800f1b821a543b381eb2181004e00b913b03fe003c40387b7002606fc947819a8027003c40587db03463f8400991a903f1004e34d86a5129635946b984170a8a08f40098df50251005e0198017039e06f400e81da802f034c00b86750d2a1e2c0f68390802f00cc2cf93a3001e00641338017274a05540b882472001005e00780330032099c2cf86a90d3600bc0c58209010a1ad435c825505de0dbc30982bd002d00ce29b81df017200e406980330a6e077c01e8dc1001e1a543b38045001a04740998128801b167c006882502a901166e088070f6e167c43182ef001a2c0c094403d81a600cc29b8dc10d2a1d9c34d803d0d720dbc777800f0d3606fc0cd814923d24a2c090403d801e077c29b85451f02105c6e4862d11be06fc079819a8067034c00781cb03be14dc6e08823007202f2017c69b2776090435c888d0109005e2cf810a802737d4288816d00d5003e29d853f0026370400787630355004e009853b0a7e150400b801b052e093200dc0971469005e2498a848027150407f400f8d36151429f86b906de370411d85410d2a201c406878b0f6e1f8c0078013071a2982009c24d0882025c118400f8a7e370429d86a500061aa40ed8a55146a3bbc12d818880171884001c00b00a2) (ReplayFast.packedGroup 6 0x2cfc5174013802e28745ed8a6480230044011807a800701fc0014011805600fc2fc8037005200c406680390022009c0098323019100a601880cd007200440138023005a2f84025402782ba0ce40ea4011805600d401f8039019a033c018802d0046009c00485f917c200dc00d8153028a062c12f8049005220249af804712ca021c22c810900220b6417291f117ea1744129836f064a08040af933702fe2462024c0cd006200d4011802d007e009c2fc8be102a6062c12f8009028a00dc00b803901f612940dd804912ca1144043404f97b62862023c0cb013e0b94084403f805600b401880231156009c1228047003600fc2f586b31d39011e0138245004600d40168ad7006222ac19b808509be00f201cc02b007200cc00493b4807f03440678035005a008c00691e7008e00fc56780a0807300ac00d801701ee041407e8103019e00d4018802d004617e45f085c10b7e009c0a981f3096200240118035005a2b5c00b803726be032c09c9111082e016499183270646174401e82490a8a14343e487cf1fb61edc3c58039009e003c0ba4039807229841c885a7123a195450c4059882e005c1298fa70d8e092401d803f06de151428687c90f9e1edc3c58779027a0e3401c8a60805f00f418e8084801b175c01f803b07e20c740504005801a00dc01780050012001e39f85b9000d012631385f8801b00340248009002e356c02e806114c201645324061801201246bd800d000a006c0d1908b2342218c83a8fe105be0b6c32e82f70c5a00fc01d8545041242a47c0850f1a4211ac0e480be80bb356c00b8a31146a01662798174809300240244057802e294452587b514a901260028049022600dc017840b2545000614d800080ab02ac000405380e20002028c8890001013613980008097044400040478dfe0002022cdf30001010e586800080831b74000403fa5be000201ed277000100ee9098000806f1afc00040338bda000200ec5f30001004e7d28000801b00048c88001001a001400d85f1003a009c0198327002600dc0ba4013858a004c12540379e52058c71c40338002006c01385f10be63b6c77a905d05ca308408f817502c600240a58e851c6249bc2508be71f32044c1908037042e020200ec0010be217cc006801d006646948a94033947228dc5958e1e803b006c01f81fd003a1cc4399902d0dca361c05b912e803b07f401f800d006600741134033801a466200ec27b05ca2ae2006c00101de0074006803f03fa361c37186e5205a1ccc01585f30066017401e4033844e09ec533400d80120074002802702ea00cc2508143001a0aec3a085bd01c500360c8801b062203bc7688e7f02c606bc5f3819f1ed638ac6d090a9064200ec0068f9f06be1b9475c905f247209c2019c00117760aec768816304d638aa017c68f0001009e19c801a803b002400284a1000a007407780271d6a00fc6c386e520be050c0c8910d1b5606b47424027800236a4000800500360ce4610831f0646056c909401d800a007c15d400580020014013802b0be200bc6f8801d0822346a017cdbd000100760198dfb01de0014017827b0056384c0138c87003a010c0208df68087082c733401d800206740398d87003a2e6c4e5931a8083080c371906d205a25246fe938a80670004015801b0d1a41747c182b91bc10016019802f1fbe0004013802b1bf63e0c017827b0036384c3468c8705720a6c6ae910905d6346c0028b9b01ce361c00e86e90dd61f0c97781e280670004013802b1bd600bc13d85f100361a340198d1b01de00fc6c386e30dca41b48168733007a37c4802824f1b5237dc19182431c8a17fc2e8403d8562422c7a8403380020b64013802b005e37ac2f8801b190e00cc6f8833906220ac41ec812b000900ce80283d9054100be0008027005617cc709800905ca37ec533822f1bd6285416e8a110f4a067496b402ba3220002013ce151c26009c70480f90dce346a014c5c1224d009e0008027003638543468598804f00240008e150bb637c42f685c7004e346c0628e170736321c1e892b30796014c6f5843d000a07148be8dfb0e760b9482f827b101d009e000839b0362034473b85ed001227ba00fc1730001005600a89bc803b05946f0401ba08e000200cc27f008e2a1200ac015150e000400b8a8514c205cc6bd8fe9000235ec35f836f0d6e002e316800a802f06740004015800200540ce8a84802b000453086710d7e00545ed8fe9111229045188a1906de09f42498795132640740a586b90d6e1b7453e821d05b229446ab8b0104c2449200ac12f14c219c43258bdb1fb628c450c907b00de2942009c0090941003e0608a34801b03a46c3400b84fa41d2003c0e316b50006004800101a5000e124845a8003001c36080010006012c00f4003800607ac003808b049a002c33a8707206e0782005c129217e01aa001c007049a020c00086c1021e000c33a8707029239640f04007849a020c006800b000d0036006824d010604c433a805b15ba13cc203801f038201bc0ed400d849a020c003c1311fd604c452a84f300b5000e0b3830c8003002407f80011b82000c003800d0926202c3d58bed00b200740ff802f0d323a6c75440019b82000c006849310161eac0008bed00b100060008dc10006201c7ed80070e9a00740ff802f044618940a7400d8002)) (q (ReplayFast.packedGroup 5 0x97c003400d807e00dc002804102ea005c03b8009003211bc1ec8015001a2cc4189800300fa004413c8da3054200044838de2801b006c01b800500820034015400582ea0024002800f0047005c51a80371af628c451584f3181e2f6c517810f1421003e0028003006e007c02280571fd619d400b800f026229f42498050803f007c0988003006e3fac02b401f94c219d4027401d80360154001832502363a1c01e400580360014192801703e600040ba815f0dce00aa003c2091f5a00ba002c01b008600ec0028237007a005401580071cee018a002c01b007600f400b81f3000200540158005003e0074003808500c60c848f3802500f60cb200fc02b0bf2001400d803d002e07cc00080150056001c04280630642102c196400789be473a002c009002e000c00a8669066e0a940f98001062204bc6e98dd71bb21dec6ee4003802a00ac01b82fb06fe4a2c02580f5008600ec19b866702b208dc95c881724c1000600a80370012050c00380410002000c1bf804b102e1dac11b803a800700dc004812700063fac02b81748007001400b8009000e007c10680010286049c0158037004e15040bd81b70046188c2068002804f001400b8007003e0834003801f123e002451b8a3100a6009c5534023923e1d6440387b710b628c2002c0010012001c00f82bb0eb200dc0208143002e049c312804506d6063c0dc8199042e0aa416c8f831b3e094c0028029046e00ec1b7802d146a3e2c011402d9b660fac52a8493173d00a60048143008a000401b818f047649bc003801f057606e40cc8f8316d2189430b862d0012050c0008037031e001c00f82bb0372066416c8759100100060048007003e0aec01b804124de050c25080150b5e065402587b90fce00a4022836b054201341548001005a017c2e84029800e007c01b804100121d640938175002600a48d08a2b14c228543c740298eb2201c3f281750052299c52f8e1f164e13cc02d8038800f0024003802a805b005c77d910926ad008e2498b1e802b006c01583230076176401b82d30ba202b410a821100622e1401e80170012012410480c90942097c01181f312ca005408589071ba637646ee83491425008e00d800906460124015803b015a032401e82090062097c2508047005a0b4c2b28011003e005c05984b10bb200dc2e88215042200d40118545170a0c9c1e98f4b021e027c20b850d0f921f1c7ed87df022a05d40b087a50add00be00d8209031600ba024c0370409011e00b8efb000244240dd403f8002357201cc2dd1421005601c801526762f2a01cc175002e07cc0a1812f14c229942798de28053288416e8a68804f) (q (ReplayFast.packedGroup 2 0xc0028033008205d400380090016057c0f984bf008a0f2a005c01b000a00ac1928321007600f426f81588013005c00481f30002470c0ba801f0045002600d802b000a00cc0038175006e0104000800902be1d64192803b0016004a003c005006e0104001800107b201dc03e807b019a008400681bb003a) (ReplayFast.packedGroup 0 0x1b067200dc00b802b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34196 : (runProg 6 (evenMask 217) (s34196,get4 s34196 0) p34196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h96 h98 h107 h108 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z819 1),Z5014,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u98 Z1845 98),Z5670,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2735,(R Z7132 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4162 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5146 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6126,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R (R Z7413 u16 16) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4679,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5316 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2262,Z6670,Z2262,Z2262⟩,⟨Z3390,(R Z7646 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z635,(R Z4839 u76 76),Z635,Z635⟩,⟨(R u127 Z1594 127),Z5467,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2500,Z6903,Z2500,Z2500⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,(R (R Z5068 u20 20) u84 84),Z881,Z881⟩,⟨Z1897,Z5713,Z1897,Z1897⟩,⟨(R u126 Z2803 126),(R (R Z7198 u16 16) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z289,(R (R Z4263 u90 90) u96 96),Z289,Z289⟩,⟨Z1123,(R (R Z5188 u20 20) u84 84),Z1123,Z1123⟩,⟨Z2069,(R Z6322 u16 16),Z2069,Z2069⟩,⟨(R u126 Z3205 126),(R (R Z7475 u16 16) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R (R Z5342 u90 90) u96 96),Z1370,Z1370⟩,⟨Z2336,Z6759,Z2336,Z2336⟩,⟨Z3446,Z7718,Z3446,Z3446⟩⟩,⟨⟨Z680,(R Z4879 u76 76),Z680,Z680⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5511 u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2541 121),Z6954,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3988 u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5092 u20 20) u84 84),Z943,Z943⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5817,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u56 Z2888 56),(R (R Z7255 u28 28) u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z312 7),Z4352,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),Z5233,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6422,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7516,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4777 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5367 u90 90),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2394 126),(R Z6829 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,(R Z7760 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z702,(R (R Z4914 u20 20) u84 84),Z702,Z702⟩,⟨(R u98 Z1754 98),(R Z5588 u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u98 Z2602 98),(R (R Z6997 u28 28) u108 108),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4083,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z5994,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R Z7333 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4488,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),Z5271,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2230 107),Z6514,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z550,(R Z4802 u76 76),Z550,Z550⟩,⟨(R Z1497 u125 125),(R Z5404 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2441 127),Z6884,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3564⟩,⟨⟨(R u71 Z746 71),Z4958,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),(R Z5634 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2655,(R Z7077 u16 16),Z2655,Z2655⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5034,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,Z5683,Z1851,Z1851⟩,⟨(R (R Z2744 u54 54) u61 61),Z7153,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4176 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5153 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2031,(R Z6162 u52 52),Z2031,Z2031⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7438 u16 16),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4735 u76 76) u90 90),Z386,Z386⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5321 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,(R Z6710 u52 52),Z2310,Z2310⟩,⟨Z3422,Z7667,Z3422,Z3422⟩⟩,⟨⟨Z647,(R Z4847 u76 76),Z647,Z647⟩,⟨(R Z1600 u96 96),Z5482,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2505 u108 108),Z6919,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R (R (R Z5074 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨Z1903,Z5736,Z1903,Z1903⟩,⟨(R u126 Z2816 126),Z7209,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z293,(R Z4283 u90 90),Z293,Z293⟩,⟨Z1127,(R Z5198 u90 90),Z1127,Z1127⟩,⟨(R Z2079 u120 120),Z6350,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3209 126),(R (R Z7479 u16 16) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z441,(R (R (R Z4758 u20 20) u76 76) u84 84),Z441,Z441⟩,⟨Z1379,(R (R Z5347 u90 90) u96 96),Z1379,Z1379⟩,⟨(R Z2345 u125 125),(R Z6786 u16 16),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,(R Z7723 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z686,(R Z4885 u76 76),Z686,Z686⟩,⟨(R u65 Z1703 65),Z5525,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6965,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4011 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R Z5100 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1951 98),Z5841,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7279 u108 108),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4391,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5247,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6446,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R (R Z7527 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4785 u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1461,(R Z5375 u90 90),Z1461,Z1461⟩,⟨(R Z2423 u43 43),(R Z6843 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,(R (R Z7768 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z4921 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1758 98),(R Z5596 u96 96),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2630,Z7022,Z2630,Z2630⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z6010,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7357 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4559,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5285,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z6562 u28 28) u52 52),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3355,(R (R Z7595 u28 28) u52 52),Z3355,Z3355⟩⟩,⟨⟨Z599,(R Z4809 u76 76),Z599,Z599⟩,⟨(R u126 Z1536 126),Z5429,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,Z3572⟩,⟨⟨Z754,Z4977,Z754,Z754⟩,⟨(R Z1791 u43 43),(R Z5645 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2663 u123 123),Z7089,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1860 98),Z5689,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2758,Z7162,Z2758,Z2758⟩⟩,⟨⟨Z247,Z4215,Z247,Z247⟩,⟨Z1112,(R (R Z5167 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u56 Z2042 56),(R Z6226 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R Z7448 u16 16) u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4743 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5328 u90 90),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z6719,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,(R Z7676 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z652,(R Z4860 u76 76),Z652,Z652⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5490,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1914,Z5766,Z1914,Z1914⟩,⟨(R u56 Z2828 56),Z7222,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z298,(R Z4292 u90 90),Z298,Z298⟩,⟨(R u7 Z1135 7),(R Z5204 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6377,Z2083,Z2083⟩,⟨(R u127 Z3247 127),(R Z7491 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z456,(R (R (R Z4763 u20 20) u76 76) u84 84),Z456,Z456⟩,⟨(R Z1390 u123 123),(R Z5353 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2380 126),(R (R Z6791 u16 16) u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,(R Z7749 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z691,(R Z4899 u76 76),Z691,Z691⟩,⟨(R u98 Z1743 98),Z5540,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2560,(R Z6978 u108 108),Z2560,Z2560⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R (R Z5105 u20 20) u84 84),Z969,Z969⟩,⟨(R u98 Z1961 98),Z5858,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u57 Z2937 57),(R Z7295 u16 16),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4416,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5252,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2159 u46 46),Z6470,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3325,(R Z7557 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4789 u76 76) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5380 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),(R Z6867 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3528,Z7784,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4939 u90 90) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1762 98),(R Z5610 u96 96),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2640,Z7047,Z2640,Z2640⟩,Z3750⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1070,(R (R Z5128 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7377,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4575,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5292,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,(R Z6594 u52 52),Z2254,Z2254⟩,⟨Z3373,(R Z7619 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z615,(R Z4824 u76 76),Z615,Z615⟩,⟨Z1554,Z5443,Z1554,Z1554⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6892,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R Z806 u76 76),(R Z4986 u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u107 Z1808 107),Z5656,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2700,Z7102,Z2700,Z2700⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z5063 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨(R Z2767 u125 125),(R Z7178 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z270,Z4231,Z270,Z270⟩,⟨Z1116,(R (R Z5174 u20 20) u84 84),Z1116,Z1116⟩,⟨Z2057,(R Z6286 u52 52),Z2057,Z2057⟩,⟨(R u126 Z3201 126),(R Z7468 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4747 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5335 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2328,Z6742,Z2328,Z2328⟩,⟨Z3437,(R (R Z7693 u28 28) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4864 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1680 u34 34),Z5497,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u57 Z2524 57),(R Z6940 u16 16),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3649⟩⟩,⟨⟨⟨Z35,(R (R (R Z3978 u20 20) u76 76) u84 84),Z35,Z35⟩,⟨Z917,(R (R (R Z5083 u20 20) u84 84) u90 90),Z917,Z917⟩,⟨Z1922,Z5772,Z1922,Z1922⟩,⟨(R u127 Z2866 127),Z7243,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4327,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5215,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z6398,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7507,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z462,(R (R Z4771 u76 76) u96 96),Z462,Z462⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5361 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2388 126),(R Z6808 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R (R Z7755 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z696,(R (R (R Z4908 u20 20) u84 84) u96 96),Z696,Z696⟩,⟨(R u98 Z1750 98),Z5568,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2589 98),(R Z6988 u108 108),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3712⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4059 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1044,(R (R Z5110 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u98 Z1968 98),Z5974,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2945 57),(R (R Z7303 u16 16) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4447 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5264,Z1182,Z1182⟩,⟨(R u98 Z2180 98),Z6506,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3333,Z7582,Z3333,Z3333⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4794 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1487,(R Z5397 u90 90),Z1487,Z1487⟩,⟨(R u127 Z2437 127),Z6873,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3546,(R Z7825 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z739 71),(R Z4946 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1766,(R Z5626 u96 96),Z1766,Z1766⟩,⟨Z2646,(R Z7070 u16 16),Z2646,Z2646⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4147 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1075,(R (R Z5134 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z6074,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7386 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4644,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5298,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z6650,Z2258,Z2258⟩,⟨Z3384,(R Z7633 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z628,(R (R Z4832 u76 76) u96 96),Z628,Z628⟩,⟨(R Z1579 u63 63),Z5452,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2488,(R Z6897 u108 108),Z2488,Z2488⟩,Z3596⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5000,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1825,Z5661,Z1825,Z1825⟩,⟨(R (R Z2715 u84 84) u120 120),Z7122,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1847 98),Z5680,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7133 u28 28) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4163 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5149 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z6130 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R Z7417 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),Z4716,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z5317 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u43 43),(R Z6682 u52 52),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3413,(R (R Z7648 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z638,(R Z4842 u76 76),Z638,Z638⟩,⟨(R u127 Z1595 127),Z5469,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2501 u108 108),Z6905,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5069 u20 20) u84 84),Z882,Z882⟩,⟨Z1899,Z5715,Z1899,Z1899⟩,⟨(R u126 Z2806 126),(R (R Z7200 u16 16) u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z290,(R (R Z4264 u90 90) u96 96),Z290,Z290⟩,⟨Z1124,(R (R Z5195 u90 90) u96 96),Z1124,Z1124⟩,⟨Z2071,(R Z6325 u16 16),Z2071,Z2071⟩,⟨(R u126 Z3206 126),(R Z7476 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R (R Z5344 u90 90) u96 96),Z1372,Z1372⟩,⟨Z2339,(R Z6764 u16 16),Z2339,Z2339⟩,⟨Z3447,(R Z7719 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z681,(R Z4881 u76 76),Z681,Z681⟩,⟨(R u65 Z1698 65),(R Z5516 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z6955 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3992 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,(R (R Z5094 u20 20) u84 84),Z954,Z954⟩,⟨(R (R Z1948 u46 46) u54 54),Z5821,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7259,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4371 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5235 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6426,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3302 126),(R Z7518 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4779 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5369 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2396,Z6833,Z2396,Z2396⟩,⟨Z3506,(R (R Z7761 u28 28) u52 52),Z3506,Z3506⟩⟩,⟨⟨Z703,(R (R Z4915 u20 20) u84 84),Z703,Z703⟩,⟨(R u98 Z1755 98),(R Z5590 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u98 Z2605 98),(R (R Z6999 u28 28) u52 52),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1053,Z1053⟩,⟨(R u7 Z1986 7),Z6002,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z7337,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4531,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5272,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2233 107),(R Z6526 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z555,(R Z4805 u76 76),Z555,Z555⟩,⟨(R Z1498 u125 125),(R Z5406 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2443 127),Z6885,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3566⟩,⟨⟨(R u71 Z748 71),Z4964,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z5636 u96 96),Z1788,Z1788⟩,⟨Z2658,(R (R Z7078 u16 16) u108 108),Z2658,Z2658⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z5036,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,Z5685,Z1854,Z1854⟩,⟨(R Z2745 u61 61),Z7158,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4183 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5155 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u56 Z2036 56),Z6190,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7442 u16 16) u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4738 u76 76) u96 96),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5322 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2313,Z6713,Z2313,Z2313⟩,⟨Z3424,Z7673,Z3424,Z3424⟩⟩,⟨⟨Z649,(R Z4852 u76 76),Z649,Z649⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5486,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u108 108),Z6920,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R (R (R (R Z5075 u20 20) u84 84) u90 90) u96 96),Z909,Z909⟩,⟨Z1905,Z5741,Z1905,Z1905⟩,⟨(R u126 Z2818 126),Z7210,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z294,(R Z4286 u90 90),Z294,Z294⟩,⟨Z1128,(R Z5200 u90 90),Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z6358,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7481 u16 16) u52 52),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z446,(R (R (R Z4760 u20 20) u76 76) u84 84),Z446,Z446⟩,⟨Z1381,(R (R Z5348 u90 90) u96 96),Z1381,Z1381⟩,⟨(R Z2346 u125 125),(R Z6787 u16 16),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3455,(R Z7735 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z687,(R Z4887 u76 76),Z687,Z687⟩,⟨(R u65 Z1704 65),Z5526,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6966,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5102 u20 20) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1955 98),Z5845,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z2933 57),Z7280,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4399,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5248,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6450,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R (R Z7529 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R (R Z4786 u76 76) u90 90) u96 96),Z493,Z493⟩,⟨Z1464,(R Z5376 u90 90),Z1464,Z1464⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z6844 u28 28) u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3522,Z7776,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),Z4927,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1759 98),(R Z5598 u96 96),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2632,(R Z7023 u108 108),Z2632,Z2632⟩,Z3738⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4116,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1060,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1060,Z1060⟩,⟨(R u7 Z1993 7),(R Z6014 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7359 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4561,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5286,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6574,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z602,(R Z4811 u76 76),Z602,Z602⟩,⟨(R u126 Z1546 126),(R Z5433 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z6889,Z2459,Z2459⟩,Z3574⟩,⟨⟨Z788,(R Z4979 u96 96),Z788,Z788⟩,⟨(R u107 Z1796 107),(R Z5648 u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2665 u123 123),Z7090,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z5059 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,Z5691,Z1863,Z1863⟩,⟨Z2761,(R Z7163 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z267,Z4226,Z267,Z267⟩,⟨Z1113,(R (R Z5168 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u56 Z2044 56),Z6246,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3121 u108 108) u123 123),(R (R (R Z7449 u16 16) u28 28) u108 108),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4744 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R Z5330 u90 90),Z1352,Z1352⟩,⟨(R (R Z2320 u46 46) u61 61),Z6720,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,(R (R Z7683 u52 52) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z657,(R Z4861 u76 76),Z657,Z657⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6931,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3903 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,Z5768,Z1919,Z1919⟩,⟨(R u56 Z2832 56),Z7227,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4296 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5206 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6382,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3257 127),Z7495,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z459,(R (R (R Z4764 u20 20) u76 76) u84 84),Z459,Z459⟩,⟨(R Z1391 u123 123),(R Z5355 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2382 126),Z6794,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R (R Z7750 u28 28) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z692,(R (R Z4904 u20 20) u84 84),Z692,Z692⟩,⟨(R u98 Z1744 98),Z5544,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),(R Z6980 u52 52),(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,Z3696⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4027 u76 76),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1023,(R (R Z5107 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u98 Z1962 98),Z5954,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2939 57),(R (R Z7297 u16 16) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4427 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5256,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z6486 u52 52),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3326,(R Z7568 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4791 u76 76) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5390 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6869,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3531,(R Z7785 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),(R Z4940 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1763 98),(R Z5611 u96 96),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2642,(R Z7053 u16 16),Z2642,Z2642⟩,Z3752⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4131 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1072,(R (R Z5130 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6029,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7383,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4623,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5293,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,Z6634,Z2255,Z2255⟩,⟨Z3375,Z7620,Z3375,Z3375⟩⟩,⟨⟨Z620,(R (R Z4826 u76 76) u96 96),Z620,Z620⟩,⟨Z1556,Z5444,Z1556,Z1556⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6894,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3593⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4989 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1814,Z5657,Z1814,Z1814⟩,⟨Z2706,Z7107,Z2706,Z2706⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z5065 u20 20) u84 84),Z859,Z859⟩,⟨Z1893,Z5700,Z1893,Z1893⟩,⟨(R Z2769 u125 125),Z7182,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z272,Z4236,Z272,Z272⟩,⟨Z1118,(R (R Z5176 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2058,(R Z6305 u16 16),Z2058,Z2058⟩,⟨(R u126 Z3202 126),(R Z7469 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5338 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,Z6743,Z2330,Z2330⟩,⟨Z3441,(R (R Z7695 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4866 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5499,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u57 Z2525 57),(R Z6941 u16 16),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5084 u20 20) u84 84) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,Z5774,Z1923,Z1923⟩,⟨(R u127 Z2868 127),(R Z7251 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4331,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6406,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7508 u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z473,(R Z4772 u76 76),Z473,Z473⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5363 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2390 126),Z6812,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,(R Z7756 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z699,(R (R Z4909 u20 20) u84 84),Z699,Z699⟩,⟨(R u98 Z1751 98),Z5570,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2590,(R Z6990 u52 52),Z2590,Z2590⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5113 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1974,Z5978,Z1974,Z1974⟩,⟨(R u57 Z2946 57),Z7314,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4464 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),Z5266,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2185 u108 108),Z6509,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3335,Z7583,Z3335,Z3335⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4795 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1490,(R Z5398 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2438 107),(R Z6874 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3547,(R (R Z7828 u52 52) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R Z4947 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1768,(R Z5627 u96 96),Z1768,Z1768⟩,⟨Z2649,(R (R Z7072 u16 16) u28 28),Z2649,Z2649⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4150 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1076,(R (R Z5136 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6081,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7400 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4651,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),Z5308,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2259,Z6653,Z2259,Z2259⟩,⟨Z3385,Z7637,Z3385,Z3385⟩⟩,⟨⟨Z629,(R (R Z4834 u76 76) u96 96),Z629,Z629⟩,⟨Z1590,Z5454,Z1590,Z1590⟩,⟨Z2489,Z6898,Z2489,Z2489⟩,Z3609⟩,⟨⟨Z811,Z5006,Z811,Z811⟩,⟨Z1827,Z5664,Z1827,Z1827⟩,⟨(R (R Z2717 u84 84) u120 120),Z7123,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z5016,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1848 98),Z5681,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7139,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4171 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5150 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6146,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7418 u16 16),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u90 90),(R Z5319 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2267 u43 43),(R (R Z6694 u52 52) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3415,(R (R Z7650 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z644,(R Z4843 u76 76),Z644,Z644⟩,⟨(R u127 Z1597 127),Z5471,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2502 u108 108),Z6906,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R (R Z5071 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1900,Z5730,Z1900,Z1900⟩,⟨(R u126 Z2807 126),Z7203,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z291,(R Z4275 u90 90),Z291,Z291⟩,⟨Z1125,(R Z5196 u90 90),Z1125,Z1125⟩,⟨(R Z2077 u120 120),(R Z6329 u16 16),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3207 126),(R (R Z7477 u16 16) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z436,(R (R (R Z4756 u20 20) u76 76) u84 84),Z436,Z436⟩,⟨Z1373,(R (R Z5345 u90 90) u96 96),Z1373,Z1373⟩,⟨(R Z2342 u125 125),Z6773,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3451,Z7720,Z3451,Z3451⟩⟩,⟨⟨Z682,(R Z4883 u76 76),Z682,Z682⟩,⟨(R u65 Z1700 65),(R Z5519 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),(R Z6957 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3995 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R (R Z5095 u20 20) u84 84),Z958,Z958⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5826,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7272,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4376,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5237 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6430,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3317,(R Z7520 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4780 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1447,(R Z5371 u90 90),Z1447,Z1447⟩,⟨Z2401,(R Z6841 u28 28),Z2401,Z2401⟩,⟨Z3517,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z704,(R (R Z4917 u20 20) u84 84),Z704,Z704⟩,⟨(R u98 Z1756 98),(R Z5591 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2608,Z7003,Z2608,Z2608⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6005,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z7347,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4539,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5273,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6530,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3352,(R (R Z7593 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4806 u76 76),Z561,Z561⟩,⟨(R Z1499 u125 125),(R Z5413 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6886 u16 16),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3568⟩,⟨⟨(R u71 Z749 71),Z4972,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1789 u43 43),(R Z5638 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2660 u123 123),Z7083,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1856 98),Z5687,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2749,(R Z7159 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4211,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5165 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u56 Z2038 56),(R Z6194 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3115,(R (R Z7444 u16 16) u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z389 1),(R Z4739 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),(R Z5323 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6716 u16 16),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,(R Z7674 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z650,(R Z4853 u76 76),Z650,Z650⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5488,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1908,Z5761,Z1908,Z1908⟩,⟨Z2825,(R Z7217 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z295,(R Z4288 u90 90),Z295,Z295⟩,⟨Z1129,(R Z5201 u90 90),Z1129,Z1129⟩,⟨(R Z2081 u120 120),(R Z6362 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3245 127),(R (R (R Z7484 u16 16) u52 52) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z452,(R (R (R Z4761 u20 20) u76 76) u84 84),Z452,Z452⟩,⟨Z1384,(R (R Z5350 u90 90) u96 96),Z1384,Z1384⟩,⟨(R Z2347 u125 125),(R Z6788 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R (R Z7739 u28 28) u52 52),Z3456,Z3456⟩⟩,⟨⟨Z689,(R Z4890 u76 76),Z689,Z689⟩,⟨(R u98 Z1740 98),Z5527,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 Z2551 121),(R Z6972 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4019 u76 76),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z967 u84 84),(R (R Z5103 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1957 98),Z5848,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2935 57),Z7282,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4404,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5250,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6466,Z2136,Z2136⟩,⟨Z3322,Z7533,Z3322,Z3322⟩⟩,⟨⟨Z499,(R (R Z4787 u76 76) u90 90),Z499,Z499⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5377 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6846 u28 28) u52 52),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3524,Z7782,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),Z4932,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1760 98),(R Z5606 u96 96),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2633,Z7026,Z2633,Z2633⟩,Z3739⟩⟩,⟨⟨⟨Z163,(R (R Z4123 u20 20) u84 84),Z163,Z163⟩,⟨Z1064,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z6018,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7360 u28 28) u52 52),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4563,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5287,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6577,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩,⟨⟨Z609,(R (R Z4813 u76 76) u96 96),Z609,Z609⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5437 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6890,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3579⟩,⟨⟨Z799,(R Z4981 u96 96),Z799,Z799⟩,⟨(R u107 Z1799 107),Z5653,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2694,(R Z7097 u28 28),Z2694,Z2694⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u108 108),Z5693,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2764,(R Z7165 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z268,Z4227,Z268,Z268⟩,⟨Z1114,(R (R Z5170 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u56 Z2047 56),Z6269,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z7451 u16 16) u28 28) u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4745 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5332 u90 90),Z1358,Z1358⟩,⟨Z2323,Z6725,Z2323,Z2323⟩,⟨Z3433,(R Z7691 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4862 u76 76),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u1 Z1672 1),Z5494,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z6934 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3975 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1920,Z5769,Z1920,Z1920⟩,⟨(R u127 Z2862 127),Z7232,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4307 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5212,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R Z6386 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7496,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z460,(R (R (R Z4766 u20 20) u76 76) u84 84),Z460,Z460⟩,⟨(R Z1392 u123 123),(R Z5356 u90 90),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u126 Z2384 126),Z6795,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,(R (R Z7752 u28 28) u52 52),Z3491,Z3491⟩⟩,⟨⟨Z693,(R (R (R Z4905 u20 20) u84 84) u90 90),Z693,Z693⟩,⟨(R u98 Z1746 98),Z5549,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6982 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4036 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R (R Z5108 u20 20) u84 84),Z1030,Z1030⟩,⟨(R u98 Z1963 98),Z5958,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2940 57),(R Z7301 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4431 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5258,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6494 u28 28),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3328,Z7572,Z3328,Z3328⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4792 u76 76) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1484,(R Z5392 u90 90),Z1484,Z1484⟩,⟨(R u107 Z2434 107),(R Z6870 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,Z7786,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),(R Z4944 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1764 98),(R Z5613 u96 96),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2643,Z7062,Z2643,Z2643⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4139 u20 20) u84 84) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1073,(R (R Z5131 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z6030,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7384 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4627,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),Z5294,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2256,Z6642,Z2256,Z2256⟩,⟨Z3378,(R Z7623 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z621,(R (R Z4828 u76 76) u96 96),Z621,Z621⟩,⟨Z1559,Z5447,Z1559,Z1559⟩,⟨Z2482,Z6895,Z2482,Z2482⟩,Z3594⟩,⟨⟨(R Z808 u96 96),Z4994,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R Z2713 u120 120),Z7112,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5066 u20 20) u84 84),Z864,Z864⟩,⟨Z1894,Z5703,Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R (R Z7192 u16 16) u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z287,Z4239,Z287,Z287⟩,⟨Z1119,(R (R Z5181 u20 20) u84 84),Z1119,Z1119⟩,⟨Z2061,(R (R Z6309 u16 16) u28 28),Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R (R Z7470 u16 16) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R (R Z5340 u90 90) u96 96),Z1368,Z1368⟩,⟨Z2332,(R Z6749 u16 16),Z2332,Z2332⟩,⟨Z3443,Z7699,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4876 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5509 u96 96),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2535 121),(R (R Z6942 u16 16) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3982 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u127 Z2869 127),(R Z7252 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4339,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z6409 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7510 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z484,(R Z4774 u76 76),Z484,Z484⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5365 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u126 Z2391 126),Z6818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R (R Z7757 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z700,(R (R Z4911 u20 20) u84 84),Z700,Z700⟩,⟨(R u98 Z1752 98),Z5582,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u98 Z2596 98),(R Z6995 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4063,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R (R (R Z5115 u20 20) u84 84) u96 96),Z1047,Z1047⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4485,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),Z5269,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2226 107),Z6510,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4797 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1495 u125 125),(R Z5399 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6876 u52 52),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3550,(R Z7833 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z742 71),(R Z4950 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,(R Z5630 u96 96),Z1771,Z1771⟩,⟨Z2651,(R Z7073 u16 16),Z2651,Z2651⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4151 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1077,(R (R Z5138 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z6094 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7405 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4659,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5313 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,Z6654,Z2260,Z2260⟩,⟨Z3386,(R Z7639 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z631,(R (R Z4836 u76 76) u96 96),Z631,Z631⟩,⟨Z1591,Z5462,Z1591,Z1591⟩,⟨Z2490,(R Z6899 u52 52),Z2490,Z2490⟩,Z3610⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z5665,Z1836,Z1836⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7124 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z5019,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,Z5682,Z1850,Z1850⟩,⟨(R (R Z2743 u54 54) u61 61),Z7152,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4172 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5151 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,Z6149,Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7428 u16 16),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4734 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1296,(R Z5320 u90 90),Z1296,Z1296⟩,⟨Z2295,(R Z6702 u52 52),Z2295,Z2295⟩,⟨Z3417,Z7654,Z3417,Z3417⟩⟩,⟨⟨Z646,(R Z4845 u76 76),Z646,Z646⟩,⟨(R u127 Z1598 127),Z5481,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2503 u108 108),Z6911,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,Z5734,Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z7204,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z292,(R Z4276 u90 90),Z292,Z292⟩,⟨Z1126,(R Z5197 u90 90),Z1126,Z1126⟩,⟨Z2078,(R (R Z6342 u16 16) u52 52),Z2078,Z2078⟩,⟨(R u126 Z3208 126),(R Z7478 u16 16),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,(R (R (R Z4757 u20 20) u76 76) u84 84),Z440,Z440⟩,⟨Z1375,(R (R Z5346 u90 90) u96 96),Z1375,Z1375⟩,⟨(R Z2344 u125 125),(R (R Z6783 u16 16) u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3452,Z7722,Z3452,Z3452⟩⟩,⟨⟨Z683,(R Z4884 u76 76),Z683,Z683⟩,⟨(R u65 Z1701 65),Z5522,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R (R Z5097 u20 20) u84 84),Z961,Z961⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z5838,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7278,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4383,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5245 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6442 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3318,(R Z7525 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z491 u90 90),(R Z4782 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1459,(R Z5374 u90 90),Z1459,Z1459⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z6842 u28 28),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3519,(R (R Z7766 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R Z4919 u20 20) u84 84),Z705,Z705⟩,⟨(R u98 Z1757 98),(R Z5592 u96 96),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2613,Z7016,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4107,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z6006,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7356 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z4548,Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),Z5275,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6545 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4807 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u126 Z1535 126),Z5421,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6887,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3570⟩,⟨⟨(R u71 Z751 71),Z4974,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u43 43),(R Z5641 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2661 u123 123),Z7084,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z5045,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1857 98),Z5688,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2757,Z7160,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4213,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5166 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2041,Z6210,Z2041,Z2041⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z7447 u16 16) u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4741 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5327 u90 90) u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6717,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z7675,Z3427,Z3427⟩⟩,⟨⟨Z651,(R Z4857 u76 76),Z651,Z651⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5489,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1911,Z5762,Z1911,Z1911⟩,⟨(R u56 Z2826 56),Z7221,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z296,(R Z4291 u90 90),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5203 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u120 120),Z6374,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3246 127),(R (R Z7488 u16 16) u52 52),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z453,(R (R (R Z4762 u20 20) u76 76) u84 84),Z453,Z453⟩,⟨(R Z1389 u123 123),(R Z5352 u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2377 126),(R (R Z6789 u16 16) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,(R Z7748 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z690,(R Z4892 u76 76),Z690,Z690⟩,⟨(R u98 Z1741 98),Z5530,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2556,Z6976,Z2556,Z2556⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R (R Z5104 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1959,Z5855,Z1959,Z1959⟩,⟨(R u57 Z2936 57),(R (R Z7288 u52 52) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4408,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5251,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6469,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3323,Z7546,Z3323,Z3323⟩⟩,⟨⟨Z514,(R (R Z4788 u76 76) u90 90),Z514,Z514⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5378 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6850,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3525,(R Z7783 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1761 98),(R Z5609 u96 96),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2635 u52 52),(R Z7038 u16 16),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1067,(R (R Z5127 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R Z6022 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7364,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4567,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z5290,Z1235,Z1235⟩,⟨Z2253,Z6578,Z2253,Z2253⟩,⟨Z3372,Z7618,Z3372,Z3372⟩⟩,⟨⟨Z611,(R Z4822 u76 76),Z611,Z611⟩,⟨Z1553,(R Z5441 u96 96),Z1553,Z1553⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6891 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4985 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u107 Z1805 107),Z5655,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2695,Z7101,Z2695,Z2695⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z5061 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨(R Z2766 u125 125),Z7166,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z269,Z4228,Z269,Z269⟩,⟨Z1115,(R (R Z5172 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2052,Z6270,Z2052,Z2052⟩,⟨(R u126 Z3200 126),(R Z7455 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4746 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1359,(R Z5333 u90 90),Z1359,Z1359⟩,⟨Z2325,(R Z6733 u16 16),Z2325,Z2325⟩,⟨Z3434,(R Z7692 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4863 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z5495,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2521 57),(R (R Z6936 u16 16) u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1921,Z5770,Z1921,Z1921⟩,⟨(R u127 Z2865 127),Z7242,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4308 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5214,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z6394 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7506,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z461,(R (R Z4768 u76 76) u90 90),Z461,Z461⟩,⟨(R Z1393 u123 123),(R Z5357 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2386 126),Z6800,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,(R Z7754 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z695,(R (R Z4907 u20 20) u84 84),Z695,Z695⟩,⟨(R u98 Z1749 98),Z5564,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),Z6986,(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,Z3710⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4051 u20 20) u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1032,(R (R Z5109 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1966,(R Z5970 u16 16),Z1966,Z1966⟩,⟨(R u57 Z2941 57),(R Z7302 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4439 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨(R u98 Z2171 98),Z6498,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3331,(R Z7578 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4793 u76 76) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1485,(R Z5395 u90 90),Z1485,Z1485⟩,⟨(R u127 Z2435 127),Z6871,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,Z7822,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),(R Z4945 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R Z5615 u96 96),Z1765,Z1765⟩,⟨Z2645,(R Z7069 u16 16),Z2645,Z2645⟩,Z3754⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4144 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1074,(R (R Z5132 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z6058,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7385,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4635,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5296,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2257,(R Z6646 u52 52),Z2257,Z2257⟩,⟨Z3382,(R (R Z7628 u52 52) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z625,(R (R Z4830 u76 76) u96 96),Z625,Z625⟩,⟨Z1565,Z5450,Z1565,Z1565⟩,⟨Z2484,Z6896,Z2484,Z2484⟩,Z3595⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4995,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1823,Z5659,Z1823,Z1823⟩,⟨(R (R Z2714 u84 84) u120 120),Z7113,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,(R (R Z5067 u20 20) u84 84),Z869,Z869⟩,⟨Z1895,Z5710,Z1895,Z1895⟩,⟨(R Z2771 u125 125),(R Z7196 u16 16),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z288,Z4248,Z288,Z288⟩,⟨Z1121,(R (R Z5185 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2067,(R (R Z6310 u16 16) u28 28),Z2067,Z2067⟩,⟨(R u126 Z3204 126),(R Z7474 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R (R Z5341 u90 90) u96 96),Z1369,Z1369⟩,⟨Z2334,Z6758,Z2334,Z2334⟩,⟨Z3445,Z7712,Z3445,Z3445⟩⟩,⟨⟨Z679,(R Z4877 u76 76),Z679,Z679⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5510 u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2538 121),Z6953,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3983 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R (R Z5090 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,Z5784,Z1928,Z1928⟩,⟨(R Z2874 u120 120),(R Z7254 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4343,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),Z5230,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z6410 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7512 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4776 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5366 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6823,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R (R Z7759 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z701,(R (R Z4913 u20 20) u84 84),Z701,Z701⟩,⟨(R u98 Z1753 98),(R Z5587 u96 96),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u98 Z2598 98),(R Z6996 u28 28),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4067,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5990 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7326,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4487,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1202 56),Z5270,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2228 107),Z6513,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3339,(R Z7590 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z548,(R Z4801 u76 76),Z548,Z548⟩,⟨(R Z1496 u125 125),(R Z5401 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2440 107),(R (R Z6879 u52 52) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3563,(R (R Z7844 u52 52) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z745 71),Z4952,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1777,(R Z5632 u96 96),Z1777,Z1777⟩,⟨Z2652,(R Z7076 u16 16),Z2652,Z2652⟩,Z3759⟩⟩,⟨⟨⟨Z194,(R (R Z4159 u20 20) u84 84),Z194,Z194⟩,⟨Z1079,(R (R Z5141 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6114,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z7406 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4668,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5315 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R Z6666 u52 52),Z2261,Z2261⟩,⟨Z3388,(R Z7641 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z632,(R Z4838 u76 76),Z632,Z632⟩,⟨(R u127 Z1592 127),Z5466,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2495,Z6900,Z2495,Z2495⟩,Z3611⟩,⟨⟨(R u1 Z817 1),Z5013,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1841 u34 34) u52 52),Z5666,(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z2719,(R Z7131 u28 28),Z2719,Z2719⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34196 ok34196)
