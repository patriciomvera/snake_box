import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34829 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85771235573788) (lf 8191327243009885143088) (lf 155653)) (node (lf 90067113590792198824411146) (lf 112157300195368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097415308) (lf 1026930672914874440) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666798638) (lf 138001460625470) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1400971) (lf 126452897726522) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 8486421102795223040044) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 8486529211176512684116) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200477912) (lf 91268592222216) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 140750441873584) (lf 1035944469373550646) (lf 140750441873584) (lf 140750441873584)) (node (lf 52233044189211) (lf 137998776573974) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244315) (lf 765688907835981836) (lf 3244315) (lf 3244315))) (node (node (lf 990878240020267148) (lf 9150503880653881835548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466154191170060422) (lf 1080990361923141690) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504023779) (lf 16845553686) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 8191120063133374562326) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 10470121500) (lf 111063023091786) (lf 1597575)) (node (lf 11068532859376786292748) (lf 123152416636968) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714439) (lf 136352864600136) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792527724592) (lf 1130534361642156102) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 7527046280383705464964) (lf 954875280517398604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12349489300) (lf 11543461932) (lf 12349489300) (lf 12349489300)) (node (lf 122609976631495) (lf 9150593984532266614870) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105595) (lf 855758701360300040) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 8412490002516081475612) (lf 5838659603) (lf 5838659603)) (node (lf 8338874188302428700867) (lf 1080987063388209206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321741) (lf 1130500272620437512) (lf 6510321741) (lf 6510321741)) (node (lf 3522857) (lf 118756651761676) (lf 3522857) (lf 3522857))) (node (node (lf 14966579351) (lf 85769021243420) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039095304) (lf 918839884214009920) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 8191210135125922136086) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122437) (lf 94564040146951) (lf 972881979022901310) (lf 1122437)) (node (lf 3288719399) (lf 94565113970732) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 8486511192379956658252) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 5682227753418909384712) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1035945571099918422) (lf 1433735) (lf 1433735)) (node (lf 94905178124558541550665770) (lf 9150666019036560490540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348809) (lf 15301640282) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 5534689831825006821388) (lf 3219847) (lf 3219847))) (node (node (lf 729109) (lf 918820090991296540) (lf 729109) (lf 729109)) (node (lf 125907840344261) (lf 105560230330426) (lf 125907840344261) (lf 125907840344261)) (node (lf 52232909938767) (lf 1130500272888872972) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473723) (lf 693635711844433940) (lf 3473723) (lf 3473723))) (node (node (lf 1466531) (lf 94561892663336) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 8412724209487914467392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 1130511270018580522) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309935) (lf 972878684917268506) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 125353654517814) (lf 122059079008326) (lf 1122313)) (node (lf 12819226791) (lf 8265006130714777223212) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 136353133035596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 81372987424776) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 15033171979) (lf 5436219409) (lf 5436219409)) (node (lf 12886466718) (lf 954873077803057206) (lf 12886466718) (lf 12886466718)) (node (lf 123709622509781) (lf 136354475212896) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 82472767504396) (lf 3260685) (lf 3260685))) (node (node (lf 86871821664394) (lf 864776897476165660) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687883331) (lf 1117009263874179130) (lf 56630687883331) (lf 56630687883331)) (node (lf 6510338137) (lf 1130512368053829652) (lf 6510338137) (lf 6510338137)) (node (lf 3408201) (lf 108861583835156) (lf 3408201) (lf 3408201))) (node (node (lf 88858040197222780681601030) (lf 1008911876090232872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 8486421118188385828936) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 16845766704) (lf 7584194605) (lf 7584194605)) (node (lf 3449251) (lf 972878685991010346) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 963856091224653852) (lf 891817192172601406) (lf 286739)) (node (lf 783720904639398026) (lf 963886874261880872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 123158724870216) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235982) (lf 12751691838) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217805837) (lf 475147) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 112161729380396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151174) (lf 126458065109076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200232120) (lf 828759097586614280) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 5704491029) (lf 918820090991149084) (lf 5704491029) (lf 5704491029)) (node (lf 5033746499) (lf 117653784674358) (lf 5033746499) (lf 5033746499)) (node (lf 52232909840411) (lf 138000521404464) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7453277316283856453644) (lf 3490077) (lf 3490077))) (node (node (lf 253975) (lf 8265096193911231774748) (lf 253975) (lf 253975)) (node (lf 44535120453701) (lf 16643981370) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 7969786155846221561878) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 126453166161960) (lf 1507408) (lf 1335443)) (node (lf 11879686315) (lf 125351439925288) (lf 11879686315) (lf 11879686315)) (node (lf 53331750395977) (lf 954875278302806092) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153054011731837104) (lf 16845979722) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385055) (lf 112159515033676) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 9150593961442522431532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 125358687682646) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105565) (lf 7453367386077380771848) (lf 2105565) (lf 2105565))) (node (node (lf 86871553228934) (lf 94568469331996) (lf 86871553228934) (lf 86871553228934)) (node (lf 55530505183301) (lf 15301640246) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 1130512367248523272) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 6493929535256949604372) (lf 3309867) (lf 3309867))) (node (node (lf 6510092317) (lf 1008892085552283676) (lf 6510092317) (lf 6510092317)) (node (lf 119310502125705) (lf 954868681233039424) (lf 119310502125705) (lf 119310502125705)) (node (lf 65428391780391) (lf 1130511269750145062) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424613) (lf 107762206408726) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 11543085067) (lf 8191327250706466537534) (lf 13221601413)) (node (lf 4228243499) (lf 864785690750566444) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 8486529206778466173004) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 7305541231908302716936) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 123154631229530) (lf 1695919) (lf 1695919)) (node (lf 4094124077) (lf 112155286782006) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 131948912394330) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 85769020981276) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 918844280247222330) (lf 125907571875973) (lf 125907571875973)) (node (lf 12913148743045081579550) (lf 137998105182220) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3350935) (lf 828755799856988180) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 1116987273641295912) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 125357211287616) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 1130522265135022122) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 93469628776486) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79174032212100) (lf 136348502523958) (lf 130855440597066) (lf 79174032212100)) (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 963886875604074580) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 7010438362724686807048) (lf 16712130791) (lf 16712130791))) (node (node (lf 96766755176584) (lf 15301640203) (lf 96766755176584) (lf 96766755176584)) (node (lf 1581121) (lf 1026930672914726966) (lf 1581121) (lf 1581121)) (node (lf 136904298930391) (lf 1117018059967381604) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 828747003226963980) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 7527172387765978988572) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 14362001466) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212121) (lf 1130534358286712852) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195211) (lf 8781623037976501747732) (lf 3195211) (lf 3195211))) (node (node (lf 95668720124038) (lf 918844280247222312) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939107644646129676) (lf 112163608428616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177957) (lf 138001998348358) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 118758665027626) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 1026906486276390940) (lf 12752191550) (lf 1106053)) (node (lf 1417261) (lf 1117009263874179112) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 125357748158536) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 138001863278660) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293082253) (lf 12885426183) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 8855392013067104190508) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 9150666041026793046100) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007675) (lf 891813890416492552) (lf 1007675) (lf 1007675))) (node (node (lf 117108525670547) (lf 10469310492) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 1080981565829988406) (lf 13624713411) (lf 13624713411)) (node (lf 104576584825608357357895706) (lf 138003608412254) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244321) (lf 101164465651724) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 963856088204754972) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 8265042170506912530496) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604257418382426180) (lf 1130511268944838682) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391835) (lf 891813891356016662) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 327691) (lf 1071978769453793374) (lf 1089541)) (node (lf 130303739125901) (lf 868392) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 8412679180088710447180) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 2056272) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 116557561413716) (lf 1187975) (lf 1187975)) (node (lf 16644571321) (lf 9150611975841031946284) (lf 16644571321) (lf 16644571321)) (node (lf 9076770979996205891734) (lf 9150666042126304673878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018081) (lf 108860778528776) (lf 17249018081) (lf 17249018081))) (node (node (lf 963857191810515078) (lf 963856087936057372) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926090784102505085681668) (lf 868406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 1130525561388253192) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 675621313334919188) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 1035913683316555804) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 963875879414054976) (lf 110514207752328) (lf 110514207752328)) (node (lf 135805726941351) (lf 1130522264866586662) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 8191327228716233981974) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 112155286749195) (lf 130854635290686) (lf 73735)) (node (lf 7449600047) (lf 94565114003500) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 125358016593996) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 5534689829625983565832) (lf 1728691) (lf 1728691))) (node (node (lf 139277) (lf 136348502523994) (lf 139277) (lf 139277)) (node (lf 4094009373) (lf 7114014774) (lf 4094009373) (lf 4094009373)) (node (lf 6510288981) (lf 8855464099248444571744) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 7969660049559096819724) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 7379562406379015110684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172896167502018) (lf 1008916274136809530) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1008928926440472734) (lf 675621316220600340) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3547567) (lf 101165002522644) (lf 3547567) (lf 3547567))) (node (node (lf 1417349) (lf 105557411708968) (lf 1417349) (lf 1417349)) (node (lf 113263389532298) (lf 12885770304) (lf 113263389532298) (lf 113263389532298)) (node (lf 109412288167125515646877738) (lf 855780694075883568) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391859) (lf 104464745218086) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109960827576454) (lf 105562444922938) (lf 122060286967896) (lf 109960827576454)) (node (lf 62126769446953) (lf 8412616112101741101100) (lf 62126769446953) (lf 62126769446953)) (node (lf 990910679573217476) (lf 1117009263874228308) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2039929) (lf 7969669054559328321544) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 1441187619047702576) (lf 954875276826345526) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136903762026697) (lf 1080990361923174502) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326223) (lf 7453178237092054122508) (lf 3326223) (lf 3326223))) (node (node (lf 4093878285) (lf 8265042150715703230492) (lf 4093878285) (lf 4093878285)) (node (lf 118211393167559) (lf 131948912263226) (lf 118211393167559) (lf 118211393167559)) (node (lf 140752589668572) (lf 1130500273559961622) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457357) (lf 6272586621870053474326) (lf 3457357) (lf 3457357))) (node (node (lf 26940786663433) (lf 1035937872303685672) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 8412670170690432434248) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 138003608961118) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 972878686393663536) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 1071964475802632260) (lf 1597573)) (node (lf 59926403964941) (lf 14362001448) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893198023) (lf 1117002666804592712) (lf 13893198023) (lf 13893198023)) (node (lf 62129856946225) (lf 138001997496390) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112710479093893) (lf 918844280247222283) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515699) (lf 8265105209906579554348) (lf 1515699) (lf 1515699)) (node (lf 122610110881943) (lf 1026938369496268886) (lf 122610110881943) (lf 122610110881943)) (node (lf 893021) (lf 12349145096) (lf 893021) (lf 893021))) (node (node (lf 14295474325) (lf 7379472334386467536924) (lf 14295474325) (lf 14295474325)) (node (lf 14161600707) (lf 7114276918) (lf 14161600707) (lf 14161600707)) (node (lf 6241869909) (lf 1130485978969063432) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 108861046964236) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 9150548916650155622428) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 109964048269376) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676963) (lf 1130522264061280282) (lf 15906676963) (lf 15906676963)) (node (lf 3277151) (lf 12349259798) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 864785690750451723) (lf 8781532989073698357310) (lf 1409392645)) (node (lf 15906218125) (lf 94561892745260) (lf 15906218125) (lf 15906218125)) (node (lf 101553901350691461298454544) (lf 112157300310092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 16846143582) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 14228185172) (lf 1302667) (lf 1302667)) (node (lf 34638576115755) (lf 126455380754476) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287348821) (lf 1035951066443415642) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 118756383326216) (lf 17248821441) (lf 17248821441))) (node (node (lf 188425) (lf 1116978477548355612) (lf 188425) (lf 188425)) (node (lf 117111747289283) (lf 900825483422728250) (lf 117111747289283) (lf 117111747289283)) (node (lf 1826911) (lf 1130485979237498892) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 6125012668180596998164) (lf 3408183) (lf 3408183))) (node (node (lf 3422904355) (lf 10469851164) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 8855401031261475225664) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071983720075411622) (lf 1130534359494672422) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391851) (lf 828753601236353050) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 117656804573238) (lf 118760409858116) (lf 1122439)) (node (lf 16040468655) (lf 7379562415175108132908) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1117004865827848268) (lf 46734814781461) (lf 46734814781461)) (node (lf 958549) (lf 7010429355525432049672) (lf 958549) (lf 958549))) (node (node (lf 3288473609) (lf 1138778) (lf 3288473609) (lf 3288473609)) (node (lf 96111964126363120197550110) (lf 963875879145439286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769417) (lf 1080987063388291168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 828744804203675660) (lf 3227913) (lf 3227913))) (node (node (lf 87421711769747) (lf 864776896402423836) (lf 87421711769747) (lf 87421711769747)) (node (lf 8412670172895966150788) (lf 112157300195386) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122609909481630) (lf 1130494775867523092) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211591) (lf 8191210134026410508308) (lf 3211591) (lf 3211591))) (node (node (lf 125355869618308) (lf 136347495383080) (lf 125355869618308) (lf 125355869618308)) (node (lf 44535388921925) (lf 7822338331533634011208) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 1130514568956166192) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 122056931524646) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 9328869434) (lf 352267) (lf 352267)) (node (lf 91882494649641645491191824) (lf 7822338316140471222316) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990910679573102740) (lf 1008922871877861460) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 206716307144792) (lf 84671522357256) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14161191059) (lf 1138794) (lf 14161191059) (lf 14161191059)) (node (lf 106115624272048) (lf 1117004865827602486) (lf 106115624272048) (lf 106115624272048)) (node (lf 1117012018962530504) (lf 1117024657037197418) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230805) (lf 7822338307344378200092) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023044291) (lf 15033172026) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 7969741119849947774998) (lf 3342673) (lf 3342673))) (node (node (lf 162730942472200) (lf 954875276826345512) (lf 162730942472200) (lf 162730942472200)) (node (lf 990904631520952460) (lf 8265105225299742343240) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929895) (lf 891817187676307518) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539325) (lf 104465416306736) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286725) (lf 864776894657298439) (lf 118759067680816) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1080976068271767592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1117002666804461640) (lf 1695823) (lf 1695823)) (node (lf 13503521126143398363182) (lf 972881980969123902) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1663115) (lf 9329000506) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 918828889097732140) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 1026937270387376212) (lf 52232641470535) (lf 52232641470535)) (node (lf 140754200477880) (lf 6494019600652427411464) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7748434236364146507923) (lf 774704900767809564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 116555346772022) (lf 1597507) (lf 1597507)) (node (lf 51133398212635) (lf 137999045009434) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277083) (lf 93467883945996) (lf 3277083) (lf 3277083))) (node (node (lf 120956816359564) (lf 112160655638556) (lf 120956816359564) (lf 120956816359564)) (node (lf 8486466157489772093574) (lf 15435874362) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789635) (lf 1130534358420930582) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 8781415873493153955862) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 9328607272) (lf 972888582535184458) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1080987063388209192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 7896161338824648720460) (lf 16040845519) (lf 16040845519)) (node (lf 140753663541484) (lf 138002265931850) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7527046286980976582794) (lf 112159514902604) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307680295) (lf 8412724198492798189612) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 123159664394326) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056429) (lf 7969849198544423469064) (lf 2056429) (lf 2056429))) (node (node (lf 3691241495) (lf 774704904928591900) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 1117015860944044086) (lf 1613893) (lf 1613893)) (node (lf 6510321693) (lf 138001058430984) (lf 6510321693) (lf 6510321693)) (node (lf 3162411) (lf 122055186694156) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 1116978477548650524) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039078920) (lf 112163071557696) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61029808365639) (lf 1130500274633703462) (lf 61029808365639) (lf 61029808365639)) (node (lf 3514795) (lf 104463671476246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 94567328858156) (lf 999903577189777470) (lf 13221568645)) (node (lf 4228259887) (lf 1080958476085542956) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 1008918473831350348) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 6272523563778688778248) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1117010364392734806) (lf 1695879) (lf 1695879)) (node (lf 94905178124558541550665754) (lf 131952938975276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769431) (lf 126450951569498) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 6124985642184786214924) (lf 3227907) (lf 3227907))) (node (node (lf 5972860937) (lf 85767947239452) (lf 5972860937) (lf 5972860937)) (node (lf 112713432342661) (lf 1080969471201902650) (lf 112713432342661) (lf 112713432342661)) (node (lf 52232909938719) (lf 1130507969470382092) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506491) (lf 7969687075554907602964) (lf 3506491) (lf 3506491))) (node (node (lf 1859747) (lf 864785690750451752) (lf 1859747) (lf 1859747)) (node (lf 99740291179273090748661770) (lf 8486511185782886891584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 1130512369530224682) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342703) (lf 999900282681540634) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2751602697) (lf 9329000502) (lf 130855172161606) (lf 2751602697)) (node (lf 16040452263) (lf 8412580083304722071596) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 963886874530332756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 5682272789415183171592) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 15033524320) (lf 9731940489) (lf 9731940489)) (node (lf 105565935485086) (lf 963880277192015926) (lf 105565935485086) (lf 105565935485086)) (node (lf 119311441764553) (lf 1035953265735155812) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 14227767354) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338129) (lf 1130514567077117972) (lf 6510338129) (lf 6510338129)) (node (lf 3424585) (lf 909808493958610964) (lf 3424585) (lf 3424585))) (node (node (lf 88859811084653856798556166) (lf 1080969471201902632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 918844282260521032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 1071953476190060592) (lf 7315693645) (lf 7315693645)) (node (lf 3473785) (lf 12349423658) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 963856091493089308) (lf 104465953325118) (lf 548883)) (node (lf 95669055742090) (lf 1008922871206674472) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449747535) (lf 1026930673317609544) (lf 7449747535) (lf 7449747535)) (node (lf 131957436235950) (lf 16845881406) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 80999653353768227677749252) (lf 1138746) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961229026328720) (lf 8265096202707324796972) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151126) (lf 1080980466318524500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 7969786148149640167432) (lf 2056315) (lf 2056315))) (node (node (lf 5704425477) (lf 1008892084880736284) (lf 5704425477) (lf 5704425477)) (node (lf 5570617411) (lf 1008923970718318646) (lf 5570617411) (lf 5570617411)) (node (lf 50033349713947) (lf 138001460928574) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 96766418878476) (lf 3522845) (lf 3522845))) (node (node (lf 516127) (lf 954848890023739420) (lf 516127) (lf 516127)) (node (lf 48933166964805) (lf 7527172407557188288576) (lf 48933166964805) (lf 48933166964805)) (node (lf 1035953273856082082) (lf 1130500273828397082) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424599) (lf 8191147084731138834454) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 9329000488) (lf 999917876880851032) (lf 1597587)) (node (lf 97318390292621) (lf 15301640232) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 9150539935839179931724) (lf 62127843418185) (lf 62127843418185)) (node (lf 140753663541424) (lf 1130534361910591562) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 123156845821996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571270) (lf 126458199326806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1941725) (lf 882780299124572168) (lf 1941725) (lf 1941725))) (node (node (lf 963857191810515078) (lf 85765799723036) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 42336097181701) (lf 126450951569462) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305045) (lf 1130514566271811592) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 828744804740546580) (lf 3391789) (lf 3391789))) (node (node (lf 532497) (lf 9150593952646429409308) (lf 532497) (lf 532497)) (node (lf 119310502109321) (lf 8855392024062220468288) (lf 119310502109321) (lf 119310502109321)) (node (lf 61029808136231) (lf 1130512369261789222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 909809593470238742) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1220741) (lf 11543863340) (lf 118760007204926) (lf 1220741)) (node (lf 7449468971) (lf 94564040261676) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 1026932872340865100) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 7453115184498247565320) (lf 2056371) (lf 2056371))) (node (node (lf 7600842271574581133446) (lf 126450683035659) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4094124061) (lf 6040272950) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 868442) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 1080949679992553500) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377247941) (lf 954873077803057210) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025162959) (lf 1130525561656688652) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375425) (lf 93468420816916) (lf 3375425) (lf 3375425))) (node (node (lf 1417379) (lf 11543085096) (lf 1417379) (lf 1417379)) (node (lf 113263389532354) (lf 1035933474525855808) (lf 113263389532354) (lf 113263389532354)) (node (lf 58830516477995) (lf 1130525563669954602) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457393) (lf 101166210482214) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900799099506311300) (lf 1105974) (lf 14496235600) (lf 900799099506311300)) (node (lf 35737416605737) (lf 105564659515436) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 9150548947436481200212) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130775) (lf 7305586267904576503816) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 15301959780) (lf 1204243) (lf 1204243)) (node (lf 35738356260913) (lf 1080973869248479286) (lf 35738356260913) (lf 35738356260913)) (node (lf 136903762043081) (lf 15301689444) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244303) (lf 7010456379322219577356) (lf 3244303) (lf 3244303))) (node (node (lf 1946329101) (lf 7822320292945868685340) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821735768159698950) (lf 123151745499194) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942040) (lf 1130488178931875862) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244363) (lf 122055723565076) (lf 3244363) (lf 3244363))) (node (node (lf 1035923583015338118) (lf 954873077803057192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 7896161336625625464904) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 138002266783818) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 130853293113386) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 85771235967004) (lf 909834889216999492) (lf 1138821)) (node (lf 33538393350187) (lf 14227767336) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 1130525565414785092) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 12886007872) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 131955623329876) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007725) (lf 101164197216264) (lf 1007725) (lf 1007725))) (node (node (lf 14295408787) (lf 774704901438930972) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 14362001462) (lf 14161584323) (lf 14161584323)) (node (lf 104576584816600607743361050) (lf 1130480481410842632) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277089) (lf 972878683977744396) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 8265105201110486532124) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 8412616123096857378880) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603345246266892386) (lf 1130512368456482842) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3440987) (lf 101165136740374) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 1138728) (lf 15973417070) (lf 872488965)) (node (lf 11879686285) (lf 1117024657037197352) (lf 11879686285) (lf 11879686285)) (node (lf 101553310987325458780586000) (lf 117661435084876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 138004682096720) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 1008922874092453972) (lf 1302673) (lf 1302673)) (node (lf 34638710399019) (lf 125355869110316) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002144061472918) (lf 131955757547606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018049) (lf 909801896888844296) (lf 17249018049) (lf 17249018049))) (node (node (lf 188437) (lf 1008892084880850972) (lf 188437) (lf 188437)) (node (lf 97926681079912863791333380) (lf 1117024657037197366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832803997) (lf 16845438984) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 8855473069064303984668) (lf 2886000675) (lf 2886000675)) (node (lf 118760746303624) (lf 8265105220901695832128) (lf 118760746303624) (lf 118760746303624)) (node (lf 131407143297191) (lf 1130525563401519142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 118757322850326) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 112159514787894) (lf 108864805060676) (lf 188423)) (node (lf 11879702699) (lf 1080958476085575724) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 1035940071595622476) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1126035161941164210) (lf 5682263782215928414216) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288473613) (lf 136348770959450) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 136347495383094) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 125359358771296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 81373255860236) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 7527136358968959959068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7822338331541218279556) (lf 109958276907066) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123160269340830) (lf 1130485979774369812) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178821) (lf 972878684514615316) (lf 3178821) (lf 3178821))) (node (node (lf 1876141) (lf 6040272936) (lf 1876141) (lf 1876141)) (node (lf 112163810721930) (lf 9150666030031676768320) (lf 112163810721930) (lf 112163810721930)) (node (lf 1941613) (lf 1130507971886301232) (lf 1941613) (lf 1941613)) (node (lf 3424627) (lf 111061815083046) (lf 3424627) (lf 3424627)))) (node (node (node (lf 109960827576452) (lf 112159514787898) (lf 8781650096957661364312) (lf 109960827576452)) (node (lf 62125695639569) (lf 900814490588217388) (lf 62125695639569) (lf 62125695639569)) (node (lf 990910679573217428) (lf 14227816532) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264583256) (lf 8191029983444245594120) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 106115691389105) (lf 1008918473160097846) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904298930377) (lf 15435907174) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227925) (lf 7969687071156861091852) (lf 3227925) (lf 3227925))) (node (node (lf 6241361933) (lf 8855337961075482624028) (lf 6241361933) (lf 6241361933)) (node (lf 127007486189767) (lf 737338) (lf 127007486189767) (lf 127007486189767)) (node (lf 140752589668568) (lf 1130507970141470742) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490125) (lf 828747003898052630) (lf 3490125) (lf 3490125))) (node (node (lf 162730942472230) (lf 1080973869248479272) (lf 162730942472230) (lf 162730942472230)) (node (lf 121509793800333) (lf 954873079279550536) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 2056376) (lf 15906480301) (lf 15906480301)) (node (lf 3441021) (lf 12349472816) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138823) (lf 10469212167) (lf 108863999836230) (lf 1138823)) (node (lf 33538393350157) (lf 7114276904) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972619) (lf 13422641224) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 1130522267014070342) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552966797) (lf 954873077803057163) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606357) (lf 8412679162496524402732) (lf 12416606357) (lf 12416606357)) (node (lf 135804250415303) (lf 117654858448982) (lf 135804250415303) (lf 135804250415303)) (node (lf 892989) (lf 1071957875511640072) (lf 892989) (lf 892989))) (node (node (lf 14295408773) (lf 7527046286976412385308) (lf 14295408773) (lf 14295408773)) (node (lf 15235342531) (lf 737334) (lf 15235342531) (lf 15235342531)) (node (lf 6241869901) (lf 1130488177992351752) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 7969903243938975268876) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 117658213859356) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 8265060184905422045248) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789637) (lf 1130525562596212762) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 1071957876451164182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 864785695783780396) (lf 891817185193279550) (lf 4630618117)) (node (lf 1062946280693907596) (lf 864785690750533676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461164236816) (lf 1117004865827717196) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 1130534363252768862) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 14228217940) (lf 1433739) (lf 1433739)) (node (lf 34638576115739) (lf 1080958476085968940) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106603593) (lf 123152416637018) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 122054918258696) (lf 3162371) (lf 3162371))) (node (node (lf 729111) (lf 10469425180) (lf 729111) (lf 729111)) (node (lf 125907840311491) (lf 105559156588602) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034775) (lf 1130488178260787212) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 6272586620770541846548) (lf 3522871) (lf 3522871))) (node (node (lf 6644129827) (lf 9150666010240467468316) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 117660629778496) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108012517094375590) (lf 1130500274902138922) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3441003) (lf 828755800259641370) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 9060433974) (lf 111063962566726) (lf 1237127)) (node (lf 11745452199) (lf 7822284272944942678060) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 13691076684) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 666607517010395144) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 123154631311456) (lf 5435957257) (lf 5435957257)) (node (lf 11732417495893935505438) (lf 1008911876090232886) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510288969) (lf 15033253984) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 7231799293808627335180) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 8265006121918684200988) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670172896167501956) (lf 13690830906) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843297) (lf 1130496974890811412) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 104463537258516) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 475176) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 918844281186779208) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742765) (lf 138000521101360) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 130853024677926) (lf 3375481) (lf 3375481)))) (node (node (node (lf 614411) (lf 123151745236999) (lf 614411) (lf 614411)) (node (lf 91882494649641645491159056) (lf 918828888023990316) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1761367) (lf 8855446078252865290324) (lf 1761367) (lf 1761367)) (node (lf 141303956299961) (lf 828753600028393480) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10403111059) (lf 16107233392) (lf 10403111059) (lf 10403111059)) (node (lf 1153027620231119024) (lf 13690830902) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1117015867454570696) (lf 16107044970) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3490073) (lf 7231889365801174908940) (lf 3490073) (lf 3490073))) (node (node (lf 86321998758028) (lf 8265060165114212745244) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023109831) (lf 125351439925306) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181475939) (lf 137998776270870) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 8191102048734865047574) (lf 3375445) (lf 3375445))) (node (node (lf 1400875) (lf 963882476215304232) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 963880278534307912) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929871) (lf 1130512370872401982) (lf 62129856929871) (lf 62129856929871)) (node (lf 3383707) (lf 8781505959779352690736) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 900805696441352220) (lf 8781623053369664536624) (lf 548869)) (node (lf 90068884532267570048622602) (lf 1117004865827602472) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 13422510152) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 1130522266477199422) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 136348770959418) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 8855355984270085161004) (lf 132504104607889) (lf 132504104607889)) (node (lf 65427317907527) (lf 125358553464916) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058410315055288) (lf 93467615510536) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1220629) (lf 85765799608348) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1117009263874179126) (lf 4765294659) (lf 4765294659)) (node (lf 52232909905995) (lf 137999850315814) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 7231916387398939181068) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 7896161312436369653788) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 868410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 828759098526138390) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 117656804573224) (lf 13557497930) (lf 1335435)) (node (lf 11068532865973856059404) (lf 1117015860944044072) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998051014) (lf 8265096220299510841420) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837104) (lf 1130522267282505802) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7527046286980775231620) (lf 1008918476045942860) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 1008900881645305900) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1026938369899003990) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056413) (lf 8191210127429340741640) (lf 2056413) (lf 2056413))) (node (node (lf 5838921751) (lf 8855211860285916020764) (lf 5838921751) (lf 5838921751)) (node (lf 42336097181763) (lf 15033172022) (lf 42336097181763) (lf 42336097181763)) (node (lf 6241820749) (lf 1130507969201946632) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 130851279847436) (lf 3195179) (lf 3195179))) (node (node (lf 532509) (lf 10469720092) (lf 532509) (lf 532509)) (node (lf 119310502125765) (lf 7896161332227578953792) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808365607) (lf 138001058676774) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375461) (lf 7453367393773962166294) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 1116987274916986924) (lf 12751339582) (lf 10000375941)) (node (lf 7449485359) (lf 1116987273641377836) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 9150593979034708475980) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 6493884492663606050824) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (node (lf 94905178115550791936065562) (lf 136350985551916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288983) (lf 1080990361923141722) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 6272559594774731063308) (lf 3252619) (lf 3252619))) (node (node (lf 729097) (lf 1008892084880883740) (lf 729097) (lf 729097)) (node (lf 125908377215173) (lf 1116998268757737530) (lf 125908377215173) (lf 125908377215173)) (node (lf 105784551419033653416149022) (lf 1130512367516958732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 8781343814799604269076) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 8855446067257749012544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801099) (lf 1130514568553513002) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375473) (lf 891797393983979546) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899282953) (lf 131948911968267) (lf 13556645962) (lf 4899282953)) (node (lf 16040583343) (lf 8486367059599694495788) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 8265105231896812109908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 6493929528659879837704) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 15301640199) (lf 11879456909) (lf 11879456909)) (node (lf 105565935485086) (lf 109957203165238) (lf 105565935485086) (lf 105565935485086)) (node (lf 136903762043093) (lf 126459138850916) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326221) (lf 6272586616372495335436) (lf 3326221) (lf 3326221))) (node (node (lf 1946378261) (lf 9150449837458353291292) (lf 1946378261) (lf 1946378261)) (node (lf 98531217785703672605851654) (lf 1008923970718318650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288977) (lf 137998642053140) (lf 6510288977) (lf 6510288977)) (node (lf 3457353) (lf 9932767252) (lf 3457353) (lf 3457353))) (node (node (lf 88859811120685952419553286) (lf 1116998268757737512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344237589254090412032012) (lf 8855355999663247949896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693613) (lf 1130534360165761072) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 7453340383171314171946) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 85770967400476) (lf 972881985465417790) (lf 548899)) (node (lf 94569476931722) (lf 1026937269984591912) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 8855464086054305038408) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 1130534361105285182) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 900825483422728203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564880016) (lf 8412670155297269645356) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511405016791359471638) (lf 1117009263874359380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007723) (lf 96766150443016) (lf 1007723) (lf 1007723))) (node (node (lf 10182981046450943836164) (lf 85769020833820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6644359235) (lf 1026938369496236086) (lf 6644359235) (lf 6644359235)) (node (lf 104576584825608357357961290) (lf 138001997799494) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178785) (lf 882806691430170636) (lf 3178785) (lf 3178785))) (node (node (lf 778271) (lf 9150539909450900865052) (lf 778271) (lf 778271)) (node (lf 40136939708425) (lf 7822320312737077985344) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 138001058578458) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 96767089967126) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 131950724382760) (lf 14497022040) (lf 1597603)) (node (lf 11611234445) (lf 15435874344) (lf 11611234445) (lf 11611234445)) (node (lf 44535388905489) (lf 116561923440716) (lf 44535388905489) (lf 44535388905489)) (node (lf 140753663525040) (lf 138003205521488) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 81605370723245044590002182) (lf 13691314252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 1026915280154820652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 1080981565830152278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754267504860) (lf 107761266884616) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 117657878806662) (lf 864776894657511452) (lf 117657878806662) (lf 117657878806662)) (node (lf 55531042054213) (lf 15435874358) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 137997836746760) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 7010438369321756573716) (lf 3457325) (lf 3457325))) (node (node (lf 794689) (lf 123155772080156) (lf 794689) (lf 794689)) (node (lf 118760746303684) (lf 9150539929242110165056) (lf 118760746303684) (lf 118760746303684)) (node (lf 13208400242012121219110) (lf 1130514568285077542) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 111060741341206) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 3892756487) (lf 8781623061066245931070) (lf 13221666949)) (node (lf 4228243495) (lf 1026915279751823404) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 8855464088253328293964) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 630578719991365640) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 9329000538) (lf 1187857) (lf 1187857)) (node (lf 4362575917) (lf 123151745237046) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332425) (lf 16107044954) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 1116978477548388380) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 963880277192015930) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025162911) (lf 16845471756) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408193) (lf 96766955749396) (lf 3408193) (lf 3408193))) (node (node (lf 15369347235) (lf 131948911968296) (lf 15369347235) (lf 15369347235)) (node (lf 927853687049044106) (lf 126456722931776) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609034) (lf 16845717546) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3482023) (lf 972878685722574886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 442379) (lf 14898937936) (lf 900799099506311300)) (node (lf 62125695672361) (lf 7527172396562072010796) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237781) (lf 117661971955796) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 7453160220494521352200) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 126453166194790) (lf 1543675923) (lf 1543675923)) (node (lf 4362592317) (lf 1117002666804314166) (lf 4362592317) (lf 4362592317)) (node (lf 123709622493385) (lf 131956697071716) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260687) (lf 7231817308207136849932) (lf 3260687) (lf 3260687))) (node (node (lf 4093878293) (lf 7896107269240841109532) (lf 4093878293) (lf 4093878293)) (node (lf 118210990497987) (lf 126450683035706) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709958095064) (lf 1130494776001740822) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391821) (lf 8781650059574266019860) (lf 3391821) (lf 3391821))) (node (node (lf 126455045701766) (lf 1008916274136809512) (lf 126455045701766) (lf 126455045701766)) (node (lf 130305886871749) (lf 954873078205808712) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177901) (lf 16845832272) (lf 16175177901) (lf 16175177901)) (node (lf 3375485) (lf 855785096081817648) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 1080949681804935196) (lf 107764488208452) (lf 1204357)) (node (lf 26941055131661) (lf 117653784674344) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 126457259802696) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 1130534361507938372) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 12885426187) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 136353669906516) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007709) (lf 972878683709308936) (lf 1007709) (lf 1007709))) (node (node (lf 10537312389) (lf 774704901707366428) (lf 10537312389) (lf 10537312389)) (node (lf 15235326147) (lf 125351037190198) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 666607519896076296) (lf 1810525) (lf 1810525)) (node (lf 3326241) (lf 12349177868) (lf 3326241) (lf 3326241))) (node (node (lf 4228112407) (lf 8412679153700431380508) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 900825485704495168) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603345245797105732) (lf 1130514567479771162) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3473755) (lf 972878684648833046) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 94567328596012) (lf 7969876249829001691198) (lf 1409359877)) (node (lf 15906250925) (lf 16107044904) (lf 15906250925) (lf 15906250925)) (node (lf 101553901283135817486237712) (lf 1008918473160212556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007715) (lf 1130525566756962392) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 116557561544788) (lf 1433745) (lf 1433745)) (node (lf 34638710399003) (lf 1035922479409578028) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 136353804124246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952545) (lf 111059801817096) (lf 17248952545) (lf 17248952545))) (node (node (lf 1543675913) (lf 1026906483658768412) (lf 1543675913) (lf 1543675913)) (node (lf 117111478853827) (lf 16107044918) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832738461) (lf 1130534357481406472) (lf 14832738461) (lf 14832738461)) (node (lf 3326257) (lf 8191029990041315360788) (lf 3326257) (lf 3326257))) (node (node (lf 3422871587) (lf 126454307012636) (lf 3422871587) (lf 3422871587)) (node (lf 118760746287240) (lf 8412679173491640680512) (lf 118760746287240) (lf 118760746287240)) (node (lf 1108016365720846534) (lf 11141079078) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457383) (lf 8781623039076013375510) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 116557292929078) (lf 972885277557784644) (lf 319495)) (node (lf 11879702695) (lf 1116987273641410604) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 126457528238156) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 6493920521460625080328) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 737287) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244535) (lf 475190) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385289) (lf 9150621011627589025888) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 7822284264148849655836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412634141899923931268) (lf 13422362682) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123160269275294) (lf 693635714730115092) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195205) (lf 12349243412) (lf 3195205) (lf 3195205))) (node (node (lf 15369347205) (lf 7114014760) (lf 15369347205) (lf 15369347205)) (node (lf 113263322349706) (lf 131954281152576) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584194667) (lf 1130511270421233712) (lf 7584194667) (lf 7584194667)) (node (lf 3506547) (lf 11140726822) (lf 3506547) (lf 3506547)))) (node (node (node (lf 106507) (lf 116557292929082) (lf 130856380121176) (lf 106507)) (node (lf 91880723694654925561987088) (lf 8855337969871575646252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 972894631594852500) (lf 8412724220483030745172) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 206716307161204) (lf 82472499068936) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 136348770959466) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744825) (lf 1026932871938015286) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008925627905638600) (lf 131956831289446) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227927) (lf 7453232280287582666764) (lf 3227927) (lf 3227927))) (node (node (lf 85837127663780156267462668) (lf 9150485866255372320796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023060679) (lf 123152416636986) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589652184) (lf 1130511268676403222) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178833) (lf 828753600967917590) (lf 3178833) (lf 3178833))) (node (node (lf 162730472685576) (lf 1117002666804314152) (lf 162730472685576) (lf 162730472685576)) (node (lf 130305886822541) (lf 9150539933640156676168) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 138004682702958) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3473789) (lf 1071957878195994672) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204359) (lf 10470088732) (lf 13289062470) (lf 1204359)) (node (lf 11068316686594672508940) (lf 131948912263208) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040714443) (lf 9150666034429723279432) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171728) (lf 1130525565549002822) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 6346382602072256233604) (lf 1026930672914726923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466517) (lf 117659287601196) (lf 1466517) (lf 1466517)) (node (lf 119311441649815) (lf 14362034262) (lf 119311441649815) (lf 119311441649815)) (node (lf 761917) (lf 7231979435594699227144) (lf 761917) (lf 761917))) (node (node (lf 954848892909928580) (lf 774704903854850076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 1026943867054456886) (lf 14161633475) (lf 14161633475)) (node (lf 6241869853) (lf 1130494775062216712) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 111060070252556) (lf 3408169) (lf 3408169))) (node (node (lf 14966579355) (lf 1008892084881145884) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039095364) (lf 8412634137495366893632) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906676933) (lf 16845586458) (lf 15906676933) (lf 15906676933)) (node (lf 3408225) (lf 7305766419586253045782) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 900814492534374444) (lf 7969885257028256448574) (lf 9463472261)) (node (lf 1433647) (lf 918828887084285996) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 13690945612) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 16846274670) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695883) (lf 117656804606038) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 1116987273641803820) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 1080987063388209242) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 8781650052977196253192) (lf 3187075) (lf 3187075))) (node (node (lf 5972877321) (lf 864776894657544220) (lf 5972877321) (lf 5972877321)) (node (lf 125908377182403) (lf 1026926274868150330) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690034767) (lf 1130494775330652172) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359035) (lf 7010456383720266088468) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 131951865233436) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 1008911876090445888) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720617126) (lf 138001058709546) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457387) (lf 909828290133966874) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 9328869430) (lf 13288210502) (lf 1368199)) (node (lf 12819226795) (lf 7896071249239915102252) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 9150666036628746534988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 7969660047360073564168) (lf 8121147495) (lf 8121147495))) (node (node (lf 401425) (lf 15033171975) (lf 401425) (lf 401425)) (node (lf 11732412989545260630046) (lf 12885426230) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120967257) (lf 9150666047623862812768) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 7453160222693544607756) (lf 3195149) (lf 3195149))) (node (node (lf 86871888846986) (lf 8412580074508629049372) (lf 86871888846986) (lf 86871888846986)) (node (lf 1630279) (lf 1008922871206674490) (lf 1630279) (lf 1630279)) (node (lf 53332690051153) (lf 1130500273425743892) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293511) (lf 7453367392674450538516) (lf 3293511) (lf 3293511))) (node (node (lf 30239724216359) (lf 954868679756480552) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 8265060189303468556360) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 1130522265537675312) (lf 7584194661) (lf 7584194661)) (node (lf 3408249) (lf 909828291207708714) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155211) (lf 123154631229498) (lf 1155211) (lf 1155211)) (node (lf 132504104607919) (lf 8265060173910305767468) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775721031) (lf 9150593983432754987092) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775325369) (lf 747672310303211528) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 16644104312) (lf 12013723795) (lf 12013723795)) (node (lf 140750441922744) (lf 1008922871206674486) (lf 140750441922744) (lf 140750441922744)) (node (lf 1117015867454554312) (lf 16643981418) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522841) (lf 7305676342096147333132) (lf 3522841) (lf 3522841))) (node (node (lf 120956816408724) (lf 8412634117704157593628) (lf 120956816408724) (lf 120956816408724)) (node (lf 7896134315035445444742) (lf 15301640250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181492323) (lf 1130522263792844822) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 91269531746326) (lf 3391829) (lf 3391829))) (node (node (lf 58827831877675) (lf 1008918473160097832) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 9150548940839411433544) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929839) (lf 1130514569895690302) (lf 62129856929839) (lf 62129856929839)) (node (lf 85770967105564) (lf 7969885249331675054128) (lf 85770967105564) (lf 85770967105564)))))) (node (node (node (node (node (lf 286731) (lf 954848891969896476) (lf 130853695766576) (lf 286731)) (node (lf 90068884532267569981440010) (lf 13690830888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 9150593976835685220424) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 1130525565012131902) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 24740152582149) (lf 1105978) (lf 24740152582149) (lf 24740152582149)) (node (lf 864788446912544912) (lf 9150503889449974857772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 8855473099850629562452) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708208312) (lf 8781415865796572561416) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5704425491) (lf 864776894657396764) (lf 5704425491) (lf 5704425491)) (node (lf 6644342851) (lf 14227767350) (lf 6644342851) (lf 6644342851)) (node (lf 52232909905947) (lf 138000118751274) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375389) (lf 7305703363693911605260) (lf 3375389) (lf 3375389))) (node (node (lf 253979) (lf 954848888949997596) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 16107044922) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 765696606900404250) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 7305703369191469744150) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 126450682626059) (lf 118759604551760) (lf 1597579)) (node (lf 11068532865974057410572) (lf 15033172008) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 62127843434569) (lf 8486457149184428113996) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124990128) (lf 1130525565817438282) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 253969) (lf 1026932874555457612) (lf 253969) (lf 253969)) (node (lf 65425170161703) (lf 8855446056262632734764) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 8855464093750886432854) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105581) (lf 104462731952136) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546408279781031942) (lf 9150359765465805717532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 125351439925302) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1130511267736879112) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 5682272796012252938260) (lf 3260715) (lf 3260715))) (node (node (lf 794653) (lf 8412724189696705167388) (lf 794653) (lf 794653)) (node (lf 110514274869385) (lf 8265096213702441074752) (lf 110514274869385) (lf 110514274869385)) (node (lf 65428391780423) (lf 1130507971215212582) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391845) (lf 882787995705966614) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155205) (lf 11543830572) (lf 1071961172301447230) (lf 1155205)) (node (lf 3154468903) (lf 11543167020) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 123158993305676) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7231754255613330292744) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 14362435670) (lf 1695903) (lf 1695903)) (node (lf 4362575931) (lf 105557411708982) (lf 4362575931) (lf 4362575931)) (node (lf 66526426882121) (lf 15435874394) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 7010429357724455305228) (lf 3260675) (lf 3260675))) (node (node (lf 1261056275651919880) (lf 1026906483658801180) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 117111478853765) (lf 12885426234) (lf 117111478853765) (lf 117111478853765)) (node (lf 12913153249393756454942) (lf 1130514566540247052) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277119) (lf 91269397528596) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 94565113888808) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 123158187999296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 138000118448170) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408241) (lf 7453250308979743342630) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760605864921497911300) (lf 131950724382774) (lf 118760812511306) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 8855301941074556616748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 8412679184486756958292) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 828744803935240200) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 15301927012) (lf 11879456905) (lf 11879456905)) (node (lf 12819218590) (lf 1008916274136809526) (lf 12819218590) (lf 12819218590)) (node (lf 123709622509769) (lf 1080989262411546724) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162383) (lf 6493947545257412608012) (lf 3162383) (lf 3162383))) (node (node (lf 1946378253) (lf 105563585773596) (lf 1946378253) (lf 1946378253)) (node (lf 98531217821732469624815622) (lf 1026938369496236090) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 1130525562193559572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490121) (lf 118757188632596) (lf 3490121) (lf 3490121))) (node (node (lf 88859811120685952352403462) (lf 12885426216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 9150503904843137646664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 138001461477438) (lf 7315497005) (lf 7315497005)) (node (lf 3539321) (lf 108863060230186) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235835932) (lf 999903583229689918) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 116555346772008) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 9150611991234194735176) (lf 6375989323) (lf 6375989323)) (node (lf 131957436039342) (lf 1130512371275055172) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81000834017446539126980612) (lf 1035933476740448320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564863632) (lf 954857686116761644) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110882003) (lf 14227947604) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007707) (lf 855785093397463048) (lf 1007707) (lf 1007707))) (node (node (lf 10537312403) (lf 1116978477548240924) (lf 10537312403) (lf 10537312403)) (node (lf 13356277955) (lf 117654858416182) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825608357357961242) (lf 138002266234954) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211553) (lf 909828289194442764) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 116558702215196) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 7896107289032050409536) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930162520133) (lf 1130507970409906202) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359067) (lf 855785094336987158) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 1105960) (lf 14899675230) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 131948912394280) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192781) (lf 8265105227498765598796) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007735) (lf 138003608223824) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 963886877550231636) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 8855464070661142249516) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571222) (lf 14362165334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018097) (lf 891787498379329544) (lf 17249018097) (lf 17249018097))) (node (node (lf 117658348609670) (lf 918820090991263772) (lf 117658348609670) (lf 117658348609670)) (node (lf 55531042086981) (lf 131948912394294) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304989) (lf 1130522262853320712) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 7305586274501646270484) (lf 3522861) (lf 3522861))) (node (node (lf 10625756967207314882576) (lf 125354795368476) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 972888033719779464) (lf 116561118134336) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13208400238163494748198) (lf 137999850012710) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539301) (lf 10066984982) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1613957) (lf 9328607286) (lf 122058542137406) (lf 1613957)) (node (lf 7449468967) (lf 1035922479140782124) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 9150611993433217990732) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 76974940848136) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 131950724382810) (lf 1140957193) (lf 1140957193)) (node (lf 4362575901) (lf 126450682773558) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769429) (lf 16643981402) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 666609716033650700) (lf 3482023) (lf 3482023))) (node (node (lf 50031738740763) (lf 10469457948) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182341) (lf 109957203165242) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269340878) (lf 1130534357749841932) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522881) (lf 855785094202769428) (lf 3522881) (lf 3522881))) (node (node (lf 1876131) (lf 442408) (lf 1876131) (lf 1876131)) (node (lf 927853687049044106) (lf 1080969471202246720) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261412394) (lf 1130534359763107882) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359091) (lf 12349390886) (lf 3359091) (lf 3359091)))) (node (node (node (lf 109960357789828) (lf 1138742) (lf 15972810832) (lf 109960357789828)) (node (lf 62126769446957) (lf 7822320301741961707564) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1008922871206723668) (lf 119311307415701) (lf 119311307415701)) (node (lf 136356019618006) (lf 675614716265152520) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1812111379) (lf 1080990363735162982) (lf 1812111379) (lf 1812111379)) (node (lf 4362592305) (lf 13422362678) (lf 4362592305) (lf 4362592305)) (node (lf 136904298930389) (lf 136354743648356) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455))) (node (node (lf 6241361941) (lf 900805693421453340) (lf 6241361941) (lf 6241361941)) (node (lf 127007083520195) (lf 7114276922) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153045214564942040) (lf 1130496975025029142) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440973) (lf 130851816718356) (lf 3440973) (lf 3440973))) (node (node (lf 126455515504774) (lf 1026930672914726952) (lf 126455515504774) (lf 126455515504774)) (node (lf 112713566560397) (lf 8265096218100487585864) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 138003206307928) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 101166881570864) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 13154844740) (lf 1335429)) (node (lf 33538124898317) (lf 117654858416168) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 1080973869248757832) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946257) (lf 1130514570432561222) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95118293049477) (lf 12886040640) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 963864884297777196) (lf 1466515) (lf 1466515)) (node (lf 135804653084887) (lf 1008923970718351446) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007677) (lf 999900281473581064) (lf 1007677) (lf 1007677))) (node (node (lf 117108525670533) (lf 7084324429206577840156) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624729795) (lf 126450683035702) (lf 13624729795) (lf 13624729795)) (node (lf 6510321755) (lf 1130484879457419272) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 104463000387596) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 8855401011470265925660) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 8855337980866691924032) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603345246266892356) (lf 137999044706330) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3244383) (lf 999900282413105174) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630585349) (lf 864785690750451719) (lf 107764890763326) (lf 4630585349)) (node (lf 130304007577741) (lf 16643981352) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 1026932871938129996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007699) (lf 1130534362850115672) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 1695889) (lf 1695889)) (node (lf 33539064422427) (lf 8855473077860397006892) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 1026943867054456922) (lf 1777753) (lf 1777753)) (node (lf 17248952513) (lf 9127460872) (lf 17248952513) (lf 17248952513))) (node (node (lf 5972877333) (lf 1080949679992520732) (lf 5972877333) (lf 5972877333)) (node (lf 125907571876035) (lf 16643981366) (lf 125907571876035) (lf 125907571876035)) (node (lf 1008927826794610844) (lf 1130484879725854732) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359031) (lf 82473304375316) (lf 3359031) (lf 3359031))) (node (node (lf 6644097059) (lf 1080949679992946716) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 8486466149786613104704) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846502) (lf 16845684774) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359083) (lf 130851950936086) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 116557561364534) (lf 13153992772) (lf 581639)) (node (lf 12819243183) (lf 11543199788) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 1080976068272013388) (lf 51132995625029) (lf 51132995625029)) (node (lf 958565) (lf 828743704423596040) (lf 958565) (lf 958565))) (node (node (lf 139273) (lf 1106010) (lf 139273) (lf 139273)) (node (lf 34638576148527) (lf 900825483422728246) (lf 34638576148527) (lf 34638576148527)) (node (lf 8120901717) (lf 126458870415456) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 5682272791614206427148) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 7896071240443822080028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670170696942895236) (lf 1035940071326974010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1008928926440472734) (lf 1130488178797658132) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 7969849205141493235732) (lf 3162439) (lf 3162439))) (node (node (lf 1876101) (lf 131948912001064) (lf 1876101) (lf 1876101)) (node (lf 1679437) (lf 136352327729216) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 1130512369932877872) (lf 7315742821) (lf 7315742821)) (node (lf 3539315) (lf 118758396592166) (lf 3539315) (lf 3539315)))) (node (node (node (lf 221195) (lf 9060433978) (lf 221195) (lf 221195)) (node (lf 91882494582086001678942224) (lf 109962706092076) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990909030104334484) (lf 8486511196778003169364) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583256) (lf 8781325793804024987656) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013707411) (lf 1106026) (lf 12013707411) (lf 12013707411)) (node (lf 141300197695665) (lf 1035940071326974006) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117015867454570708) (lf 136354877866086) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277079) (lf 91268860657676) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 109961632350236) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151171) (lf 1080987063388209210) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859683) (lf 1130512368188047382) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 747680006884605974) (lf 3211601) (lf 3211601))) (node (node (lf 1333091880732508168) (lf 13422362664) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062970472097464516) (lf 116561655005256) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 1130511271360757822) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 855780691592855600) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335431) (lf 10469212171) (lf 1071965575314260038) (lf 1335431)) (node (lf 11068532865974057410602) (lf 737320) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14966972615) (lf 131954818023496) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662171696) (lf 16845946950) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7526974222789667537028) (lf 13422878792) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515669) (lf 94565114265644) (lf 1515669) (lf 1515669)) (node (lf 135804250415255) (lf 8412724221582542372950) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020074998952721350716) (lf 7305766411889671651336) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1237015) (lf 8264916049926136627228) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 1035951066443415606) (lf 15235375299) (lf 15235375299)) (node (lf 6510321749) (lf 1130496974085505032) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 9395896332) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 1026906483659063324) (lf 12819095703) (lf 12819095703)) (node (lf 12101460469257547055112) (lf 8486421113790339317824) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 129757741859012) (lf 1130534358689366042) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440993) (lf 7969849206241004863510) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 900814488306286603) (lf 8191246185913173721150) (lf 10000343173)) (node (lf 3288719403) (lf 1026915279751790636) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 8412724216084984234060) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 1008923970718318603) (lf 1302663) (lf 1302663)) (node (lf 32439015923739) (lf 11543593004) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 15033172058) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 130851011411976) (lf 3195139) (lf 3195139))) (node (node (lf 172041) (lf 900805692213379100) (lf 172041) (lf 172041)) (node (lf 117111747322053) (lf 1035933474257109050) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690034719) (lf 1130496974353940492) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391803) (lf 7305604288900155785236) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 136349911810076) (lf 1400995) (lf 1400995)) (node (lf 58829979607107) (lf 12885639232) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 1130507971483648042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 101165405175834) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 123154631229494) (lf 118760544075846) (lf 1630343)) (node (lf 16040452267) (lf 864785692495446060) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 131955086458956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 8191020976244990836744) (lf 8121147479) (lf 8121147479))) (node (node (lf 663569) (lf 15033491552) (lf 663569) (lf 663569)) (node (lf 12886466734) (lf 918844280247222326) (lf 12886466734) (lf 12886466734)) (node (lf 8120901705) (lf 131956428636256) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 675616915288408076) (lf 3244301) (lf 3244301))) (node (node (lf 85772310036618) (lf 8486367050803601473564) (lf 85772310036618) (lf 85772310036618)) (node (lf 56630687899719) (lf 116555346772026) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 1130507970007253012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 882786896194338836) (lf 3342663) (lf 3342663))) (node (node (lf 56628540153895) (lf 105559156588584) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 8412634141893413404744) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 1130525564072607792) (lf 7584194637) (lf 7584194637)) (node (lf 3424633) (lf 101166478917674) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1269899) (lf 125353654517818) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 8412634126500250615852) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 123159530176596) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956054201) (lf 8191102041038283653128) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 16643981323) (lf 14161207443) (lf 14161207443)) (node (lf 140750441922736) (lf 1026937269984591926) (lf 140750441922736) (lf 140750441922736)) (node (lf 52233044189259) (lf 136355548954736) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195163) (lf 7453250294686092181516) (lf 3195163) (lf 3195163))) (node (node (lf 120956816408716) (lf 918820093004709916) (lf 120956816408716) (lf 120956816408716)) (node (lf 8486430125394151096454) (lf 126450951569466) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181459491) (lf 1130525562327777302) (lf 7181459491) (lf 7181459491)) (node (lf 3424597) (lf 7453250300183650320406) (lf 3424597) (lf 3424597))) (node (node (lf 58827831894059) (lf 1026932871938015272) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 117661166649416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076833839) (lf 104461457031230) (lf 61030076833839) (lf 61030076833839)) (node (lf 85771235541020) (lf 8191246178216592326704) (lf 85771235541020) (lf 85771235541020)))))))
set_option maxRecDepth 524288 in
private def p34829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ac86c8d28a367446c6db51b18b9236b28d7c0e300d146b66d690d91b55457e02980ad22be049a8d5c0e101591cf63fd873ca353031c17351a7a1b238628d2cdad0b56385a8d1c7eb0db9292e5258276a34336146ca85ab21b2364a84cc63d0d3e42643e7519f9c324654717519d9a8a46546a5519b8b26450e31e91430f4946662fc8ccaa32f011c04e515da2ba1c628cac41f22d9464e0c38167015a02348c8c6e70fd21b6a8c7c0490141463603e803d0139462e02d806b23131a9401e803f0301456e20884151c2d1b2e3af86c9815a1b2c37846bd8e2e1c6c35e86c90daa1d748ad46c58d8a1bac0564b81a2aa09148ab8d891b86371c68f84150c3633145c0814f230f02b437386eb0d7a1b1436a875b22b7456c0335185815a0d9437591838fb21d6a8c0c22d041545fe02a80571b5545f603c824522fa102c30d8cf1198a2e040fe82770e621af43738717015a45e40a78d84a2fb36bc70c9179082a1c6c364875d06ca0da4184847b1c4645ee20d8558a2f306cc0f151779bae45d62d5830906d545ce350830105bd45c6014820ea2df0974107516d894e15628b5c411082a45a66ec90d91bad459e86c8e1ca2cb364c86c8d9484f309e405647338e66102c6965163807e01a28b0c05d2231457e37a915d8fb21baa399c24522aa34b4056861b04f31bbc13c86c90e65456e0028364a2b317246bc515780ee01e46c4515581c2036469647038f7e1c0a8a9c1fd13b5450617982dea24312ac0954843848201548a941ffa28244740ff8211045a08cc0238dcf1bca01e411f8843017e06140d1819f1c76360c893805301ba446c6dc912122a744b417482dea24307c40348d3490874484060884322a634d2421d1210182210a8a9d141008e454688e8068a2434504023911d224242e469a514183fe45348a0819f1b0604e40999150a28307fc8a68257228145466b48d350096436a8a0d14105c5453e3f586fea29b1a8c11d914b810209748a4c1bf041d451e3f487569beb101c02b8193015a1b9c37586bd0d8a1dd43ad84330a760d8a0ffc1ff1be91b0605686c10e19451603f815ca25744ac0b3807d1a9d44fe35082df05ce095c180513381660a1a890c2e7033e04e46c14a9783360b82421c13f027235a46c1884181e604a20ffc1ff21be373c16f911d22460bcc6f282151a9e0a7c0238d6900d204fc69a41ff83fe448c17389cb016a21020ffd13f03fd210613082571b7244846f241ff9086210489990df1b9e192431f80b30346067c0cd8e3b1b06367c07881ff1c56436471084b5090e2a5a8a1c7fb0f9d44fe324863f0346067c0cd8e3b1b06367c2848e2b21b244fc710514185e637d289fc4b5090e2a72864c083219144f601e80688f731fc43dc513b8e3602b436486eea27301fc0b09137802a00a40ec51358756445a899c185030e06246cf8d83225f01fc897513183660782897c0fb02c144b613a8a4b815a1cc4360c7e90dcd07fe6cf912b224e01dc2848a9f149607fc0a986ff0d821ba405680df1c6544ae0b1816502ce35a46a79129808a0272893c413081e449671090d91c55448e05f80c105cd44860f88d35223f0104034511d816602d4173511b80ba098488cc1bd03d1445e02c806ea22b017413087cb837a07aa367c6cf0f950b8603f816085bf0b8406282dea22709943099111818e0b8a887c33f0e7714c423846d38da61cea0e4c4e50d09071e0e381c90ca5443627886808cef117c3c186770da31b443f2510b8126100287cd0f90e791226331835f091144263578680a20f07040175105837e011c0ec51038892139487f5101889214cc87fc11908e51d2e3a587378ff61cda87ec12505551f4e3e9863c8eff1f843bf46fb8da21bea87dc065099239c23c7c7fb0f1d43e63fd87daa1ef14bc0bf47878ff61e1a87ac28504fa032a879c667098a43c6092848aa1df191c84e46cd8d3e1fcc36687a90b2543b612d8208a1d714c42f7834b07ed43a627786b10d01439e2b3879f8fbe1f843cf50e58b3e1aac23850e38cb212ec21f845ca1c300540158352a1bf02040df90dd84ba082286dc05901ce01a21e6c317079943660418419062e0f5286bc2770e2e1fa439850d5816602dc2aa50d3871e3ac2868c0bd018600ba867c6570b2e433634f87a90fc21fca0e0c1c10386194a865c05f08320df2864c41b07a9431e02f86810cd219ac1c250c58c4618b412c90c38846032a860c52d07f942fe320864d095d42f63598688a177101421b50b980b201a285bc0f3023942d62968400a16713cc34450b18be61ab2857c05901ce01b2856c43321571d5c854c7e90ee912ce12c8610879b020c20c83cc895b12cc32184aca14f1a8435285748aa734ac2848d308a9f154c063854ea14b113c22890a28e9b1a7c17887ef0fe21d32851c1d7039e00ba850c66109ba19da84fc649213b14d4356509b8a1a1a7c3c790998ff61fb22e7c68f0bb20eec2e750978caa19d42c990958fba1e9e3f887a6a127087c848c69f0e5a1f343fa508f8be6423629686aca1171a3c28d83bb0a25422628b850ea10f193432185bb0b6a098c0f450858caa136433c50838caa198433b5081859e0b44533507f92c60b34492507d8896113401742c18d220a4c16a82c7058141ee28b868f0a76111c286507983be07ca339c6550ce541de21584311889) (ReplayFast.packedGroup 6 0xa9c1519098a4bf17245b7513ba276078a92ec1391b01496e28492598b92332a92bc75b0fb21bac06b80aca4ab04e40d08d80a4a7360c323863f040e2dfc39285bf0fd643643748d79082202b2928c2bd15a9493e127805101b202b437386eb0fd21f64398871904f6078c2fc8bd0a49b046423b47d18fe21f4431e524b83660af41088200a4932c6c16a8b72a48f031405c914885b30af416c51e7818a02e40d881b323cd491623d92438ab6153a91ec033247949062d08612a47f48246e6523d82ce022a91dc14d137148e69048dce9aaf355c6c548bf8d4a18fc350864900f201ec6e291c321b2121c25a85711b8e158c45f522d827248b291bc249047e374a91ac29f05f916ce2d98612a3b300cc01a8d3d23b23562919c6130b663862918c2511b9d48be177827aa233031405f9118a45b44bc6c0522b871a0d92914c5a103d5489e2b18438a44b105c893515da2ba0792911c40f0159488612b91cea43f47945a047298f361ca290ecdbb243702048a4521984b2184a90bd2171b3d48260df9208a42f0af46e7521581e6435a115c07d0456082a8c8d1910159484e37480aca15302b421c90a90dcd484612c8622a41f36ec15e8dd2a41b020412d520b81ca0a1a904c08123a5481e15e8200a40b145c223853b0a1d480e29d8cd2a3d301748f4520180f208028fcc1f30e3e1f8a8f8d1fb0159057603f86a504aa0a1c05980e502ba0b8407a8182979f09ac1368bcea3a7094c107473f8fe21cfa8cbc2e101ea44bc09c813f1aa545463bc87490dc91b8e394879b0dc5355e0728233050d1b0636091f11aad23de03e80e50466465a360c105027e346c02c86c1008246bc69b89b88d931b243bc46c180b21a940c09189235d096e0e2825b041d056635286a122a20b4c8f291e311ee1b0417f81591aae05f44dc8d3701ca04fc88f8d1a82b345443608b31225e474c90080b31aa601fc35091e523c60b4c17f86a502b2057c0c1912f008e23dc8fc4159816644bc6a9807f002a05644dc816b1a7208cc04e5201a25e474c6a9807f0d4247948f182d305fe23dc352815d05c2060c00a80e523f301a48fc51ff84aa07a28fec67523ef1a7c3ee87f10fdd474e15291d30d4247948f182d305fe23dc8f4471f8f9a1c7a6bec015007a060c0af46c1a2a22e1447b8a3123e201fc89791d901ea057c1708163030a06748b186c102721a848f291e305a60bfc59882a523d23472360d1f71afa34e46bf8d1900ea034402880650d8232bc60d84e719b6158c6bd46c1a3ca2cc416b8ccb0a76150436081aea3f71efc37651f78276051468c4d7d9afa04e469751f1853e36328b1c0b3017e458a8f7c6a50d4215c28f5c375096919de32a844109ae146433b46d18da21e0a8f4c255223145468a88b308f231fc43c85151a3e22f4447b88f923d247dc8a891eb23de47b28f5d12f05e6066c54b911d05ce0054132806923d6048c09c890d1a4147ae8f591f9827e34628a8cd8f1aae04fc68d804122a147de08291f71b1e44748f5813922c6346a8fbc0f5237e057c17091ed022a02cc03481391a4947a632591e91bcd47d613882f0a3e32cc417482df1bce47b408f8d8f0c7e192415891f10a72049465784af09d247ce0d68cdaa3e301fc703819d02c203d48f7c1331abd1f7e3f087dea3db363c8978d72a3d747ac0cf912f025203cc6ab51eb9ad646fc6a9477d8fe21df28f4c2a1237e36328f3c20f1b7d479617491e1a3c22e128f1cb4123c32cc416a8bd0a3bf37f42088e0ca3b701fc8ed51dd837e08328edc20d041600a406282e0a25f066489751d980fe03d40bb815ea3af36242e48d948aa7154c68d51738d421a8c21191c09087210c1349172a3ab08fc1208da09087210c8d951d3826635628e8c19f05cd473e0cd82e6a397038c8c651bf81ea2a5a69bd1bf1a6e059469d51bf82d6059c6ab4843908646fc13282690082016435086a300d202dc8e0c62d0c1d210e8e5884321af016c0cf81289087437c8e58a9722ae46fc8aa91c121ae210c0f891cd9a3204cc14f8d16a37b182c3098615080609e286bd1bd1a3d210e132824100aa210c20186130c1e168430a90d722f1472e32586492396067c0cd829f0205472e8df91c984ca0b9a8e0d1bf04ca061417351bf921a46fc8e0818505c203d400a807f02ba016435291af0305471e0c48d78a38301640c29151002a04a48e351bf957e24340c281ff21be47148e091c700fe46fc06482e6a38f06240c38d6aa38324340c2912f030e470468d51c5830a061c0c48d89225e35ba8dfc5c9237e47060f889caa37f061468c8d2b031e0f5468d802b05c124364868041121a454602c9150921b07fc8d9890d1a6603740f891bf010209741078029005a2a5c8e091bb00ee04e46b551c18806102c20883d51c4546fe8e091bf0816104420a91a7027235e28e1cdc521b2370a8e0c079237946fe0f880dd22a646f609c8d6ea2a7210c8a98a30a377020412e820b0422210a8dcc1b30b56079a8dbcd6f1ab604d468f490d833e447417380bb0192097402d890d0252005407980691ab604fc68f46d98fb21b62486c90d225e016c094801501e601a46ab813f1a352436897805b0d4a04a40978015005603cc03483d502fa46dc68b8d6303e217244ea8a1b029a24328dbc165027e05046958d2f0b9212642a989a0a36b)) (q (ReplayFast.packedGroup 6 0x184c30a85a125a2385c2d98dad054a06cc0f352799c46102405e80c3016e108470b839124524a7c1004df58a1237d493c8083083a00841ea522b842a48aa969c05b082e1a9435086a325a6020c20e83d107aa032c307831125ab4b3c20052d38a1238a2968c40901b601441c884390a760da2964c363258711ec095522980a206c400681b306ca48a46d6529f82c61a943518211253e0274051804907ed4a7e35286a307fa351c0448b5aa253058c05b80bd02ca059c6b191291a8d49e62848df52596474696191c29beb486c6e2401ba3a24a7c00d807724f2020c20e83d107aa0f5c18192c9047a09947008df525394b263519279010610741e886a507aa0c44200802125a149e68e88139254d006e28482bd2592007c00d80210182030c1079278a3a34b4c96a91d11c0d4b5615e92bf1b954b4e02d92c925a6474494e52d38a12016c96492cd010610741e883d507ae0c0c969823d04ca4b1470052d38d4614249668083083a0f4435283d50622100402d92d1882e1a8430780cb259f039431652cd9bfa474613291d0a5930af496492bf25354b2e040825f041e00b420e83d4a5930af496152c784be371a961c509082e1a9435192c1010610741e883d507ae00b4181831108024b0c9628dc704be083a962c0771beb036c1c88df4a58708f412180cb041e03946dd52c19b8a4afe040825f22911b6637586d900cd4af69068dc6a57738ec2438d82a52f192431f835d096a4a5a95cd2591bf94ade15e8156a56b102c8d352b3a28236f2958c6ed0f7e1e646e585470ac6371a957c2bd16e54ab6706912b057a08440ab800904014aae37880aca5530af493a52a79afe14246bc52a59c76142489252a3a54609241258dfb0b663832951d20d1b7e370c2d99230a54310147195299a4624a6294fc1391afd4a766fd8e0721b214246fe529ba38614246e552999b7e092c70652979ade372c94ac48719394a4e5b982bd1ade372c2438548a52311bc27e528f87ae0f42946c1651ab54a2e1eb8432a513158c5bc5287890a4262942c5a103dd4a0e00b81eaa503192429c863f06ba12d45b98b690a12121c6bc527f82b2475c6cf527d8b920f1a918c249246149ee20a84071c6549e61ea8dc4a4ef455c6c48d97049242a62b190a8a4eb17245c2527385a24262938c249057a002c0068157077e081a8c3c051230d49be15e8b46a4db121c8af511984da09bc4f34417a232105a8add15b1c421034715526382ce0bbc4b352558d421a8c31652478dce02b2915c2ef057a29228f3d237048636fa20bcdb7082e495471c4417a3ce031c06284170c261684916818501720144915924701ae459492e820f005a06c41ea913b00f6365292ed1571b1206cc89d5165881e104c8b2524780ee48ac8f380c7018a105c30985a1030a02e402886470c7e035c2dd835d21b2491c0d880090366083c8e1840f0a1202b437486ed0fd61efc37f879902a6069c2a35247a27610242078e22a45748ac0f8922d1b3a105c92a92471bc1496e1c88438a48f031c06286130d4a191c31f86a10b7615c471890d92412158c7148dcd0a1248f615e8b6aa45749740cf8e0aa3cf49740cf91e7049a382a8f3d25d033e369c12482431b4248246d14417a4ba067c20b8e139c26093c1288da69c2736e41268e0c882f035c92e819f24aa031405c84171b72383471d8e13224f45246e74e13a45a367c03b818500a2449c05686e90fd61c9437f80c7016602e415e81b304020844895815102aa002c2848e2b21b20f441ea8e2107ae0c4470a838d1bea38ca20bc0d724ba067c92a922d082e36cc7038d9b248e372c15e8e13082210548b3d1671c4d384e9238dcb036648b46cd8077030a031c05c8051015a1ba437587eb0fb21c943ad82070b92389c86c83d51c3a0c0c18885ab2456384a20bc0d724ba067c0c280510d42105c91e82ff24b649b403b80ad0dd61f643ad926323ce369c6d6926f1b45493e1778bbea3cf03148f3924f03e248728f3c6a1033e0bfc06280b90362479c107921d1b8a49be1778509177d493e20b818500a201dc05686ed0f7e1e64350819f05fe44ec2d5924f0b42105c0c280c7018a02fc05c8dfd1bf636fc284820f005a0e1423d8548a49f493c177926f2491493e03b8417177e493c937c5091bb149b6350925d033e0bfc20b922d030a031405c8d851b1e362c6c481f105de083c44a81b1249d496e350925d033e48f417f8417245a061403c925b1b0a363c6c581b303e20bbc927523d882e035c9168185018e02e4028923d02b248248ab8d8923ae02b42e490d907aa1bac8d08d9306060c443ec8d910eb648aa91ec41701ae06140288077015a1bac3ec875b24b6498c37687bf0f321b9c3f486db018a02e493685091b8a082c1158211247a351a936c1850a8e158c935d2091b8d49a66e28509198d498e06380c5017201441db83d5005a0c0c188820f1b82368493391c2a4b7105c06b818500a201dc05686ed0f7e1d1c92e819f0c8e18fc92d90d90b7e498a933c5ab2455498e92a925d0d421a942b880b9018e067c20b818500a201dc05686ed0f7e1d1c92d83d107ae436437387e90eea498c15e8b8316f2158c8d392658b5636ba931ce011bf6158c1c88432a4b70614176925b1bf90bb634582bd05b62dcc16e8b8505da142428385010b8e17046d68d0f24c3) (ReplayFast.packedGroup 6 0x2b437687bf0e8e1a843518de50c520b6c8a9cb8704e2276a684c051015a1bac3ec875b0dce1fa43ba808324c24b44181861507aa1b1605b828c861b1b64176801b061a342436280d901b6380412b8dda8d8b006c17686d9061a3424706808301920f541888303047a4364912819300ee014405686eb0fb21d6c933825722a61b142d591b2a4cf006c7068051253a369c9338df69a13020c06483d506220c0c1e883d7047a18fc86c86470b7e48940c9807700a20af468480ad01b6469c7199127a4ca2e0a684c23d0c7e191c2df81930dda1efc3a38d0905ba2e0c5c285f925aa276c0ef8dae9a131bb43df87470c7e191c2df92cd1b710c3606b86d90036449c31f82ed21b2191c2df9225032601dc944915325b6489403b81931c1a092c02880ad0dde1e6c3e086eb0fb21c643ad86e70fd21dd428085070d164ba42d5917925a22e0c30281f10baa0afc15b8d0906194ba68d98da6a2a737ec6d591531bad4a2600d92250db2449c70682ed21b21a9435092db251201dc0c9824b00a202b42808507029a0afc15b92e91b4937a66fd82e305e637a2974c6e70fd21c3420b92e9231f158c8c74da5882e369c6d282e2a5d31bbc3cd87c10dd61f643ad824b082e1a2c2d592e905ce342a96dc41705ce38028c7cdfb05c60ba40d75127803618fc17690d90c8e16fc36c819300ee0af412492db1706449c06d918ea24f489402880ad0dce1bb43f487bf0eea1d1c89382dca5e70c440728400a24f18fc86c86470b7e2e0c91291270b564bcc6d75127a24e36aa979cb850bf20e4491352dba5b64b8e06d8e32a5b736e4124863f21b2191c2df922500a202b437687bf0e8e4b365c182dd224f077c4ed46d9882e1b64893920d1b7e4b1613082e6a24f006c36c8e0d05da020c912819300ee449c96280c9047a097412983d5253a369c6e983110b5603640f892cd1bed4b1689392c505d936961798da4a58b020c8a4518f9b5e16ac70c4e0d83fe3832893c6d91b7e463c00d8dcf1b42093c94d82ed010603241e883d507ae0c0c89346d985da020c36c80c9047a0f441ea83d706064b6c90692c4a5b70bb404186d901920f54016823d25b6094c10692e325e3036406d8ddaa5c7006c31f82ed21b2191c2df808307aa0c441e89225032601dc02880ad0dce1fa436a92ef0d4a1a8435184010c52026c971814d170a2e0c2fc8b86a5df01446dc8e211bca38540f88037071a019a96dc2ed01061b6406483d506060f441eb823d258b4a6c893d2c51b8d1b66176801b250e449c906929b241a48c404185010a0e371c68380b70db1341e9068dc7244a01dc0c98051246202b437687bf0e8e373c35086a31a0e4bb431492db1b754bb6906923105b60ba435086a30c460a32683d20d1b8e489403b819300a248c405686ef0f361f0437587d90eb6373c683868b05760ad497485a125d701740f752e98c0a180c2ea830ca50f036406780db1b8e376c1158d48a24f006c1768083224e452494352e78066023a971c9bd137217e44da52878036489403b819305a6384c02880ad0dde1e6c3e086eb0fb21d6c31f82ed21b2191c2df85010a0e1a2c94d8d071b4216ac6798b830c060aec15a85d51b8e0c36028839124c20da41869286a24f020c89352e188f604ba0dbc0ad0dde1e6c3e086eb0fb21c6489d81e50c0606dc153861921314b7671586470c7e4b9a176c01b0a1214042839225032601dc0288e2301b64b8411e80ad0dda1efc3a392e31b8a0bb46fe826104ae36b46ec915383e2454a176c5091c4638ac35086a3057a0bb412a92dc85db14241768e2aa5cf16fc972d1a517054b8e91280770326388c06d8051047a02b4377879b0f8202ec7158d0f0d161a84351825d04b6094c6fe8dad0c52376430d81f10c022e1c3018a4b05760ad42d485a50bb64262970c509082e486c6e2928125bf0af496c52dd8c52376496dc61b170d4b6671192d78d4a1a84944c57125114a061738dfc85db064c12582ec8037006c71c51d1880a014418491d0a4c301448e8c39106c9463e20b82e69beb0bcc6f84dd58422463a362c05108261b14028875b0e320d941c68da91baa06cc0f881e2803737d4132823d019202ec284801b253a37f470086d987a20f541eb83032589006e6fa826304b208f406480bb0a02141c2848193003601dc02891d124c243641e883d507ae0c0c18892810b42182430a92d51b5e376c70c8e1103e203642098037071a1b6405652d5832601dc02880db08124b140568e0f0dce0e5c3f492d38eea10d2940c19300ee4a046d78ddb1c3238440f880d908264b361c69186a503064c03b805101b610249628dab1bae06cc93cc1f122754986028868b1a1e388c6ec8dad01b610240d981f1015a44ec37386e90dd616843f487eb0fb2182439887250e32185413b820703c2176c109857d24c147466fa825f018214248e84df5882e1a9435086a32502183c6fa808307a249e41ea529f871a38426fad2810c1e006c6fa8509082e1a943508dfd1c460b8c92a929f0ae221f62b1887ca53f448c87a5281803637d42848421083a385c96692809beb105c35286a10d4637d4041841d07a20f54307927980420c4496a80ca9beb37d412492d30a12064c00d807700a24a9c71180f101b6102405686e70dd21bac3f487eb0fb21dd437f87250eb61c640a892790c1e))) (q (q (ReplayFast.packedGroup 6 0x964922c5bb0c2547960da824900ee064402880ad0dd61f643ad86e90fd61c9437f86e70fd21dd415e801b24e2461c8a582591c65461e20b805107220bac1b183bb08f6081c2ac81b3084636e28a5c41700a236c42ac847b06d616843098e329b63108c71942eb80a20e441b19245086506d60c8801b00ee06d41db82eb1a024b2c93d8da9a56a4492680c3b72386101c6e342eb882e106c2ac847b01060f541888303004200b486c82d300a20bac12d92cb041e384c12980ad0dce1bac3f487d90daa1d6c9778d01259a36aa680c05106c60dac1c685ab1b510bae20b841b0aaa156c04183d506220c0c1e883d7076e470c6e082eb071a1d5c3f487750866371a0dad14b036a102c2088e22836b452c1288191003601dc20b8051015a1b9c37587e90fb21dd43ad81b5241a371413a8dc3232a107c6b78559092a04f46e44275a41a014418482751b8e36ec30d8391087249141b142eb882e01442ac847b06c60e446e3427584aa483402e8dc7250a47420dad14b04a201dc0c8801b082e499c90492c7036e06d470b9195083e461c6bc41b58036064403b81b70a16140c0da41b7882e36ac8ca841f1ada156424a813d1b6106d6040825100a202b437587d90e321b9c3f48731082e1a2c90d80c1019215649669195092a37740f881bf041a084413a827705d647942fc913b03ca06d41528d01036d37766ee813d1ae14b3604086eb0fb21c6437387e90e62094420b80511bae07c49668211041a00a40d881e1054a04a46bb52cd84a209dc30d8e18a58f020412880770322014405686eb0fb21c643ad841706ba49e46d691a51bb207c40f181e503620034152820f06d635e406092e0a4f301dc02880ad0dd61f643ad8417061249e490d80c90ab211ec1b183911b5d49e6184808100a202b437587d90eb6105c2d591d106d611ec2ac80c9041e376c0d89278a5131a94350841f250f156416e8554a4cf094403b819100a202b437587d90eb6105c6e28da123ba370c8ca841f230e35ba8eec5ab23a2371a8a5c01b0a0238ac9508dcf0102096c6dc82d31c26064403b841700a202b437386eb0fd21f6436a875b247237940f8914b1c42465420f8d83230f156407882a508f6457a8a5c309229646061c88e32a297020420b805106c6019c23d80330ab2353c2d2c0c923011406280920d1b99140620b84230ab2140444085a52296465424a86d922a7372409e8d6ea297344470b8df5880a3862688c40d080e388a440c243049a368a2d2c4170a02108c0c8807700a202b437587d90eb61c642d288811b86171412f92409103108c2ac847b032201dc8ca86d91b420aec6b746d98d421a8c12f91c08b8b01446d58dc31bae020412f820f03e206c40f145a5882e108c2ac847b00a24b04184836b06c616841c892c70c25140621182ed8ab2155435286470c7e1a8412c86130b760b7624a8574857703c40a5c2a522bd006e00d82ed0296436470e850101ae0ee470381871c760b74125841500ee01440d982bb0b56169489d43b981ae01dc0c882bd1c760ee46ef8e2f0b531a84351861b0c522e1a1dcd0d9077238ec70e84150496014405686eb0fb21d6c38c85a900ba1bb43df874704aa38bc2e28619a50a49822e2c25501060c0c1ea80b725d916a671d824b1c3a105420b80510c8e18fc6d985bf036616ac0f3888106d20a9423d812f1afd140600d82ed1c76052c86c8e1d082a020c03b8dcb04b636cc12785ab0b52452c70381910a0116a61768dcb01b24a1c1298dde8a03020c12d8db30772436470e8501230e16960f88dde877343641dc8e1c8a03020c129914887730e44717414b81ae052a186c5bf05b716ac5bf422b84a608aa0a5c01b05da38ec713814b1c0e452c6e585c905b60b7688d8db285b70bb415d8ddf03e228c215dc41704ae37d4171414b80360bb471d814b241a4aa46e5414b80360bb471d841100ee06440288251015a1ba43f587251b66052c6e585c9057a06cc103414b85da36cc00d8e3b082201dc0c8805104a202b437687bf0e8e140c2858d110d16052c6ef81f1061a186415d82dd05b62e1415382a305d6171484c42bb8c3201dc0c8825105760ad40db85a90b4a4262186c08104a2292c10891dc8297020437487eb0d7e1b9c3f486db05da01dc02882530456082c1078d4b042206c401992e701160ee40a5800e85db035c36c801b05da0c348a98e0d049648940c9807700a202b437386eb0dde1fa43ec879b0eea1d6c3e085012236374c94e8e010c03186c68486008a03006c91286d905da0c348a98e0d0a024b5c9454d09810601441c885070bf2499a283c39101060144944450180ee064c12585010a0e053415f82b71a124a2e700918fa28237b2684c25500a202b437387e90e1a436420b918f00a202b437387e90eea1bac3ec875b04aa020c1c88d090b4e168c30b9267887210d429d83d706c60c0c1e946178c7e1a2c35085f90c2e306c84c86550cb2342c67e8c8f228213c43424d098722014405686e70fd21c3437587d90eb634241b482e90a7606ba8a9c19300ee0af48a9806313b5454e124922500a202b437386eb0dda1fa43ec87bf0eea1d6c3a391e924ce0b6c94586a10d4618a48a98ddaa5172e1486c8083244a014435086a30c522e1c2fc861b1bae0e44944d26106d20c0c29d928b07a5499e912824900a2) (ReplayFast.packedGroup 6 0x168c5c1475586ba46942d5808307aa368401691d28dbb0da48558438879710541ae86e70dd61fa43ec87750eb610cc1b1836907ae0c0c1e591a48c2f0e440da835d0a060c3470684150036105c2aa855b0ab211ec03b805106120d8c3ab875b0fd21f643ba86eb08660eec5c285a3829e02b411e824f1b49140e0da801b0d421a8c20f84231c1a140c6fd87550b46375c314911b0c3636ac0f88a348b47105c06481b50036107c6f48503836a006c2118e0d083e191c31f85031c02168c6ed911b1b5e16fc2d585a783e228b22d1c417019206d42818e0105c60bcc6f64503836a006c2118e0d08361a8435186dd0a0618a42d1911b1bfa374c2e4861b19f5168e00d84230d421a8c2818629036a383436e824b0722106c20f840300ee052402886470c7e16fc28585c9037602b40a78b848a17105c0288dd91b5a46940f8917c83771bac3ec875b0dce1fa43ba839100a20c248e883630b5611ec6d1854f0c3606ea281c1b50036106c2818dfd228237aa281c503036a006c2118e0d24ea1b72281c01b083603240da84172502100c03b81b50036108c70686dd049601440a780ad0dd61f643ad86e70fd21dd415b82bf0722142c281830923a20d8c2d185a708f6153c2ad861708711b760da86dd241a446c6df46dd8036108c35086a30dba18a41c881b51c1a106c20f8403019202f40a486470c7e16fc5c0820b042235240a78da9970616ac2d48da29a93091403b805124f237646d681f10c36292a122c245049e368a5c0c05100c236ec6d081f10b562e0236ec1b50dba48349598dbe8dbb06d400d84231c1a106c20f840300ee0144323863f0b7e1b749728d491b5208ac6d0824f23ba47143654d498d4a1a8c04283dd07fa2d6a36ec1b50036100c0648077082e05346a486dd1b5208ac6df82e305e636f26d4d2091a7d352600d841b0eef48246e246dd80660c241ee808d0dbe1b743ec87eb0eb61ddc1754d0d854a34162e48ad08eab107c70c41b581ae06d2391c05d04aa032a0dbce231c6617240db46d79a9208ac6e3430d8c8e18fc93d41b786ba191c31f830d1b5d06d600d8417036a092415e81b7076e106c2aa8d051c5a1b5c68891a70e2f1a84351840b230e449236bc0830036106c1ea831121b2383c686841706060f441eb80770d1636ac6d482ed1bae469c0f881b3006e01441cb80670daa1b5c3f487eb0e2e1c8c3aa81e3040e080419883330afa176c10985190d9936a61db8da89c5b341400d8417036e106c2aa81b50d421a8c20a84071c6638b41318d11238138b6041841b07aa0c44181802b0042105c1768077082e01446d78ddb1c2206cc0f88037071a019c36a87e90d76003c07881291af5341600d8417036e106c2aa855b0ab211ec04183d506220c0c1e883d721b206d4124819100ee014405686e70dd61fa43ec87750eb6341470791a7072e10ca688c08307aa0c4401083d10d46095406580e52169341602882eb253e0d8a0dbc1b5057a006c20b81b7080634446828e17232a38942d98e2b0816388a2d9c2630b6538966bc8dad054a2b52682c01b036e344420284170806156429c84171c3212548a5813d1c5906e61778b40836f06d400d8417037206dc9548e17232a107c6bc8559092a04f471241b7837206d4124801b082e0f0c2ac847b2136387c0db8d050576385c8ca8d789c3f098c70f9172a137105c1e185591c42426c24a813d1c6d387e12a85b31c3d341600d8417078615542ad855908f606d412480770322014405686e90fd61c9437387e90eea0af429c81b70366081c1dd82bb2136341489486090c2a42ec8a5d19f1af544a602885a1227607c46f04d0584b2341284dce21232a360a15dc19100ee0aea682c051015a1b9c3f487751c62105c1e185550ab6156485d84330c2a0e6c3078e37092a38821e1c41f084638820dcc1b5049201dc0c88051015a1bac3ec875b0dd21fac15e801b0a72105c345914b2552343c0dc855908f60c2c102836286170e4471142058e4a1bfc03b800b001a0c2c0a882070402147416885c1213506e60da824900ee064402880ad0dd21fac392914b255206e402e86eb0fb21d6c15e80c91c460e4491482010422032402e80770322014405686eb0fb21d6c37487eb0dfe186403b800b225205420ddc55b087106e68a585f706ba06d412480770322014405686e90fd61da439286ff057a4b742fb863f06ba191c2df82bd0492064403b868b0a16140c93885c90786081c5bf82050bce00240d981bb0372169c0a88d0524e5452e00d86a10d4647948a591811c56108c8c3c263238146060da824900ee064402880ad0dd61f643ad86e90fd61c9437f801b082e49c494180c904c6156423d918106c5452e8f281b5057a452c6d68dd903e2276a8a5c1b5049201dc0c88051015a1bac3ec875b0dd21fac39286ff0dce1fa43ba8731057a07ec169801b082e49c48c38db122961564133847b06d6168430486151b5e376c0f8922ea3cb06d412480770322014405686e70fd21dd400d841723ca09549418e2b0846183c2aa86151c46156c92d528380ba06d412480770322014405686eb0fb21d6c37487eb0e4a1bfc37387e90eea0af400d841724e2452c1c891d105d60d8c2d083d707760f7423d9283110608142ac8211016e108c0508d4ea3cb0d7400d86470c7e4794715842324f7)) (q (ReplayFast.packedGroup 6 0x30d46a692af1b4135360c8801b00ee105c028824d015a1ba43f587691c5237341e083dd057a353443c918781ca032a6dbc051015a1b9c3f486d500ce000c89d4c35986a36da8c0c08104160a0c0654e0f8eea489a61ac19100ee014412680ad0dd21fac71486ff0e4a49c491f437386c2006c03b8051017a032420183731c0e37ec0c990d9084237f47098e0d015a1b9c37487e90fd61b6c3b48439000a30d492c8dbe986b08ac1058d4304220f740474439a4fa0f046df83dd0456350a1b9c40306c2006c03b80510322383c70980ad0dd21bb43f587bf0ed21e6421c90d906e630d4957917d8d4a1a8c855854708520f0461e91c304560ff2855ce271b960f0411583dd1a9530d61b080510036383c20180770322384c05690ab0872105c37487eb0dfe1bb43df879922fa0dcc1cd83870dde1e6c3e080c30d4a1a84181800b02ae0af461a847b0702168430184311c6b15c465f4c358322100c06480c3017a0aec2a48d7f1b9638d4107849d186942ae37487eb0e4a1bfc0c88077224a48e493890aaa2fb064420191739b66449e2b1854686e7006c35086a31c5a42ac6658c0506e6331c2fc8623199942ae37487eb0ed21bfc0c88403016e02f400d8077224a48e41e082bd07ae0f641ee81551c2a353c0b18049013d38b637487eb0dfe064400d80770016054c35286a10ae238460d38cbe8873006c5b982bd0871383e0c88403019202f403b841d0842385c6d5824d015a1b9c37487e90fd61b6c37f87250ed237b41e0800524e238166e1822b04163514108808e9bdb093405b80bd00ee0f5c1ec83dd1c1e351411580491b86492c0504deb832201dc9388439a412370a1b0c01b0c8e18fc1ae8439061a16fc1b08da71b0238321b0c35d08720c34709840700ee01440c88361015937a693e83dd197336841158d3c86c30144203839106ba0c3437587d90eb636a437487eb0ed21bfc37387e90eea064431f86470b7e006c65c836101060f441ea83d7060610d48cc926086c31a8435285710722101c1ae801b00ee0d8493091a50b560f1c6d985f9244d32e635086a50ae2006c71d92390ac648f21b0c01b00ee002c1b08153034e32e26d4c35d06c60da418183090eaa469471544398872382a6d2c5bf1b0316ac66347358eb21d6c3f587d90ed21bac1e080ad07ba091c6a1822b1b7d10e6203835d00ee01440c887351c26109405686e90fd61bfc6c0847b1b4a030c00d84170871369603b819100a202b437687bf0f32032405e801b22924a4a6c0c6eb0fb21d6c37487eb0dfe1b9c3f48775032202f41c88407003601dc02883630606002c1e9815307ae069c2194c35805204aa5a9c0510dd21bac3f587d90dfe1d6c0da83628e6b10740c88407003601dc02886a50d421a8c2b88735015a092412692c11b663684115856307fa34f43afc3dd18691cd620e80c30722101c00d841700a21ba437587eb0fb21bfc3ad81b506c611ec21c86179c72121c6c04503818610e609581bb8322032405e8077005203ac079820f02ae054c15e928c836b064400d807700160c240ab82bd2581006e06b81b50376006c20b85030aaa156435286a105ba38620dac1b5223610e20dac1bb0036105c28185550ab206d435286a10c2e383421c86f105ba1a8435186291b56375c0f8861b14691bc612b82e68c2f006c281824f087216a635086a30b4709948e044398376006c20b85030ab206d41b3cdfb232a12546b9813d1c09093e20b82ec837706d40dd824f22363802185c6a10d46461a127c1bb049e140c0da801b00ee01441858e0d082a185c122875b0fb21bac056814f0c7e0d7432385bf224d0c2e0dd824f0a061cd4378840d06ce0e34185808307aa0c4470843678a06093c0dd801b082e156423d81b508721cd420b80510c1e184c30a85a11c0236bc6ed85a305c607c41b382e90b511cd66d782411bb51bc60dd824f0036105c281855908f606d40288e0104ca0b8c307861305d218542d085a31b5e376c1b581f10b531d7c13d87490e69168e18183090eaa388a21cc2651c0106ee127801b082e140c2aa855b0ab211ec0da807700a2101c1c881bb241a0f2c706911b1b7e374c125861b08721de43a486f1015a053c2d443cb84c6168a0ddc391080e093c00d84170a0615542ad855908f606d403b8051047a38341228b53029e02b40dd83ca96a718fc1ae86470b7e36a211ec391080e01442d1823d04ca097c6df8da71ba606cc0f886dd06c60c0c18487551bf91b763ab875d0fd21e6c3ba871b0872078c30a85a10c11093e0da928b049e095420b801b0a06155468881b5250206d402885030036105c2ac847b0aaa156c12782550722168c706840700ee1a94350830906c61d5c3ad87e90fb21dd4375843307ba0eec36e80ad029e2d4c6a4c4e70ae91b76906824b1a7e23e407287228b47101c30786130c2a168436e424f86ba140c0da801b00ee01441868e0d082a168c12786170eb61f643758d488c2f10541ae84170ab211ec028861706060c243aa91a506160da23aac08307a9093e1278dae8c2f105420b855908f60144932836a8b4706d41ae8503061a383420a801b082e15542ad855908f601dc02883910c2e0f2c2d18755049635260c380ac8b470144281801b082e156423d85550ab606d41ae830d1c1a0e4430b83cb082a18fc32385bf00ee) (q (ReplayFast.packedGroup 6 0x105c1738192848b377c2438d7083271074064800d00ee014435086a3032648dc5a94193883a04c490680c9001a01dc02886a10d4636fc6dd824316a504c61c8835d001a006c0a486470c7e1a8435181310c5216fc122819103263834666861b1b46377c4e985ab0836330c2e4850a848b032420b82e702622e041c881fb001a091400d8dd51bda4abc6d34ded80ee014405686e90fd61bfc37387e90daa006c0a481f11b6e019c2d580011c1a485c0ab4dd5a55e374a122ce13048a07fa5c0c00d019202f40a48391026245241ae863f0c8e16fc35086a30c522e046e741318192105c21181311b930b9c70241318192105c17381309a2346f40fe8b7293a7032490e41318846032405e800d003604c46d98ddf1c0e07c48a48dcb07730af44e94131819202f41c883b9229204c2683c00d00ee014435086a311022d4e05681b50b4218b430543b9883a02dc06480bd0722003403b8051246e02b437381b50fd216843ba860b0c2a10d46f483d71b4e37f46e983dd07b207c45258d431baa37da098c41d001a006c03b841700a236ec6df8243015a1ba45a987eb08f6121c37f85031add003620b800d241a095409884030772344491992251b9238342088d069b93489400d841711464a2470c4d118772100c20684131a0f38bc7118d110aa90ee62018407081610141b991250aaa16cc6888e16826304c48c783b88ed7108c71743b98262380400d92af02624af400642759c024abc6e34131830e04c4006841704aa0b9a098c131001a105c13a83b90ed6341c70392891bf5341e906801b082e228c2ac85552136344468382bd16de17249448e169a0f370c253849522a5228e70e8dcb1c76436415e925f1c4d1dae2d98e1f1c390ee603b80510262003412a82752546228a13ac131001a483400d8077082e01441c8876b1a0e4a6405686e90fd61da413a8dbf1c1a381c1b485551a2237f213ac6eb0fb21d6c37487eb0ed21bfc006920d003601dc20b8051077215642aa847b1a220d8c13a800b256d0ee600d80771c76372c1dc83691c4d341e0068e3907970e4420b80510ab2155423d855b0795228e05686ed0f7e1e6400d91268ed7006c21c461987ba228a21cc5391bd904c60068255082e0b9c0984369861249f2098c13106d20644702841f1bf50da6098800d241a372400d83691b7e37ec70690d925710da6006920d1b924a6403b8051015a1bb43df87990262006c89392af03df372c20f8dc282633724006801b00ee105c028839103de06440c78e051c1a35cc20d8dfd061210e43b587d90eb604c20f7c00d241a372494c801b00ee014405681ef0dd21fac3b483691c0e383420d8dfd061210e21b4c00d241a372494c807700a202b437587d90eb61ba43f586ff03de095402e801b06d20af40ab800b0c310da69068dcb083609d637587d90eb61b9c3f48775241a48e413a8dc483df0e446e4800d003601dc20b8051015a1bac3ec875b03de04c429c835d0c7e192425a92951ae507be03b8051015a02dc00d92af0dda1efc3cc800d04aa006c2a4854709061574683413184aa01748ff81ef00521684098847b06d13726006920d0036108c2108e051b92382e6fd92af1b8538160c881931c0d37b635286a11bd7158c71a4de980364aba6e4c41d08460034906801b00ee014435286a10ae237240568cbf0ac6381c1248dca9b93003412a805d250a06d637587d90eb61ba43f586ff23a249840da8dfc801b105c378800c9b5317246de4da58d4a1a842b88db31a9b158c65f424fa2ba02b2006c00d049e38021b3ce0d1b4a369a175c05f0c8e18fc18185b70709093e006801b16e60af4935400d801a0bac201840708161014127912485d70bac6d3800d0036105c6a68559049e38341b38da58c8e18fc1ae8da49a9b006c03b841f0846106c6fd8e0d1bfa16ac18491d10872157e3ac87eb0ed10bae006841705d6100c203840b080a0bb489242eb801a105c35286a105d615642aa82ed1c260b7420b855908f60bb403b819100a202b437587d90eb60d8437487eb0ed21c9437f86e70fd21dd42aa855b1b56388415d8d770932386c1cd843307ae157c70b8c3581060f422afc01b00ee37ac1ee927d1a8a08ac6e1436180a20e446d442eb8322003400d807700a2107c211841b1c2602b437386e90dd61fa43f587d90eea1da43ad83611b5636b46dc83091bd20baa1b0c0770322014405686e90fd61da439286e70fd21b6c20d841f019202f400d836107220f0c70b8ded078a0f042e480051c090d8603b819100a202b437487eb0ed21c9437f863f0846191c20f85bf0836030c00d83611c2e37b46f583c086c301dc0c88051015a1bac3ec875b0dd21fac37f801b082e0d8415e815716da03ac00580f10b560d8c9618d8286c348e49049266801b0d841b9800d1c150dce204840522cd00360c8837306c2006c03b841700a230d470980ad0dda1efc3cc8d4d22e6436403b819100a202b400d855f001a4abc37687bf0f321ba43f587690322006c03b917c801b0e1c02f807703220144181800d06fe1684032913a8abf006c71692af21b21bb43df87990dd21fac3b48191003601dc8558547180a157c90491c31b920f041d283d91b813536323863f1c4216fc6638b731996235c2fc82bd199a370c1299180986b006c20b830d04b2183c02f90d92302) (ReplayFast.packedGroup 6 0x105c0b080f504f704d46ad40cf84b2105c067830d0c1e017c8c08dcc819f033c12c8005017a1074211842106d209ec175823d049a0ee2067c0cf01b61b5a1dcc40304b2096c718427b800a105c6c9827b1b850da600284171b0a09ec6d042eb800a105c6ca8dc504f745c40b0425b800a05641dd81fa847b06540cb8d7f225e366a0fdc07b0722014403180ad0b421b9c30587e90c2a4b4a031c05100f61b2c8e8401b9b4e3834323863f0b7e37ec2d58cc2800b006c0028063143d06d61778b3a82a749245df4131a2d63792002c01b026200140a98a1e82af105c8e44005800a38046f48005257a055a0c9d1b11b71055e0028daf0262006c0f88a1e801b08341088a4a800b003400d8417000a100c203840b080a0dcc89287170b5245a40c990d9232a37f46d681570a01064e2058407080a449400d8dab1bf6385c0f892cb077234020abcd7900170af41528aca800b003400d86a10d46002c314800503fe04c430d8a1d02a707c48d94131801a3782002c00d0d421a8c00586290036064c285800b000a483494c807700a2006c098800d0d421a8c314819306d2064405686e90fd61da439286ff0dce1fa436a814903f5001613d8193001a1a84351800b0c5204c400d8417036a00140c8818f02ae3812002c00b0326003435086a30c52006c6f6800b0326003435086a30c52006c285823d0102002c709807700a202b437387e90daa006c098800d0d421a8c3148193036a017c13d91251b7207c40028067070e0e6c1cb8e371c2a0c3c1be847b093a0aec6c1400580ee014405686e90fd61da437f801b0062001400080330782054c12d8d4f07ae058c10880a4847b002c709823d032509ee0c9800d0d421a8c00586290262006c13d920d25320da40c882ea86d338346fd8dbf0c3643646fb42eb80ee014405686ed0f7e1e64906800d0d421a8c00586290262006c175841f224e228a175ce211b86186c15e8b7084f7064c00686a10d46002c3148131003606d420f8e05003604c4005800d0d421a8c3148193036a436470980c9017a01dc028827b1c1a369c6fe861b03e2332452585c90422082c6df427b8036002c00686a10d4618a406480bd047a082c108825b0a1636e212dc07700a2006c0f89249225908f603b8051015a1ba43f587690e4a1bfc37387e90daa003435086a3001618a4098801b0292142c0fdd1251b9e485c938887716e210ac1e041b58a1638820c9c00d0d421a8c00586290262006c6e98dd71bca372486c808104b637640da823d1bbe064c0fd423d882e156425384951bb907ee0c8807700a2094405686ef0f361f0437687bf0f321ba43f587690016006c2a4847b0a8e180c21782eb078106d600681fb13a5064e66585f91999002e20b91c90262003400d800b241a0c2c2108e0a801704c40c98417036a002c0c8818f1c0a37ec0abd16d1ae5002e0988193036a003400d807700a2002c6fd8da721b21b640f882411bfa36fc05681b30dd244a43f586130c121bfc3b480bb016a18545258211042a350c02380a1013a0f5c0b183c503fa0552005c00d0d421a8c316807700a204c40c98243015a1ba43f587690e4a1bfc37387e90daa06d4006801b0c1208f415e8dd502ae2dc40058009085644a41e091ac847b04c40c981b50c1e097c6e641b5801a006c03b80510192108c2108e051b5637ec12681f1015a1b9c37587e90fb21cc438c81b50b42182c30a924904f506d66d5805122f217120c9c00d0036375c21086d91b9104c6006801b0c8e18fc35086a306ba064c3148131223607fc2df850b1b02368a098c00d0d421a8c0c98629003606d49068dc9026206446f64131832606d490692990036003435086a30c523724098839100ee014405686e70dd21fa43f587750ed208f47068dbf0c360da44678435251e37f211ec193036a483494c807700a202b437487eb0e4a1bfc37387e90daa006c00686a10d4618a46e4839116a60af46ea41b5801a1a8435181930c5204c400d807700a2384c0da80ad032238342858dd2836b1a843518629082e1bac3ec875b06c211ec2ac81b50a164aec02d847b082e04bc95d41b586ba18fc32385bf1b4636046f241938262003435086a30b460034098830b082e064c0c88e050ab2155423d855b0479064e0988391001a01dc20b8051032648dc05686e70dd21bac3f487eb0fb21b5437f87250eb61c640da8877057a369c0f88db72262019c2d080050c260d8c060847b024a04bc6b94877801a1a84351862d1ba906d603b8051001a48dc05686eb0fb21d6c37487eb0dfe07ec00d8417241e21dc0ab80eb001603c41b192c31ae1064e0068193036a22041208da6836b064c098839100ee01440568b812596097c92081b4970301dc02880ad0dd61f6438c86e90fd61bfc37387e90e621b5400d8da11b7e07c46db80670b420004001860902ae078430a82d504f5064e0068dd31b764b2c12f8d068263003400d86a10d4604c49068193223618a46e48b81032238147068dbf0836186c6fbcdfd0b9233225c0c01b001a04c4906819322361a8435186291b924a641c8807700a202b437386e90fd21fac36a86ff0e4a2e046ea82bd1bdb142c7064dd5803601dc028815716e20004004806704da08026e4d20f16e52e0635086a30c5236ec5a9cdcf0a17186c66641938192105c2118dc90192))))) (q (q (q (ReplayFast.packedGroup 6 0x44bc07a827b00f202b437587d90eb605641c8855d0b460d8c2d092491a220912031c005084608f406b8421080603240288d8b1b2a365c6cd8d93048601ec0318391015a1684373860b0fd2185470740cf800a105c0678d8f23da01fc1b940cf819e105c35286a305060574906825504b6171404183d107aa4bcc391415d8506001420b815d04a6020c86c83d51b2600ac0b04253819e0a0c20b82ed04b6094c198c07f082e058407a912f0662141c03f841702c203d4897800502b2172413d433180fe105c0b080f5225e1212153c5f9146905760678e130506001420b805102ba156423d8361076e020c1e883d507ae00b4015830306220b846c88d9f1b0a468401b838d082a0dac3ab87590eba1fa43f5879b0ea61afc38d83330662474c00281590bae15ec68180510d16455c6c481b32372003c15382a3088a466a1b0c417019e465c176d2090b89057631f80cf0c8e0d742df8e130506001420b8051047a05741db808307aa00ac181831105c236446cf91a1071a10541b288f324ad057631f80cf0c8e0d742df8e13050600140ac84170c92456c0ae8603225e096c25a825305da01e41b085c9234a389c2e08d7886c301fc20b816101d644bc002823d1b064aec6dc82a525c6457a0aec0cf06ba456c002823d1c260a0c0ac841700a2036c365807f225e058412d80f504a60bb40ae8079015a1bac3ec875b06c2121424391588d97036c1ae915b000a367c6c28d950b56018a12dc6a504b51716002927e85070a0c2e280c30c0602f420b8161005247fa301c0051b2d171600282830c2e032405e80cf082e180c6cb912f02c200a407a820f234e171230bc0c9017a00140ac84171b62106c6cb8e2302c21724014820f1b8d180e31f80cf0c8e0d742df8283000a19247198d971b5e38bc2d5912f1af612d42e0c48719550bb631f864706ba16fc1e582ec85070a0c06780c9017a105c2e0912f02c200a407a820f0b8a43642e3c6cb1aed1716002815904f612142e485068b8300140ac8d931b3e436490491d68abb036c20180630a0f17146bc4283819e48b414141939afe04d46b3414b819202f420b81610052083c07a912f000a05640a5841b032606546c18d79084b17246b74193a46200140ac84250796064c2d584859b06120e09a8d68884b0d7431f86470b7e036c20180631b5a0ae615c8d78829744bc1ae80c9017a105c0b08029041e48c4075802b0722036c201800500a208f421283d307ae05740a5929700f202b437387e90eea158c219415d86ba18fc32385bf1c7636cc6bf85ab0571052e918839101b600140ac805102ba0f2c03c80ad0dce1bac3f487d90eea1d6c2198d090a76360c0a58db88797373c2d58da082bb0d7431f86470b7e48c406d805105da01e40ae42ed9b4235bc15cc2a516590a0e06d8403016e0324002815900a21a2c6818d9f04a20a0c90691571b12475c2e385c1083608f46cd80ad0dce1bac37687e90fb21efc3ba875b0e8e1e6468492ed0a8e152415982b90aba0bae242848321310a0e0028d9f06ba0564323863f0b7e36142d5920923ae106c66381fb800a367c6c285ab06ba18fc32385bf04a2036c2018051047a10946cd88f302bb02b437386eb0fd21f643ba875b0a0d033e3018259000a105c35281fb05da07ec06780050a020bac1e582590c1e001420b805d0b661c8c87a8d93050605721e5c25903f6183c0678417061a017c87a815285d7096430780d706ba101c1c8830d07960baa280c6a50d4601fc03e80831a760ff430c8d9485d7001411e920d00ba185406b841700a21c8c87a828302ba49dc6cd41fb819e001431f86490846108428081fb1b2e1dac89782eb1af514060028421017a1c5a0fdc0050846108420e80cf0c7e19240fd8d951c4e44bc6bc82eb896a4a520fdc2eb241a0014211823d0806030c05e80d704b2105c0fd912f02c200a407a81eb0b42018c124827b84f635ba0fdc2eb241a0014211823d080602dc05e80d704b209a46c4824903f6018c1eb83d907ba16846c88d3b0c16012405082811aad0bae0028423047a107420180bd01ae096420b86171b5a0bac6ca8e27049a01e42804617800a108c11e8403017a096420b8877225e0584014820f0c2e0924467c24d1b41185e184807b0722035c02880ad0dd61f643ad861706c521de0028d9c819f033c301c005078b47b46c7807f082e0dce0b080f5026a357a067c0d704b2001420b86a50c06033c176cd9704b701fc8a28161003a03d41e280ca819f035c3018005082e1a9412d80cf0b66364c03f914502c21c8c07a83c4819f035c301830d21b2096c12c860f019e092403c8005082e0144176823d06e602b437387e90eea38a430a80d7000a05641dd90bb0ac638e212dc25901ae180c30786150c261684067824900f20014028835d080e0e4418683cb047a02b412d86e70dd61fa43ec87750eb64b4421a8d9b1c4e0f5c03f83d08c070014211823d0842107420180bd019e092412c841710ee180c6cb912f02c235ec07a88a3826a359243bc0050e2f105c36bcd93225e05846bb80f50d9704d46b04603800a105c12d8d95225e05846bc80f50b8b04d46b145a3800a108c11e841d080602f420b825b1b2a389c6d68501a25e05846bc80eb07730a9493640cf819e48341dc43c581ca060a1dcc0051b120da68978d6f00fe) (ReplayFast.packedGroup 6 0x36fa038c42122fe100c8ab80ad0dd21fac37f8070814f14246f84071884602dc02d800500e2029c68d4071816e016c00280711a4a029e0348015025101c605b805b000a04a400a81bb00d2154a01bc38700e1001e23d8502800b001c0c984170296020c002816100560f5420d81e0800b001c0028417006e05746c4403781b200146c58d8503e2052c86c8d93076e00dc05580a70152001c028815703fe46848bc86bd0722365a0abc157000d052e0038417029601fc0b0802922de052c897800703c607fc01b800502b247142e491c683c7001c06c81e1084616a20f0d12f006e04e40c68d7e8297001c20b814b02bb0974173414b800e105c0a540d788460c3201bc417000e035c962922d02ba036486c8007000a0144323863f1b0a364c6c581f1048200dc0ff85bf082a16ac92e882723750576003815d0327105c962415d81ae48b406c80051b1636546c2815d080a365a0aec1f1000a365403d8007082e46ec0a5d1c90b89036600384170de1001e00280070789033e211830a801b100c20685b31bf5001e067800d000e0174906825b0296062c86c8083076e001420b80510c7e1a84351864902ba44948b48d9323860364897816100f200ac1ea83d30806106c1eb80ad1c3218a48b384b50dce186c28587e919661dd429d843682bb020c20b8051032605740b092f1005603d41ea83d30806106c1eb8283090a078405680791ade22fc6e541e18dce1fa43ba82450722186c21a415d800a105c0288d8b1ad6455c6cf80d9082a02b437386eb0dde1fa43ec879b0eea1d6c3e0815d0eaa0c0c1888d91071a0d8c23d84870ab2366a0c9c005082e01448978d8b22ae367c06c8415015a1b9c37586ef0fd21f643cd87750eb61f040ae875500560c0c1888d91071a4b220aec0051b3e10546c580d90d421a8c20d8d970c52366c300850a8297107418540078316003486c8083000a105c36b80cf001a220401b90d90106105c31f8649000e44bc0b0802b07aa052c20d8d7b1b5e38bc25a82a500c7121c5894007910200dc1db800500a2367c6c58d852342105406c81f124ba018c3aa83111b220e346db86bd000e078a031c0051b3e10541db91a11b0a436431f86470b7e106c0ae8d9703f6232a01bd0d9000a105c028841d25961d54015831105c236446c58d931b0a455c01b838d01b207c403386d50fd21b9c05684071b2d0036031800d241a171403f841702c203d4897850700c6003490685c500fe105c0b080f5225e00140ac920d04a6018424185c9236d00360c580cf00c6064c709800d00fe105c0b080f5225e141c0318e13019e064c006825f03c2104495041e1a3b6084403d807f082e058407a914502c64bc48978051015a1b9c3f486db090a0a0c0f091d9011608b469e41e180f6014405686eb0fb21c6437387e90e621b6c108800502b207c413b912d0bf2492489d81e50776000c152808f045a34e2006c005082e367c2e28d8b1b2a364c6c2807b082200340ca823d232a35aa006c1f101b20204002815900a202b437386eb0fd21f64398871904f635ac152824f03c217e40d8800c84f707c406c8081000a09ec014820d042209dc30d8d9684f7105c02f81288327018c0c9920d0662171212fc00502b244bc09c8253884a360a109cdd91b7617246f24193819e018c916835d0c7e191c2df80051b3e36142d580050b4e362a0aec081000a0144064820f036244ec0f1823d0d7a0e4430b4063819e018c185818b019e018c0ae821300fe44bc20b816101ea0bb403180cf0d421a8c0c9862d0c11064e03184170326156423d80cf02ba084c03f912f25e2058407a825304be03ac44080510b420a8c0f8827b22f201e40d9871b22521e6c37c83611af20a940934361880a0912151c0cf050735c409a8d5c8327033c031815d042601fc897841702c203d417680cf00c60574109807f225e105c978816101ea094c12f888104f60a0c0c98506850749543044193836601e4894840f0325094e35086a32381084e4408005082e36546c98d850426156425384951ad604f46cc4213800a1b646c481b302b2170c2e5807b1b1607c406c8d0300a21a2c11e8d9b22ca44ec05691290dd618243ec86150e32292c898821303fa19941518b730a0a13fc84c415d80c6033c185806304a644bc0c580cf25e201fc20b816101ea057412f85070612103403d888100fe105c0b080f5225e014405686e90dd61fac3ec86bf0e320da414182ed9ada04d46ac428380fe105c0b080f501d644bc02881b3001e00d46ae8d5303e20a94898425380c6033c0028d9506160c2420680cf000a362c12180d9082e1a846c281f102ba097c6c481b304a615642aa82831b3212642738d6b1b2e0bfc152839105de2b5a141c4170aaa156c2ac847b000a01441c983630dba365a129c0051b0a07c40ae825f1b1206cc206807b048603640ac8051047a02b489d86e70b421fa430487310eea185413b8d9703fa0e4421a83bb16e505761ae86470c7e4912031c0cf082e02f42108063225e058407a85c7019e032405e841700c60584014820f04b603d48978005084608f4061815d03d61684129425ba46e479c6dd42538aba38c20aec0bd082e033c031816101ea44bc122815d0a0d09164518d7a82bb0c2420180cf11020014211823d01ae014406480bd082e018c0b08029041e)) (q (ReplayFast.packedGroup 6 0x18fc6d380c7061a38346fd85ab000a349432385bf0d4a006c5bf814d1362458c0be40378c7e001c063830d0c8e16fc01b8dad1c56469415c8e230d4a1a840d085711c4e158c66b4037800e031c186863f0c8e16fc0318073010a08ac71e8037010e4aa465c4087854a078415e8d6e806f00dc15e8d0480e718fc32385bf0d4a1a8c1fe817f00e6021c6d78d3d07ba059c4c140878d461a941fe80d7011e021a039cdb91b0638cc6a79239054a0f7415e8ac880c7001c063830d018a02e40d08063037600c40398dca806300c410740d78d461a941fe82a51af634e46bb83dd0b563152043c087162d023e2d58e191a8a0f7457d408796560eec57b403181ce00c2031c63f0c8e16fc0028d1d1a6a34a42a98d80800f48240034031803e005c034400ba322023a003c6470c7e001c005927f0322063c7028dfd1b4e36fc7068d73232a17242df8dfb003616ac0a78b7e801700c46c78195047a002c6b540318322063c7028d730017465406b4007a2ae1a943508007001649fc0318161006237f470685c9010e4a1c093415785ba1562093c35d253a0792043c41f032500c615e8e2501520d7415e815701ce00c40f782a52552360a018c2bd109a213c5658ad1077a142412985c9077e03c46dc8e3b078606cc2ac847b0576049c37b86f50f7e1f6436387270e02003c10081510062021c1088163013a353a0b0c063001649fc31f80050c8e16fc0b08d251bfa369c6fd8e0d00b2039c2d585c903c6006a0b0c63f0016191c2df806324fe001c15e81611b5a35e471591a5054a2b3a0b0c063001649fc00380a922ae05820f0c2a51aee360c12982da82c30af40b081e103df4aa46dc41e1a2fe06cc1528d771af6360c12985ab01be494a0b0cad102bb172471e4157800a347468c8d0d1a69018e005927f000e36fc6d08d6f054a00dc1ae928900c501c61fb83a700d9018e94d8b1a806f191c31f8dc30b7e0f2c596400b800e001435286a304b2002c3608d8f1b2a346c6c28d6b1b2e016407382a5006e1084065807d00e2140201bcd851ad60a9431f864901ae364c25a80631b35002e003803702ae017c1ae84212512096435286a30016039c065807d07fa05746fe929d1c0218646a1415d857a213c43c888310e64a9c1dd82a51b59055e31f80a922ae19248bf830d01ae100c25a815d1bfa369c6fd8e071ae6380418484870a122c2450a81df06d6055c39a415d81ae0c3415e840322fe1a94350857116e64a9c0b080f11b5a385c713815d077105862018509254e36cc3b580f1054a037c56680ad0dd21fac37f81a702a1002e0028d1d1a3234942a9800a806f096400286a50d46347c6df8dc51b4235bc02c80e7054a00dc21080cb00fa218c42e807187fa0eec42940379ade18fc32480d71b8612d46e584870a122c22003c00700e249fc01b8161232a0d740f08dfd253a38342e481e59c0e1a9435085711c02158c65d41e1a32a0d7493f82bd03c24aa496c916683c346541ae92a5255d058631f86470b7e0584073805b03c237f46d38dfb1c1a0d9c2d585c903c72dfc0a689b1231201a20f0c2bd25ba1a9435081bb0aaa156424c857483770af493a814b1c7500de003807102c2100c05b805b0152455c323863f0d16064c29c919522fe16fc0dd8dfd1a1e36b470b815d1c560af42d580ad16da1ba437587eb0fb208143ad803706c906ee31f80710c8e455c0038161032646542df917f0a72100c05b80a90376369c6fd81571c1a0c242d580ad0b921bac00d8b7f0fb205343ad89b106ca0e1c8c541bba2fe100c05b811f057a07840dd8b6f0b92037c05686e90fd61bfc39292ad02a907860db914a83770af48bf92a9080602dc02d8db90366037c05686e90fd61bfc3928201040e08441dd912b02a2000407791931ad2353c02291ae8327064c6fe92df1c4d064e35086a50ae2064c70392a91c75064e2848275255e38342b185c91975058600286470c7e34746928d2b1a6a0af42e48b6f0aa646542df82db1a5101c612c805b0152001435286a10d4605843608d951a36365c07380df00e20c34065919500fa14042b88d9b07fa0eec2b188a482c30964003805b000a05841869195032634c407380cb00260014698805b00d1064e35086a5232a15c41ae825900b600140c98553253a142407382bd1c4621f406541938d421a948ca857104b2016c0028b73057a349470080e70ac623240654161800e02a4038815702ba052c06f876a82bb037c711415781be38020a5c509255d02ae00280df1a5901ce323863f1b8616fc1e59268800f37140558dcf0822368402a80051a3e039c6c4805b0152455c0038073015a034489e8d3e80e7373c2088da100aa1bac3ec875b00e646542ac8dc308f60c241e5836a80e7373c2088dcb0a124ac2003cdc51b9e10446d080550152001c05680df1b8d001e6e784111b4201540028d1f01ce1bac3ec875b000e07bc18483cb1b8e0d941c383891b82010c03940078dda1efc3cc86e90fd61bfc2088dbf0a12001c2a440ab800a347c073805b04b202ac18686130196004c011806b06ea04aa055cdc51b8e10146d08055000a347c05491570846108405580ad01aa34fc06cc03d235d02ae6e28dc3061236246e58509080a001468f91570dd21fac3b483c107b20f746e08d3f008646ba054c0a90492091c6d340a9919e) (q (ReplayFast.packedGroup 6 0x6c054805d0b4201ac09883651c3a38642848438806f48340028d21006e033c0dc41558062049a098c40d1be9049e0028d3281531a84352857100ae370c70e8e19057a158c43d401b884216ca003cd9d0036001c6fe8077030e02a48ef81311bce374c6d38e0d0d420bfc35186291c02186c0aa808122920314064812682ab037402a8241015a1ba43f587251b7e06cc2e48203179e28ba098cdfd1c0e14247038e0d1ba61a9435086a30c5238042b885630c3632f2054cde7026202a20a9c059008201b2098c4230d420bfc3518127018a4702093c6a50d4215542ac857509d20ac2054ce070a121a843528deb1c01018e66585f9198d006e00d800711021a8417f8063024e36b46ec805505de03740548e27034205746bc412780c60314003801b024e068490d86a105fe22040988153032201dc17780dd23c60ef41298053015a1bb43df874702aa17246d0815d854a2b720aac1911b72373c15282d88263084c907921e824f1a8400382ff003605746d181311bbe015409340f196762d0428485c91c75018e350800705fe006c44080050d4a018c6958dad1bb2015417780dd036a02a471380f10d4a351c0bf81e28153064403b9225015a2efc5a386e7029a1fa438681af0ac6388a031c6a1000e0bfc00d806302aa05740c7888105de064c6dc86a10d4618a40548dae83271a94350819301e2064403b80dd00aa104405686eb0fb21d6c1778005036e156423d82bb1a3246548ba8d28836f020400280c9041608443994193800a1a943508d3501e300f407181930aaa15640788574832702042d2418f8a722204352817f243603242aa85590ab611ec0c8807705de03740c98d3d02ce200c0c74193832201dc02a818f02ce353c20882bb015a34e4375919d0fb20c242d5875b06d50576350800705fe006c0ae814f000a154c927415d8d420bfc352817f05de2244177815d0822049c0f18d4a82bb38ec6a7850902ce25620aac6a105fe22046d181311bca01540938ddf032601540c880771a82034405686eb0fb21d6c90d80c90ab211ec15d8d71232a45da093c881032201dc2848bbf035a06ac2a380ad23f61e62031c6a1000e0bfc00d8881032201dc351826703c2049c0dc805900c601f407180cb083e18a48bf81bb057a06dc0aa86e90fd61c940ae81b303dd05760ae82068377373c6e382ef0153186c5ea4063800e006c35082ff03c21a94351823b02fe079c0dd800700361a8417f81e10d4a05fc0f3812700c606cc02a82bd1102064403b841f03f61fac37480a9036f06dc70c41fb857a01dc39292a9040208546a741e7a4c634fa0f1c16712cd06e60028d351a3e172415e81b883c3084c9078b8480374afc00d80c7018a183c0039254837748ac69e401b800e006c0dacdc5057a376435082ff05de2d1a078c05901e1064e002814f1a41063e0d7896112b21c4c1de91f082c31bb405641278d42001c17f8037029e021e35286a3047605fc04382bd024e06d4284922b1a95049e6a08ddf02ce14244a140879b7634fc6e5816705de14244ac4037800a347c6908553057a06d200dc0871b420af40038da30036016435286a105fe00dc071803d05de2cec28481271b65055620291aa80d70e1c035414f807a01648d74087800e006c02c88810d4a1a8417f803701c600f40438127884615542ac857501e3139c035408781c601540c8807700e60af40d980d70dd21fac37f8725040208448c6808702c605540a880f1254d035e0548ddb1c5e037491140a9880a037c0564087807a038c03e80590d4a18fc3518649231a02840be918b07ee03cc1d583a7224101ce35086a50ae236ec6e58dc705de14242b18bbc806f1a8400382ff0d4a1a8c1fe817f006e108c031c5550ab215d424c8062806f1a943508571006e0af406b850912862dac0d48b3a806f1a8435285711b7634fc6e58dc707ba0bbc2b18b9a803722040c88077000a34746968d1f1a4201540708405015a1bb43df8747057a064400286a50d42021c17784230aaa156416c8575054a126468c4007800e00140188d1a800f001c00d803680e338046fe86a50d46350c1fe817f07ba059c4bf4037800a349405980bf223d00c602090da8037006c6d68071003600146958007018a02e40d08037057a00c46e24037a5b2389a00dd209000e00dc00d8072811f458c69b407380c6023c15e92751c79006e00d8e2880e335e43bb82a524a1006e9048037000e006c03b8185016602fc05c80050d4a1a8c0548063011e0af40398d6d1a3a36bc02980f1007a101406f80ad0dd21fac37f815102c601c404f4073816602fc0028073054a44f468c40738366015406280c70c2616840c286a50d4601cc5688acb03ce0fdc1de871b00921e6c37780ad01560e9c857408f816602fc002913d1a3d018e35286a307fa05fc03182bd00e6049c1528daf011e34f2093cd7b011e34e2031cdc71b4234fc6b783dd02ce0a944974037a412001c0d0801b06ba00dc03182bd010e02cc05f913c80c71a8435285711b8e4a6c6a68dca806f0684352835d0d460ff40bf8037057a018c06bcd4b1c5e023e0b383dd1281021e35086a50ae200142a98d311a5a158c5b5407395a22b2c1dd8ac880c714245b940378d421a942b88dc71a7e4a6c6e585630ebd006e00380c7061a00dc6fe8e0d003617249048dbe8037) (ReplayFast.packedGroup 6 0x1d7e19f84788ebb18fc356475b88e219342cf4757862e080a3a8c3cf0f751d3e35786ac86b717a4316435186a200641ad474b86220d4a3a4c37305451d1e35886ac8e8b190434047418efa1e9c20b863908711cd61a584768e67112423a4731868a11e2397c6b50ae91cb6326859f009e0c4c1a9472b889211ca393c6b50d591c9635c82fc8e471e742b34721868a439238dc77f08bd1c6635b86ac8e2f1f7c22f86330ce51c4e08b84768e1716142c1802e8e131f7c8414701814e1d0237fd1f70ce51bf63ef87ba8df31f7c33946f78d721ab237ac25d239d1bce18783a503f51bbe024809e8ddb30d43aa831121691bae8d187588dd305ac04546e78a5e060a36ec03d013d1b6e0cc80fb02b51b662f983fe8ae702dc05a860e8adb15cc354856c8daf076414a82a08d97068c2ab46c78b16194a361c07d03011b0629986ac8d7f053c0bd46bd86360c6432946bb8a8e0d4a34fc53302fd1a2e17b86ac8cf30a2c35b82fc8ceb0684094463d8e960bc230cc259050d185e2f586ac8c0714c435645cb8346172a300c4e30892443a2e8c30506c517362a383568b97099486145c787c202322e2c53108e5170e14c865285c702d405982e28b8308e435645b38e7a09ea2d4c30f06a5169e01683548b4b07040ec45a3861e00da2cbc4210b2b0c3c1014593808242e22c8d0cd082d15761a085ef21de167a2a9c30f06a9099e36982668a8f0c541898652801701d4005451380f2481a288c409244d143e29c88be8a1b0e6c869406780a2019a285c68d0ba1141e34685cc8a0b1a3c28845038d1e1432280c6570b29054603b8150811701d4045436380ae0d8a1b5c05706d5023603a808c88c3196423044658cb21192231c65908c5117e32c845e878f01ec1e344ff8caa19d2242c68f0a25120e347850e88bb1a3c84442c58d220b12161c6910585111632a86788873196422e4435a10241fa212c6570b2d105e32b85908823195c2c943db8fc21f4a1eac7e10f650f4e3f0878a87a31f843b143cf8fc21ea2141c7f105050f2e3f8876c878b1fc4395400f8fb2003a1e1c7d90de50f063f49246849f1fa412743bf8ea21d3a1dec7510e890ee63a8872e870b1d4439043838ea21c2a1c0c7510df90dfe3d187a086fb1e8c3c643738f461e0a1b4c7a30ee50d9e3d1876686cb1e8c38443618f9a1ef2198c7cd0f690c2e3e6877085db1f343b242eb8f9a1eaa12dc7fb04b50b763fd87b685b71fec3d842d98e921f0a15fc7490ef10aee3df879884a71fac12942b98ff21a7a151c7f70d3d0a0e3f7869e84f71fb434f42778fea1a7a13ac7f30d3d099e3eb863c84bf1f5431e425b8f9e18f2007c6c3001d094e35f800e849f1aec00740a9830e02a2122c68f24090906334910c847b14cc88141c98cd60722115c08121d9084e04090dc814b01f405240a180fa02820f4c05d03d1083e04183ce841b020c1e941ed80ba07b20f5c05d03d5082e040820e8413020410442078102082a102c0810419080e02f837e8253016c094412f80b604ba04fc07d013d027603e809c814701f4051412d80b604b2095c05b025501b602c806c82b701fc0ad415f80fe057a100c05f070107fe02f838283f7017c1be401b876e006a0f7c1910479079e00291b483cb19a488441e3862e432a0f0c041215d06ee0028d348373001469841b7800a34ba0dac0051a59064e0028d2a831f0014694415d800a349a0aac0051a41052e0028d1e8263001468c40f1800a345a06cc0051a25035e0028d1a819f001469240ad80b62102054c07701de05940a840a78f9a1cb2047c6b50c59021e35c908c80e713ac037c66b0d0100de02f83848037001c910920900e6006c03780072282095c1738b1900e200f40d19123223a01b450d8037010e330c0ef8da51b5d021e323863f0b6d01be039806f0d81006e03986c1000e095c17381a322821a940bf801b010e023c4d04087800e0b9c0d180a6803700142a9801a80e7001c8a0807100e600f4891911d00da021c01bc03d000e095c17380c701720b7c88e86a50d460c3430783a7050200da043cda903fd01ce00391411b1a1a94003817f00de450412b82e700e2031c16f8dbd0b9207fc3078281011e250c0fe891c80df001c12b82e7034645040534069999648ec5c2401b800a1b04352817f1a26059c4d04007800e01a400d807080d3001c039801b810e01bc02c86a500d246bc059801a810f03d48b182e080e744bc00291cc80e30014691406f807e01fc3528d7c806f0fdc050401b83064512006c05300aa35b2003cd9d006e37f4003920d1b7e455c0aa800d1c1a17240028d2500ba0364038400d801a061c6e980dd241a096c00d8dfb00ae02b437687bf0f321ba43f58769061236fc68586a10d4a1a2c700830b084615c470385090ac607941e08b6b0a8a170c2e583db056e0afc17540378d42055417f8007241a00dc6ec8dc505de49ba035c1bd03b100de00381550d420bfc01b920d00d602a415e808700e6017403486a50d4202cc05b85590aaa15d4273806e81531a843518629037636ea039c07302960af46ef82ef01e1021e35286a3007e00f48c480431a6e0ffc4a1894907762502035c0070036098c0aa86a105fe00dc0c8920d04b6455c02e830b016e108c0438073015200f406b86e90dd61fac3ec86ff0e4a1d6c93887cb241a)))) (q (q (ReplayFast.packedGroup 6 0x21762c0859e8e97167c027874a90af17e42be850686930cdc1a4802e90a71794166826b044d213e02480a4905b406474d838d203d20ae33587ee90531ebc1c281f28fd702ec01281e904321fac1c1882910ce20b442588ee905308643f58383109e20a405e80bb105618342fc9032909f08643f58383017a02ec0418081109e3f8c812860d11da1724819484f817608643f58383017a183405d802503d2212c42790328f930f3c3e4484f8bf2218a425c1df1f9d208633487ee8433086444548018f0e122a10cc21910961f5c410838311b20534448808100fe3eea3fcc52702121fe210cc80104322402407c10508bd20061c186b31002203c34148418af2195c84c480f8cd6231a342c4eb0d092006400880e902b205476f83d91db520561ee83df1f4d204e12383c0901f21bc23d83830f9602f405d80b905ce155c40748118cd21a0a407c08100fe3f0c80782bd024a3e02400c8e30a7623623f7c6b30d051ede14583008b67194415043bd89d21a1210cc86f0f9621f41c1884b0f6e1fbc2d98821100208643b288c88433195405d807d0102009403f851d029a0a4c16486911f763ba47b9821905720ef416182a503d23ee2400c84b0f6e0e0c3f7882105260b2432a86910ba61a9c46c851d029a0ae41de82c30fff0b4c17e45b390961edc1c187ef104223e445d81fd0bb60a4c164807d0046004c04085270b663be40b4811d1e911fbe34f87d7010602043f78535114a232446d81fd07763f7212fc25f0fe30dcc21c47ef8fae22cc42f866100fa01fc0c081050cee23223f4c5e90d591ede42581a70f6e1fa416486550d221a7c407851721421f7414185db10251fa63db88210fd2147c28b88b08fd3156c16486910fde133c3f447ef90f6176c45a47e985921954348808300fa420c3ee82830ba6179c43987cd8a6a0ff23dbc2c90caa1a443e687ff0d3e215c28f82a306e6147c03e807f02f60414420885c87071f2c157890107062004425886f0fe21fa405d802503d20bcc0e988770cc20a7c27f87dd0f4e1edc40885dd0fc2204a3f4c0bb004a07a43f588670fd60bcc14f807d00fe05ec40a87b78fd21edc15e87ee8fe301f4040823b0ba61aac2f985f10fe120d627684708fe31a4432a87f1106a18c4330885310c21ffc20882cb0a52433241ac69109fe1f743d3884f0fc2229c41a8810909f1a4440988a9106b0b2c45f48238af6198484b4801855e2404427866110021f7427f4801870620d414f87cb055e240442788771002198405d807d0102009403f87a703d2208c27f87e30e3e21fc11d826905e607cc3db87ef054a059440147eb80fa020414087ea90ff174c2f888830fc221fa43bc29f0fef01f403f817a87070e0c445469f80fa01fc34f47d780fa01fc87b47178a5613843954383855e240438b88cf10ee1f2c15789010e2e02ec01281e903fa2334179851505921a4432a886310261f5c3f781050fee14c445485e701120ae41c181748fdf01f403f87ef0f6d233643b86a9017602e444048bf8a52228243bc7cb055e240438b8877117e2334467c29f0fd22082466c1fd0fad22fe45f81fd1026069c46d48cb8d5a17a40ec48bf810201fc7b8808100fe0a7c0998f3a9147020c03e83fc914319548fe4877855e240438b887710421fa4448c1fd11f1220617382fe8fd31fa40b387e900fa02040b28ec490fb02ec05c808310f30b9c00348778d721fdc05e80b90aea15c427085588faf1f5c409471780fa01fc87b871710ee14d43f8471785921a4403e807f0bce21e443e853310f605ec34881050e2e217c46486610ced21f643c85e705921a4432a807d00fe0604082811910f61c5c42f870989ae1c2413a47178caa133c151827506e61c5a43dc65510ae22cc8fb90a090f301f403f85150a4a14840c08119116521de16486910caa01f403f8853114a42843ef887304ea145428f818102322282439c5db115121361dd850290831344413c44108bd200e79381671d811fee33390fc8ff310fc25f845e8fef008c009811c8feb07f41dd8fe51efe0a947e347f38776142a3f8c07d00fe0a7c0c047ef8fde0a94793816b1dad1fbe03e807f1e7205ac77147ed84ee1b3c30e45b38d22020403f82c51b0e16ca3f5c5ed04751fa603e808100fe3b940b58f3a8fab1f5443747d9847602ec3ec47e18af610423ecc0af05191b4e15586d309fd1f5e0a688cc8f6f01f403f87b58f6a1eda3e7c6610f9d1f5616a88968fa708d414547cf855619cc369c6d30fcd1f362ed88628da31b4422f46858cd61a123e5c023017204a23e1c0bb015e0a2a3e0c6cf04ed1c6e38d82748f7f1d2421c47bd8caa19cc3ee87a7050618d420847b79e7a05ac77547b582ca059c763425584aa4baa3d9c0490141157e50689f9065227aa1e3c40d06120dac2af83c68f6314b41f686ac8f5710943d4d09509fd1e8e22784a50636194a3c1c05b0f051e8629784e1089243fa3cec57b082d1e6e02785cc8f330f741ec8ec88f1b187c3c5c6cf0fc51e0e02f84ac8dc7085404586e324011dfe12b82868ef3095c1724777810209740654773809e00ba0ccc19901f604aa0ffc495083e07fa3abc4190ead08de11b828f81ca0282144c28f016a0a223b8c5350136060a3b6c42309651dae2bc84108ed310fc25c845e8ecf14ac35647658a561bda3b1c52b08e1) (ReplayFast.packedGroup 6 0x30f26ebcc470a3632fa6eac4d91b9210426e9c6550dfd373e19184769b9b0c8c3d44dc9a12a19ca6e3c04d06a9370e3308b809b8317a442e4dbf8cda194a61fcc3f0a42148c4be495392a62e6c294895a92a7148429189529b7b14a44854c3f987e14a44d34dbb9b76311c29489ac9b77148429189829b73334c2908c509b1b17a46c64db798e6146c6164d3d8bda34f2637cc6f0a2e14744c44c6f98de148c4c347a98bae1ea43ce4db38bca0a0a6d8c79d0fe31fc43d6499d8a4e26726d7c535221536b6197832d17c536ae6c38c34933b146428f899c9b5314642928c3c9b4f013c1ab4da588821efa6d1c32f0e8136860ed85ba9b3f291c0928a9c9b3b10743114d7d9afa1eb26cdc52504ed366614386269b2f0b6c3ed4d95a42218b26c9d2190c591efe32c87be9b2313cc8844d8f808e0292445c20f063b0c744454d8d8d5e188a6c4c5d71b11361e06480b71b0d362e6c585e50bc62a0a6c5caad0bce312a6c4c5db0bb229fa6c3c2871af125ee04482a306d20fa24bcc97b1b0e25e429089889b0f148c2948c2492f7149428f852712f53616023809e9b0717642eb8c3e9b0317642eb8c4e9aff17642eb897c9afb0dcc2324d7b9e8a059c76a4d79883a18a26bbc5e310ed1d263a484649ae719b42da4d71875a010c1d94d6d8d1a15ec2eb86cc90f71a342bd85d710f516fe33685be9ad7069c4ae479f8f3e19ca389c531069a1c4a6b4c8c9113d359e06381289a37197c68d4d65805200ac10580c90ea9215e06280c710ad1c8e3c887229ac717746ad431f863e1d526b0c4631abf0dcc3d64857841600b43aa46fd8cba1bf442b4d5d868221726adc2830fba11126acc5811aa5355e3dc87c70c39354e33485b49a9f130c26c8bea9a9b11443294d4b8e821f726a2c1090ced350e35a85708f7717e464443db87b61eec2854d4189e615aa1a1c343080134f6140822a9a771f7433948059192201269cc4cd099e12e45fe4d1b89861bfa000c2430001345e2eb8d1a962f197c68b4acf959e2c5a433c5d710cd171e06a85c68dd300e43744d378bd618b2288c0df0a21143e08f850e906b14ac41a4b7180722dc2477c53511dd22fe35b88be9a6b175c3ce48578baa215a3b4c51f0ed134ce35890b29a5f01dc03d8d9521b2364c03c8d89241a36149658d9f0c8e18fc697419b82be00ac8a280c70eaa066c0034879818202fc01080c30eaa21e2698c655214134160ce8d04877b1ac41de423187e208c469880a1002e006410480c9041d34c605a80b7041200b41074d2f8b5616fc47946f3883e12543794d2d885e159a695c4ed0ad5227627984ef113a0cbc44d4d2989c611c23b5c5e50ed5349e2f28d2583ea1dac38ec7a70e39348e0de81ec8dfb1bf43394d218c421e2c2224d1f8346155268ed025206617247f14d1b865e1e7268ccd191a36177c2ee8c4a9a37346467385e318ad34662ea85d90bae313268bc4bd087e12325dec52b08e52b361c88bbc942b30542fc8c1a8a1b285475b850d1d7128565668a149a2739d40998e609a230cbc19689e89a1f30541948c549a1b177421287c90c3d1b7607186dc9a1706fc0ec4d0980ca28da683c589005d08ae35b8628838b07141154d0582020b82681c0fb21ad340614385ed0519182e29786b51595182630480c90c153326024809c998712fc26284cb18f932f62f1841690ef19742bc887709fd0f9629083e49703178c84b48cd8a6a060a464c8cd1702232265dc53108ed32e628c84410871233609988cc96ff2dfc9094bcf82d605947794bbda0a60e5c82e4b81827e23325b8c16b16e12dfe03c81b304a52dc6068808c96df13f427d8b6d8a62112423b4b6b8cda16ea5a9d09f0a6a11da5a0c7e308892336466829f1eca2d0402c83911cc11b2636484369683017c7b0829f11992cee0fe82c09657017c02d864d0c8212d250ec53b118923368148a1d0722233250ec05f2036016402f8a1d1d212c6632f8672962f414c1cc905e959f0e341c99058959b0e4c1c8906a959717b43564ac98036064a525ceb307be3932413c519104d287602f8a1b8722407250ad05d0736417a506c67304b61f6a4e9c57b0bae10424d8c64d0c8212c24b0c579082d16f61c690568b7316f432085b892b314c4395494382d6059477749418b36170a39ac4490a621cd2477c5f301361002476c5332499238e46d8e3f02ce394a46dc16b02ca3902467c1df1ee9233602c8e989193016c02c8e74918f17a42cf48c18bca109245fc281060122c602d805911611b5636a914706c51bae375808c91770e4475d48b5887e10e242cce65026e3952412c8c110b2077c41248b39d2a04ec73348b1914e395c02d8059115304cc73348a7827204fc79548a5818602fc2aa489180b6016443fce730266397a394c139027e3cc2382c05f00b601647c881391d211c0e02f805d0dc716042dd46e1807a21fa289c04322690af68688202847f10841014151816e02d430940098622083a001c1c703d1000615e8215000605440008009047d000e38287030e521b842898003011508fe11f86e291170c7c329462b809a0d541ac846f0765189e31386a70c5521fe071806c90fb107418f820e90f709dc1b0850690ef1f743d3841690e700fc88b4867865a1e72431c52f0ae12186196874088b318e422c841690bf05fc0be80450141)) (q (ReplayFast.packedGroup 6 0x1a848b686530cb62b1433987dd07962aac55f8a8915420eec1f2517180520b82830c5e920c208448b886b5231718b46ca920aa313043c1505171a0c2084403e8049039e462407282870142030419d916d22e200ba8c4d061042201248c484fd0dc2189c0a880a1067608fc2868d4f04222fdc71a8c1b182a3024610851f0d1a176c32e8dd2a3130d2c3d9918181ca45fe0a88626a2fb0b545c25179861e45b28bac9cf13b60b544f34e0f89ba383a5a5c4d916953d2679e8f4881ff03fc329506d99fa07f45c45061809201f40e9917501ca0284143833b018245ca45dd061117641b28bbc48f092e07028bac1d30c4e012403e883d02a2028419d9173a14645b48b8c10f1f0145be087802ea2db0a5414b802e8dff195470a86fe8927127c2498652a26344c4266516b95562a8429d8a9ca2d33fe475381f11fa1444e8898006a2cb18cc21c43e58a4245941f25167988e0eec65f516587d210a42ec8c1a943b237c50e88d6a2bb3a647f981f11f9d456e74c81391f314566299907d005e044423947278a5e1c9a6a7c4cd09ae353a266cc21192a13346705157a2ae3e7a177d00d05de3fc28abc1351d452fae2688bea8f9b026c3e651538a5e1d1a07bc0f701f2194a36cc5350db1454659a82d5170d335651281df19a9452e2ef8dd2a293077c0fa51478a5e1bda8a0c4d518092e965d284d522812e965d284c9171936de6d48db698c7135c6315141897e2e3a89ec047014144ee29784b70d7215d289ac41f0765449626b912498c7132c63143c987924302376c3fd07931bb41e490c8a263135c26f8a6ea25b135c26f8bf2a25715ec84b512989be449e26b8bf6a24b132c63451238cda16da88fd123223d2fee89284d5097e2fea892cc6909922fca890d1212247135425f8bfea2432fdc2648c6ca23f31ac2648bf48ceb12c433a84aa9ae30ecc6b890b8a21f198459a510d8a5e0cfc887844b21a61a9c1fb90c90ad920f6464883ca2170c3c10051098af6141a881c1251f293f962738fe4a1ff1a3464750fd8a7243c621f90f0a1ef0c8c43b50ed98da197c5a050a1865e4282037c6b109d201ba873c5390ad943767b98cb8a1a714bc2ba480f89e61cba241c519087e199c0928483091605243c4817d0efa203a865c2af05f9430e33490b2a17714bc8574db1865a36c2859c6b109e61a02857c6b109e615d2855c0b70ab142861968be6a13f14cc239509b8996327a68dc6551a35359e71e8d66a1331adc87a8300a12b19342258df6a11719b43298d078b0e341a844c5eb067e0fda840c33908ed41fe224872b08ee138c821c04f06aa409601681d88e2b0afc38a4b418af6175c84b441196821042400c8010fb5407e2eb8f90a03734d41dd87a50f1e141280cc4e30e553f961ba83ac9fbb17ac2004fc784da07e27e1d15108653ee66af8cb896830bac5a047e18fc211127d3c5e50bae2a3a7c8c6730fc31f743d387e09f030ac415044838cce120a7bfc6671945120e09284829bc3357c68b44839bc2120a7b9cd5f1a693dc603281f89e9332fc28c8c7e9e8b0a7c0c14f3d8a3e145c6394f3b89ca1caa798c5351de53cae1968c2c9e4f19ac27591089df313ac3434ce799ce17542ed85d7155d3bce2f5874e8f3b1a34866879c8e3b1c740fc47c98f921882777c1df1fa92aee1388aba9dd715f433285f90b5b077c2d64de19bc2122a18ec41d063a1d52774c3bb07c50e8e3d683670745362e2a383549b1336246c54edf8c5a00c41d84d6d8cae35b276dc32f1972357c2124ed7865e36c276ac4af0962107c2aa4ec988560f8a763c26300052fae26d84c517d52fe626a84bf17f134862188d209d8b09c46904ec181fe04b2759c27114b1399e6f0907a9c7f137471b47238a2e1c8c2814e3d883630d271dc26d0c3d38e68418b249c6f10bc1368d209c6b2e641668a769c671acc15786898d061a2433584f49c63111c29d90f29b4b0d242cf47c5864e369216dc2db0f8938be0de85ba9c5b1a9c1804e2b8d1a33f2713c41b041d38962c08d729c4705240be4e218cda38823a9c26303d10cce1ba83b2849f093c3a983329ae70dd46b94e2186ea16ea70fd0e70ce529e653c85e70bb22a3a53ccc290bb629e270ec4412115386e00b802d06a537b63468dec94fb386c2ec85db14f9386e62185e71549385e86c84aa9a9f31fc26c8bf69a73137463f44c784d60bc2260c4c71a72353c26044d3a0d6158c83844c7898e134c70b44c798ca31f42638bee89a712f42698bf89c3307ec2dc42458a2e091270bcc0709763282260cc6b09822fd270ac6610cba2cb2709c4291c010916122853b0e45383e26584df17f115862b0856520853836820856320911b0e03f86c29c17032405b828a9acf436461a8d670969381e1a580089c0b38142ec85db1511381655f85e718b537966f285db0baa2b0a700c53b0e4641ea62bcc570bb2176c2ea8a84957b2af42ec85db150d2af655e85e718b137f62f4874e8b0b16142c082bc9bf7112427284709bef16ec2db8df5884207ea6aec5ef1ab937c60a484849bdb1a3c6654deba3960ec26f2ccfb0bc22afa62bcde518ae179c55d4de9862208326f2c5df0bc22a0a6f0c3d30f25339e67385e10bba2ab26efc6611661339e67385e515750116022809c9bbb111c2814ddb8a762c4a6ecc0e50139375e6eb85170a42) (q (ReplayFast.packedGroup 6 0x1ae4295857509c235547a0c6610cbe2c4a6aac5d30d7214ac2ba84b71ba5354600a91a49a2b34546aa813903323542729cf3f1e820e4472942c385260b0a794c1a1025d395679485c71ca9469e35c852b008615d42769116a34b00ac1aa4e0d8d6215d22b0c5611c19458e0799163025146868b08041016a42e28cfc0c502511066097812d01660054036431788320c5c01b519d835a069c4ab519ba3322f1c0d38966a33306b40d289ac9c4f0c44713405380a60154156519781e604b28cac26325d5464e0cf812ea323135c8844ef98cd63be2232c527021211923dec5dd0cae1ef4318862f0d99463e54984d115512a2e26e84d71515462e29884009a7b17dc69e518988a212c28c0c2cb050545ce14086b705fd44ce32a8529059e356a6abcd570a0d385e8648e1699d316ac80e4c5999d2178c62c51318bd617cc14441c7838e07b2206c037005a07b2184c40d06120d8a794c13f02723ca23b0c77d0ec13cd61a285f110b9224602d8891027e04e479a512d9f2e04e474b4d2d8a4234b2891c2930551444e1a288c6a19b433465e478b8f1613fa884c5271ba5437e02d8f368da31b4433950c185260b5415450af8fba1df445a50898bd241861a2885ca057068c1734d418a5a350236cc09b0db13a0e29690ae9ccb175c8844e5d8a624222637c6b910c526764ce8c6e8dd31abc69b43fb81a21ba21fcc3fb0d560fe272bc041220d36ce32b8db29b57146c13a4d93809a438408e4d87807e01b268dc297054133e66c98622984b309467c85df18b130962ea85d918b92b3e06280c70c1d20f603f807d02fd0ffe03e808307fd1dfe5678eb88e0712c418f84ae8ddb0b5417846c381c60282069c583067a167a000c0d30001171e09f81331cc9118e22084628127074c04944cd8a42346a0c2d06117ad05e624d86bc81b3075c41e4093830a361c25b80d91b82013c04981cf023211cc36186430e0641f2049c0d9030a024c6128dc10bd239c439340d9a056361c25b8185012617a406c8c250d6a1bb42b540d99b0e05e404985e91cae133435a872703ae36ac88b800701b21dfc2e381549caf361c0bc80930bd2309435a8727000a075c6d5912d222e444c003819301b206fc0dd877f0b92171c7414c259a9e361a454c4dd1849087e0fe821e914f229c4548e569b0f17a472e86b502f2024c86f90b521820cec6c38754a1bf17a472e86b502f2024c3938dab000e0b8c3bf8153212705542e380d89cbb3974815c1850232024c0c15023889a428a7f0c33d089611da6a6c66d1a99397672e829f1f9b13f48164e5d812606140c14e19810639723fac0af01760a1a396d1231c311b2606486c8848f010c88b4185830a1aa41ad41f984d607e20c2c5350a5e14cc28a86a902f2024c7f08ded030a13f48f48fc103ae48240f0877f0bd21854806818b1f9a37042c090e106a60c3c396874b05c21fd42a782469f9b17a47e64fe182f23f0429985350d52024c2f4829f02f60b848708dc11f9b18643114fc1818a44ca789c2c714ad1dfe171877e8c33054430c4b4ba08a158c8274843809e167a364c0b7050d05e604986b702f214bc3644179812605e435b85330d91171e86f8843042a052a01dc03b0b8d05e604981790d6e1b220dfc1bf04091b260bf8183237e48d2109c5e90d6e18b20c2d131099a135c109818482f3074c6a7817884270b2432a8269225a29e40fe9092830b2d2c5ae41798126075c35b911722e60bf4180827d230205e429a81cf042613f430a911b05ce031c0c281a3186a091e74a8fc11f9a3c4c8118fe12056409c06f805100ee091c207856307ba1b228c0d1cf02f545ce27e829f02f6429e897822a9ce321e40bf818300fe455c07a91bf009a001c72ec311005d2d2e2678b4a845739c472e81391e65024e2f4807d01261adc8c091730e4e21e443190a709f215342a590f505fe472411551818bd214cc08c86ad0c9211dc0eb834b03a64b3c050517381261b840e980470d6e17a48b986ad09fa06dc03886b70bd21ab414f814101e145ce35b853522e3028405a80b301ca2202738c133027e39c212ec25d0415455e016802905c22a5c06390ab8eaa001a263c2cd098d381e14f80709b3302cc85541eb84c207aa2d8c2650c250c7e20f8202863b3ae4177c1391f65024e0e98e07012614d402385b105de01f42f48d6922da167c320864707ee0c7c18e80c91b3141b68368ac4a0c32e2416a8b369c0f011c0e982ef1b8246040504d7985c205f23d9c6551ab516c617785e90b06167a260c5db14610f966bc8c3485df17a417786b503a6462a177c04900fa0f9410885b1231235a403e804905de45ca189d1571ead0bbe2d883e5042241842f486e100560c3c19d83130a1a1ecc05980e505c618b435487f509820b840be829f05de2e623fac66d0ce916c61f2821120c216042f4804900fa12dc27e853306960cf423784670f6602c405a80b3016e039417186270c5a1a841038e0702fa45c4017916d01f6194c32d85b1231e2cdc5c48cfd18c21fd4667518f8caa19cc3ee8ded042238146eb8283231b0b241668b46a3130d2c19e87b30162073c8ac483da14645b48c443e587ca074c41e807d0dc24634851810f009245b47c0518d861e143453b43e5a0c216042f48049064601f404284b709fa0d2c19e846703a61ecc05880e50c5a) (ReplayFast.packedGroup 6 0x37b429880d103ee175c70281d318a107de2958531188e12dc0fb8c510af60b746ea41f78a6214540fb8dd305bb198457d41f78a620b440e98a8881a337b423584b7034e176429585150d521aac068842b19be07dc669857b065234543d287ad05ba0da428383e90bee02243148aab050244cc5e341f78a5603442158cdf0bb2370466b81f70cba14541688dd281a31764295851501a20f8c1f383290112334c0fbc1d3155503463b787df1c71022e6f689b90a56384c4df8531130626941dd89ad011625dc27186f91335022e70989bf0caa14ac2988983134a0eec2ec881b103e26b428a84b70852380448885670a7e14f403284451ab61f743f183cb0f721c7c17683e307ce0e84192832b01a206b40fb836b0eb2468c842808a83ef1bf42be85070a1617fc2d5821704f207da709c531130626941dd852b135a145425b84f109ca25dc709899aa10b14c44c1852b134a0eec28a8911070e26944d69085137e139490b854f1336019429d8ebaa10b26b421484b70caa42146ad87dd0fc60f2c38f83e704363dc290dc26f04d628d22e1c5c30d05472e8b690ab0ca541ee31f91ca840b00b410246f98986197c83d86f90f2548662678dd2a42f010488b52118d220b2c6e9520f885e187273fc5eb0d6a423273ece7f0ac639f20f9c71f03e5483635b85ed050218b2905c32f1979481e1a68cbaa40b18d484b52018d521002199c4e7066547fe1ba86e2a3fb198458d51fb80ca3a628f8c3110ea91c8e29387228f3f149c4b7472382121c6a2b3c5170e46159c319879e99872b04554842f150d31ae6618c6b09ae13746324c6b9986328466184d118d547b666985dd19bd479e0ce82e09d971124765497b85a2179c4bd4d55867e35528f2c34508ea193446351e38c82190c39051df864610928eec4fb08e5476621f832f0a4a10e28ebc2cd1b65474e017907d067239aa8e8c6a90d4e0fda3e6c5f30f9947363548182a39717cc37b40678722019a153c2a71461463e02190b8a15b1ad485650a9831a42a28a2c421006d03fe07e80fea1531024854472f8d6a18b4355872e8ee7016407380ca8783062c12183c08c23151c3b9460f8846183a06dc0b5016e1842033c0db00cd024604881829ec7012c08e4c7589ae137463a4f5f979a2e0c16a8b2c9e172ca45e482d516f9124624d84910ca53b3e5358a4705aa295a766d08316510fae1f5868a95172a2c8c747998f323d7a727ce4f1ec60f7c7674e4f87c20f6476646f39e161bcc7274f8d833a45127bed1c91a263df40f88f8c9217242c0d681a7120d242e4f081a5121547267a68e6103e23d1a7c6c1331f193df60998f7c92db47244c284d512d9472626484bf12d5236e0a188daa38f2c1c5b182d5175d47165b48b1305aa2eea4afcb9f0112257a8e1cb99059e0b1c49f51bd859a0b3c48c4f1b87220e24756474b8e960d426dfc3bb01123c6a111c4491b7d029e0538222897b10fc25e845ea1f317bc8de4ee588822f3e084845e8583420c87c82c09107004c01281d88107020c03e808100fe022477f8ee50776053444147678d6a1d9a0b3cbcf02cd4706276872ea37b14c41a583fea3770d1469447318a5613b439851b989da2ef28dbc08300fa0d041fc51b58bd6188a8d8c2af104121ee32b887aa35f17cc84e45b58c8a193c2da494382723e3a3d8c9430f6134066808622a35b11bc1ab475f89e21d7a8d5c5ef0b3d1d3e2f6874ea34f1a342ec8529050537266e48d34a34b26942918cbea32b039404f51238d1a17546e950c185a2148c14150ad8d56188a834c5dd0c3d406e01883008f5717743d54309880e42b418446eb81aa0c241ee86ea986317742ef8c308f3b175c3ce4fd383fa0b122d6c6650b5918968ca82550c493d867e78f99054a40427a1c2711e7f0b5479cc691058e1d32797c2610005087e164821e9dc71d0469d45a7802e169a0f4c02d03d13b4621586209d9714c41a584708f931f242124bcb83be448a548ca65179607f459f49c5938a09c454846c38ac606ba0adc52f02b500f601e86c29d8742ac18880069cef1c5c29584e1009a11c2426c447109939b633084fe8dcb108c3724e6b8a6611da694c4491a512d3e0b581651dc52d260fe8b4907762d3a731c18b01be4aaa713c66503be43026aac53108f134561948cbc96e31964293828291673f4c82d85ab20d11ec63d88eca8f171e2c76141679da2059c7a147b182ce3cfa3c5c1671e711c3e3c586208de707c477b46e584ca183a2e3c8b3028a04e47ca44378a5615d20b8c02706a903c628d901a811b023435c852b08de15d2046c6b90a5615d40b891a701e204cc68a87171aaa1bcc79480d1010a1ae4174855b1cde04c473588a7080e02340c581871cd2398c179807f01d2171c3878e6d07ba2dc437282bf086610dc464861b0b9639da387c7b11c4d023601c80d1035e1c3c8d1808d07ae0f747138e6c9aab1ae429585709a2b04fc0b8c71701e21ae4295857509da34546aa86b90ae215d43798f2902e1394e7b283911ec135568d38e609a2b02143738976862b0c541aa41738bc2177453840f18d7214ac2ba84ed09de03c461091a70d7214ac2ba85710de611bc270816702d6394c0cc8e6102e304e439483911e5d03c68d3816b0d7214ac2ba846f01e21ab435c852b0aea11bc270816b02e205cc0b391a71a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c73d50ab8bc615e4866504980be01641d942e580b2016c44980c1017e4124172893ca09321ac16a8886a07f04642d98e6a9a5714ac6954fff8a5615aa30ec5d50bf218727f7ccc91f3d3b1e29591c0959b0b2416589268b7b2b3475b85bd20b916d632786450c9619442dd8ec70b691b5e02786d69e370b241658918959b2b3478d8eb0925728e4168892a8eb70d1427886810d4e1aa43ad461f8c4a077c74042db9dd60b6c30f44278bf6109c30e4fdf8a6611e27e5c6410c8613c43904fad81ee11a47554e659d6a04e47d647519a6a1d447324fbf82723a62229c52b08a50ee61dc821e9f57416482f838920d53bc603a807b1de13d46561826b17a93bf66cc856c958309ac1388ac09dbb01e403a807b1dfd36f6138826f120533a6276852b08f1105683e8476860b0c1420a4481811611da23fc48108fe3ffa664ccc9090e11fc81e4cc9a07e1204824441580ae10548c24c4984761a9c2ba43d1902a0f4476e83e11f551bae01c816b0dd5279651989c904de2792377c4230ab10fce1f986ee8dbf14846de46db97c2309c1968c488cf342ac4a743fb8a762ffa0d9d0cb217d05a61d090168087010c1ac40efa06633a47e7400f992a134467040019ea23bf487186db1f7e03bc03b82a10f960a5c0008fef11ee48248f48f111fbe3f2c0d98055001e04a4071c0c50166067c33c8fc0801f00e402d821103a245b4181800f0dbe0fea000c2a1052e438c00090d72015000615082971ea23bf487186db1f7e33240718f1102d200047ef919f040d3326150829721c63d440e88129016642e466440e39dfa011c071809ca1c7438c7a84efd9ea23bf4871c1331f253bf677e814f1f3b44bc0bd4efd99923d42071cf5101c6332609f8e92989f01e403a8efc956314941978d7d24152a1e23e847f1f39106e0ce841b05c200ac3aa45b78c8a193c2db476187fa33241fb44bb8976313c2f38ab0897717942f18a86873b12ec87187610739441e2f1884086c3195c2ee83608f3b195c3ce510589ca3b2a310c42f0c4105c600981709cb3396409e8f2c9ca304ec72850cb863e26c26d2c1cd1b4942ae855896680170f74005440588921d8a005c405001542ae16a893a9153135c45450938bae316a7a7cf4f02663e3a848c951035a25c2842c5310c2d42063338b3697f3178c5fc4ee58a323b92045c5330115087e2ed821e909b146c426419189da4432000c19100012dfe35c8b7ea0f714b483d5023845a44127d2c531210139de8a690928ebf14c43af4d418d623502714c4491ced0c36211830d21b2006c7144f9b85c203d40cd86a510f201fc01590ab0306095c8c34483897e120a7c8c65d2295395e02c8e5684bf196412f4db18bae36c276bc5d71dad38de2f38e369db7178c76d4e3f8bc238fa7bad129223d35262968d488b0b160c2c24ee3861e0c6423b4eab8096441a754c04906220fbc1aa4e9b8bde0d041fb4e7b8a420cbc2678ee29a97352c2224e398cd613943404e138bda1b02708c2d50ff52f2e3328bca9c031adc142835a9bab10a41d14d158a6634a21d1cd1506520e8a6d1c6691ab21b8c6adc26322c112f621f865f099e147c33987dd0fb61df43c384bd0266122a688c3b50b460eca683c5df241d1fee14987fa8e37196438d4c658d72434a400c8010ce51e363c684fe97f314946d147238cb21c8a5f7c125097e3cca255c3750cda11242554beb82121b425bfc52f0add09d616885e104e92c66265910294ab1ad4296857093df0c8c6e0494399ee33fc2fc8cfc927b250c74749159f3604e474d48dd85a202242949091044d206e32b865917e11e561a088c68f27135c636476f97d62fe45f784c918c91d2602691ac896312c407986748dfb049415646f984ae0a2c05986f08dab3dd409c8e7a8cc70b7c7f6462984e23fca2ffc44b204516c634882930fa116be2618b188acf12e48ec455f984230242618bfe8a8712640cc454184ca40aa29fc01f0022076229ec4230b61142e24c8f288a0f1acc86544898912245c163891489130b34164893c890b0b441678a60885b0b441658a54880f106c8f843e980be45e21f3c6590e910f8e75583dd1d510f4640a8fa487430e841e889fe87ab1af40fd43d3802e00a408e43d18abe0e8419389ee879f04540878d06879701342e643a19a22157a1b0c69123010cae3aa83f883ef0b545cc406780ce101c36a41218096011c0c040d18bc61764675408b81a2022c295832b0242022c29584e503ed0bb615086450d0507de0d38ca28243022c298852b03ee14ac068808b02420bb4195c1a719c10bb627881a718110486176808b0a56145425b83cb02423842192c297025904861dd8447079e14ec2a1854119ae0484242814d16f1092e35e82008243198c1af857d11c223742ec87930f2a0f441e983d506c21234283850b0242092c5138065073e0e842d78325065610b45bf43cf888e21343c983d30912069c66b43cb85da022c23585310a56145435585d910ba069c8b38cd306520f2c1f183e90856022466f8aab241a466a1e5c57b0ede0f3c68a42ed811614ac17640d1811614ac06882ed834e336a068c08b01a214ac29881a722cd03462958531011603440fb85d91bda145425b82ed1812138c651865f1ba614ac1688aab03a63e4466942ed834e022a16ec66115dd07de0d38c4681a3) (ReplayFast.packedGroup 6 0x25d426e8970916314742948bda915f146c4b448ad915a14a42918bdc915b25c42908968914b11dc44fc44d08960744449c1cb005d16fe6a88610855b0ab42df8bde9123060c0248236910f14cc0c143df87be221c1ee83d91e19221e80983e11e1d016602c8a4b07b20f8472543df9e2240841ef901490f3096417f48758a6611cc23c844b06aa01240c1486b85321b5a434d12f02f9216e08c86511f01215607280a2908f1dac13587af070a41e2008c0111f5910560088414905f00447554825802236922ffc0110bfd2076008908a879f00441e748178022472a308c0110c21203600891d28e17004438548078022386206cc01101b11ff600891588f7b00448b6479f802242621a4c01106911dde00887768b9700442e54783802243d23a8c01121891cee00890a28db3004485240cb8022032a017c011005d1b56008907c8da30044843463ba3b2357c4b045bf8bc617745f2412b983a2f9c09585bf180d18e68de895105a22962315c5e50bba29d22fbc5190a4a2f6a1b9c7ad06e61e5a2e8c525065e39ec31886330fe232f22dfc42f20a916b65fc8d3a8b1f0c8c477418181361b640c083b71be1155e2f285d714e5154628c879e8a8b135c39142e585ca274a281c5b10b1e32e225ec5191ac50f8e33088a086c71dac13582e587721eba16bc3bb0ea10ab62ef85e318190a1e3468c1a82b71374604412b97ea428460740ffa416357c8ec40c38bde42d205fc3390e7502c6008811522dd017635a862280b703fc095405987c6391a008c28700220abc464889f01620a1c00886b30d0a208402e805b00b2209436a40b190d604940088287104223c4417805d00b6233a02fc5230f79008631786370da1007e2f7808680230044417401d8d720c02008cd69003e00740ad88df098611ec008802100be13dc42d805b024a0d8c7ca405f91be14cc0d3880c804316bc3ed87870a76111c0d390f3097a1ff42998854803f007423d801102b6237c06180bf00b621a4262812511a2154429d8fb109ee11b4448401d91fa00440ad88df118a21ac3308d310fba1df43c8801d0a721e0c59584e31172235c26e8ee5197220741918535115a3b6c47381d3118e211c71f88fa803b137428a8e1f034e207429a8533115a22e446b844119720f642814011803a004400f805f00b20084058833f0c5622c2058c05b0022016400e815b018602fc6948557143a44b200fc28710f2007c00881d30161004600e805d00b200442e8401f8d6e1fa2008c28710f2017c02c8011003e1a2c44983b081833a5c2b18e92803b03040ad88df055a0b5c172801d00b601640998e6e803b0074008811d0ac62242172c13f05af0304156801d002204740ad88df00b20b5c72f85631cb50b5e00e8011023a04e486f42ad82b62292091c123032e1f3a060c86b055a030405f82e700b601747b042ad82b60b9427b84b711be017c02e82d7165623f443588b9055a17dc2df88f103be017402c8545027239f22a2c05d00b63dec2b18f76855b420c3ed87370fc60cc438f87dd0a3e1984595805f00ba0ab40ef8b6b11e10ab63be805f00b60ab42d688f10cda12d421e854508bd0ab631c863b08be04cc1564545827e07d216bc15b11be0b9425b853911fa0b5c435453f85ea1ab216bc6611172147c84187e506fe0a1c43c80c1017e016c02c82e7110e0b5c38c868b11f634b414f88ad1caa1dc4136884685af1a4414388790ba61a9c6e982ff0592211c14091af11f634b445642a98bd61c620eec29303ba0b5c15442e580b601642e3815b11be0d8c26e84d1116d056e172815b241a0a1a0adc05f00b2008400e80110a8a1454295852f0a5a412408e84b709ce15a4229853f07620c8c2cd815b116221e414c86530cb619cc3ee877d102e29e44034817997222d445e4807900e484443a415b90d2230c092815a8a8b0b9414386b910f2004400f88ca81630304058828b0a89202614f85c10dcd0b96172886a9007135c0848ab08fa71104391454580ba01648ae42e585ca14e482484b709ce13b447e866121061f6c3c388c521e222e21b1c05b00b21f4a172c363050e1ae42a2878310060b9446148038f06016c02c88c509961f4e14f822a8a8b0d8c25b84e709da1f4c84187dd0efa1514457828718de202477288bc8a8b049414f854521bd1f4e27388c3024a13b40adc8b7050e1ae405f80b100b600740088c6f0ae2205c08e815b0a5a042404f880286c7016c82484e70fa60d8c38288c28fa70a1c35c8879018202c42b483010fa61ab21b1c4b7210613b4273838700b60d8c382c1251f310d8e3ee877d00b622bc5bf8bef06c61c125f7c123031a3e5a5bfc05b00b2041445343638ab6016c02c912d08260d8a449c345046a0762241c5390905201621f8db084bf10fc12f4797897e22d2172c28716fe205c02d801d002234ac45b811d02122fba146c27120d10a1e02c80b1018220bc146828700ba17441724359a1d213bc3218bbc851b224c0d688df034a0a342f6887900be016401080110ece1c9c73f88050762074c1ac428d905e0b9406080b100ba016414685d1853e47242a2c05b00b204cc230c13f1ce9110e0b586f286c7209c2a28797230617441b1844308c1438e050817aa19b04647ef4fa18cba17542fc878c9b571a3c6d54cc999923e82865c5f122a5121e2438f889cf7)) (q (ReplayFast.packedGroup 6 0xc2db48dd91ba0b341638a4e902f2f9440b8dd28f172d3c3c5432b86821e5469b88f70b060caa57fcbf115fd314e2ed8c529bd7193c14a829706930d24463453d8a7a189a6e4c4d719092b8626b8c8894c72b84531895c9b6317ac3008531067e397420083171bd536ae4da8b7119112c0658f84cf1601205e540881692d3011c4b44da585a2295a6cec119207e35a61508d63868e0cd43de4d3b8cda0dd42718449096240625ffcba305aa2d6a57ecc510a4a3212578caf115e6149457e4af18a42147c5784ac781c60bf40d184b4889f113c33a4a3b964a133c58340b181621ef41504a39a31a3c4c535419f8346067c256492f925e0b341638a38925f2b1c1648a3a921324bc291852915e51b7e36f89fd0a462422593d0830fce0efc3ee8ded05e22ffc8eb8ece94832c9c51f85d714812c9e2ed85e5164d34ae0fe89c299e3176c6754c8399060a824c4c4d71311320e89b8f62973f38bc368492f925e14844994b57865e2e8a546cfa7151a176c6414af78d1a26e255ac66d23fd0f6e14983da9503179c2ec8ab4902f314c57b8a81173e0b045ab44058b0219b422484e10e2e38a420284b1067a0b7c1bd881697bb14cc08c8fe117ba11ca65eccbd14da17645394cbd8bb6179c5f14c7b8c0e189a63bc52312ed319e3ee8a71850e30244bb90c114ed155e2ab8a710bb6302a620c5f30c0530de6cc8570984f39dc17f497d933e146c4be4a6385a2298a5bbc51d186d294e5bb82c7059a294a5bbca6705922d0a567cacf05cd2c8666c8bc516422a9c1608b7694eb309c60b85db14e9309e2ea85e114e53036187850c92070b2c164890298031ad469b4bff979233ac5598b7d058307f41604bf18a322c525f7c475082a14ac27d4b498b362d2219dc33b23552fb607b811c97d7011c0258182956f2adc2ea85e1156929265248c410a4a31da5f2c68d19e52f7e26b84dd18f52f76226873a9413135c2658a08904b17c44124bdb818a02cc1454bd98d1a28c255bccf10bb62ada5bfc8af08ed2dae48882cf13cd2d368a286228dc70e9c8d086e292d3027447b917e923324642f389689693119c3294b3f9b0a08ea595ce95027e3d4a575c32b1b3a0fe2574c53b19ad06ce2c181b295cb132c26b8c6695c30b341678920909f213c01e83b49493147c2908c2691bb29941648b3e8f471e8c18f44898912237416582d114912b2e016801903b129e655c82c91705292e28f852513f9287632986a508e525c61a383b5007e11e24b7c2cf234d23f68d083b091f719342c388f1915e11ca473c3cf0541237e26584df169922be08d88ae91bb0b3c24448d78d6a46d2468ce2906aa1012465c4df17fd1e4e26587929193132c26e8ca28e131a4438448b18bce2372457c113005d1c8e21f87228e871a34675473d889e2072383c8b1115e25ba2fbc4d717d51416197842486cb056c61042dd86460b0e270840482eb0b446d9415b95de198415685f702b60a1c608897705ba23440ba8c090a46232c450417596aa0a4c16e89770d6e14ac1b284b705860b4c2658bff0e2e232420281050ad6301429c854b0a3a3b0c0ba87070f1e1cf428282c5159639fc53b8b4918350b0e25b82dd12ee2d5426582c317fd0d9660886611a761e9c4e98c1a85871c5c4648405020a0b0c60287430a3a0d940bac08d02e9140e220850291a32fdc26b897717ee198469d877d1dca30122fbc15b0bed233e35a88c49197175c60d48c9829a3012462c52d0ae917de4bb81a51731118600e87250de2068c637415b88c217dc0ad865516aa30445778c1b0cc215ec33987dd0b6210f4299811908ee0c8c6e44709859236ca230c461055a17dc5778b551822306c46282d322761c22462c4bd22e609a41728a768bef2bbc3308b5518222fdc14984d70caa0a1c60d857b0ce61f743e88441180911860fb8aef0bee118242dc11910b62ef22fbcb990bee21d60d68c088bef2d5438484cb0bed1c2614987cf024a17de3d08bfe88c32bbc5aa8c1117ee2e641638655050e306c2eb87090a323012156cc2102e72bbc3308173055a0a1c6088c1f12ee1774450851d180905ce5778173023214cc15685f708c212dc2398fdf10ea1cac443864907ea1bdc2af4461983e198460882870bba374c2308c090a2e3012230c1190a661e843738bff02fa1b84092819908c23cda2fbcaef02e60ab45aa81190a6607dc2fb84b70c57216c23945f78cc214cc33987dd0e7e388c16142ad855a0b7225ec6b905fd0ab60b9869f023214cc577866116aa304460f82c914ee229419187aa82e730840b9912715de198440d82ad182105ce0b982dd96aa0b2c4bb417398420b748938172855b0a1c60f8bf7180a19cc2ee851923ed05ce2fb86610ce605cc5fb881b050e307c25e8c0482e71f743c8877d050e2fc460085190882209c65c87b3055a0414191818102e517de40d828715d62ba42fb8d6285bb30848938c1116aa30145fb82dd0fba0b243be869d0d361d045fc8441104e0c8c0828be90fba1e4453b81818a6a06022a8c551118a25aa16ec2dd09fd17de570851915c90ab63ef87dd10360a1c15682830bee2fb46d58bd882e718ac0b98c0c918b149c28e8bec83ef231456b88c503ee2ce2462cb5505aa2bba2c8c6570b210f6e0fe83da9187013c36a48bd8892207231ec63d1c2122e636a8472916f) (q (ReplayFast.packedGroup 6 0x18a416086d905120664129867105623fcc13789ca84a7066416086d9213106660cc895f100e0b0433086730fc61b3c19887dd0ce20ac436c828921422f544f38eeb107a223c4e0825304da225c5cc80d900ca006488b8e8884a711ec34686710562195441b8a5b107220ec52c80d9084e0194015801906060de488b80711d22297c39e836b088219dc14887590216041c3e8857f04a527061448a6511bb09b47f9488f89ce2ddc7f8826d14c920f6338883d111e13e47f8901513b9223e0eb8d5d16ce3fcc7cc826d024a297241ecbb7111e299409280d904da2f947c246d983a6201a0ccc807058219c4158819903a60a2436c862912be066440381d30db2198433882b11382448c28a8a4b107a0cec06c46d985822c820ccc95f100e0b0433086730fc60cc434686710562074c14490a114a62744775819911ba448c28a883d01b21b640158bcd0cda2ddc1bc84fd0ce9237615888dd16ee13f471a8065242e3a520ccc671056213dc0cc8ff113bb09b452e49d193c227744e189d116330b248244a539756294c845495f900e19c41588955a07e1a7c19e80d892a714bc33882b1023236743d092172042229a3b9c1cb0161144e370887303050b0640382c10a26069433086730fba1cfc3b98b3b129d1dce0e989288a27198433987dd0efa201c16081d312ce144c3b985db0d1a12243309109175d1dce52d8ee514bd144e33882b1100e0b043b981d312a617a428949538ce20ac47e689670cc219cc3ee87f50fc61c7c346890b0bb60b4435f8b9100ca25544a987b292ab0d2c6e081f503be2f0a485c1a714c11fd63468655120e27846b589c28ee719c415888070582074c2f4902d0fea1dcc8cc47f58ce20ac4403902d03a617a448587738d6a023c2738d951f821fd4364907d0ee63efa485c8070ce20ac416081d30cc2242c4af89550cc219cc3ee81a7090a29845d385db00412556346895b122e25542ed84892091257e8448db103ae348c052884b1e2a257c5324a91867a1ef240bc71709c221cc74a42c1900e19c404988070bd219c415882c10ecf37cc39342c18ce20ac44038a491b3a074c33081bf039e40b47f184f70ea6348c7e787670582212c40b4a49867646dc06c481791ba292440b42c193b60b044e549c1858e0b344e047679522077c69589d08223045c088870a8a2714ac3b390a50a2637ba403d0130ce20ac416f8f0b20211f3647788070f991b5e08c86d7207d144e28980708d7f148c3d941998ce20ac458c8b2b0332465c35f50a58ece19240388477106a21ca851c109136d0086084852700422dc24d0cf1313413eb67d68b7aa143176c2ea8a66a137147428d8982a1332e1c1608ac2964306b4590508b8d1a299c59085db2091421e4be83e299c7338c1af8c0aa10304b40978029018a082a83ec9491f3141e67d98419a32e106474b50159656106458c4b67825e06648cb80b321c52cae58c919716552a6e54d8b3b16cd35ae2ed90c082eb1a3452e8957176a05d428e8bb0978340540d28d6b17813aae3288eaa836716040d941738ce205ca0adc67102b5174626785d0a0d3197c84046938c5e1a4a361c0df0d8517fe34f85fe9b3b1a7c6ce4bdd8d3e2f7282ac5dd12c139c63528e708677160c19d4ef180ee3bc24bdc52912f5412628f92189aaf17546ab40678722019a349c69324090f0606e83c08d8706343614ed78a4a3b5a810d19710d140564ae81ad134d346e8cb8f9894a3405c80e8389205125268cb8d1b0259248e49182d105922522489c2cb1225248e52882cb1245404e330901e890b12144ad4fad858e1a7434d8b75175217443a0858f16b13e9e16682c714a12e865d082c716b12ea65af82c717513e964dc81a517a13b6e328829b1db531ae635902c9f2f37b43d94d8b83a2362a7c7c66d06ea112427186749f0339f441a4f7b95f614a449d4f539ea60bc27bbd1df207d3d8e32a857b0f52115c12d4c79975646444b1498b98f2148c4c54f61990a149c4d74dcf853e373c2124f53834a19e2789ccdb0a3e323a40ec3e910393c468d285170a3a26b24cfc5170a46267a786c6511db73e947554b15926a147458a4ecf87c62c72227c02b06f2113a755c295115e481c3de4e979ece04fc75c4e93896e15d46354c69a2fa0bc261cc12518d126866f683e292ff30e44d0851b12fd30e628e8529187139f61a38335115e1b548dc4e7b9e8222826d0c4711b4211e272ec3750cda112425887329b43112c457494785922b0a482c2c91395240e481890505a2270207ac52f0dce03d40bf418186460602490c921128e0b44526492185920b2c4904b3d9cba251c1678b3c86bb15dc1ae8da09cbf269c1678bc09cbb0b1c165895c91fb30d447e841d0b71396e2958d3a9c4b137484d4a4b9496282c29089f88ea72ad43a98e249c5f323c5b18baf16762a52611c4cb1845387e1498fd29c33112c39d45ff823217fc7354df196322ee25f8c4ed18ca216a5f2c02b02591b465f5828f84660a3a080c1010e760c6601683190da11c861a284750e42160c4574b77956a356c7124b4f83a6315a4a5c12d232e11345de4937a3260bf2255c4e30955249649b89b7124a258c59d894a92fb25f42948b7696232c444c5852512fd2c46293852918512c362658b0c949f132c588413d9f1e04f474745b789c61cca001c6510c8a) (ReplayFast.packedGroup 6 0x27bc45a42f1862e0eba0bac33b0e7505b667481cb1cf9056e75582a081f303e40b684d7191e056c0b684dd09be03e466d8c1b05860c8c29586011cb646ec62d8cf31aee33aa0adc16d099632bc07cc0f902da135c583815b02da137426f84cb01f212dc0ba82f1084e10d429591bb15dd10d6765868d12662b9c4848af3059e0d142ec8e5d1142197458f442789ba137c265868d096e24c45718b0b059e0d143b18b090c9a14748898a4f080b175473d42f195b22b5c56d82ab8a5646ea0bac15b02da137426f84cb01f212dc56e82ab02ea2bbc16183230caa180472d8e1509fe1ea43ee893512de2bd20bac68d163a24cc57381750bae0b3c28a879d11420c8c32e8e5d163d0aae26589310556147458442ab859e2c342eb868d1cf5056e0b684d702b603e45834175963a2c2c57385d71a7634a487b8b1e81f305d40b680f909ae0aac5b142dd86da0eba0bac16d09ae03e45d7416f896e2f720adc16d096e19c417840f982de1984346816d096e19c426584df09ba056c0ba82ab05ba14ac07c8ecb237632f442d86390e0e228207cc16d02ea0aac46f816d02de132c26f84dd02b605d415582dd096e1cc41a2876301f2112c4a981a510161cea16ec68d096e2d947658a7d16a20d148dd8d150a2a0f8c16782cd123d05d60ad816d09ba137c265816f0cc21a3425b81750a560b748dd8b9885bb1984338865514ba2e3c1a287630c9a2ec44638bb909fe1f7c17889570a3a09d20bac68d14c20b742ed85150a661214450415b82da137c0b786610d1a12dc338865509fe1f743d382f1084e05d416183231a6a056c53186011b1225f4141417582da19840ba84ff0fba132c0b784050e7e2a6a213c67102da12dc178866102ea13fc3ee84dd09be132c0b78655084e10d42ab8a70886b1a343008d89086a298c61f8ece886b198427f87dd0d1a1ea41918d290a2a475c1f182cf123d109e346816d153238944c991d70a3a325a0bac16d09ba137c265816f0cc212dc338865509fe1f743d3842705e205d416183231a6a2f22213cb91176618048808b9b090a469c4ad416f83a605b40b784d7084d05be0e9816d09be056c330816f09fe1f743d384c70caa10d416791a70c560b0c30083231a6a3142315c16d0996101465444358cc213fc3ee87a702da131c26584350d1a18ac36b82c30c020c8c6bf8d35210d1b5e5a089948c57198427f87dd0f4e131c21a86d70d3605b426584350cc244ac4ca416f83a605b426f815b0cc210d40b684cb098e05bc27f87dd0f4e195436c91a70c560b0c30083231a6a2e72315c16d099619845da85d70c551b6627f87dd0f4e1a6c31586d785860c8c69a8b3c8c5744ac5da416f92ae05bc4ae44c782da131c2bfc4d71a71131e0b684dd09be132c21a81d31812198434684c70afe18046c183e30a2a30fc6e68d288aff2d0464f44c78d3644ac72f443583a605b426b8671096e0bc4213cc85080b19845a042f18a66046431542ab8cc213fc3ed873705260b5409d82aa85bb2ecc8dd8b9082df0b743d4416d82da2cc40b7816d1f49066678682a082df198433987e7077e05b433882b102de06642138fa7086a131c20282f0898f198433987e7077e15fc26381ad05aa2dd22bfc1ad154910d67d386610ce61f9c1df8435080a06b45104427833205bc33086730fce0efc0b68fa7084e10d4178d17d098e2aec1784435938e28bc4ea826f0dd9109e33882b102da198433987dd0fce0efc0b78199084e0b047d385eb05be28c421a872713421a64593826b157d10d68f08de6884f0b04213843514522ab426382d516f510d621a8bf915062d6416a84c6884f283c54784c705aa2d7a0ccc1d302da05bc21381990afd18a62ee8cea8aff28c433086730fce0efc67d827118d10666213816d02de198433987dd0f4e19c4158869b058e06642bf8b7b02da2ea404d85f3058e1a7434d87dd0e820c8c85a8fac8aff19c4158816d0cc219cc3ee87a7084e1a6c0cc816f058e2dec0b686610ce61f742bf8bf9174115fe0b68ba8833306647bb8a28884f05b40b786710562109c8f94435941e2fe450044278c16478416f8de6880b17a43b342c192aa1b5a0b7cbd102db05b40b782c10663069449d416f82de05b433882b10582273c1988289080a09ac7f944058c52290a198c6710662176c52085d9147a292404943318d1a19c419889550bd224bc3d98093149237cc3938af086631a3436b8a47059a094c57f87b2858305b456e42538bb61f820b7c1d302da05ba0cccd9d03a205cc88b91fa82df11143ee87a713a62ca20b6c1990cc219cc3f383bf04a605b436c816f04e2069449482cd1ea505be0d2891082db094c2ea8199100e0b0433086730fba1cfc36c816d0912259c0108e2e82db0a2433086730fca1bec3f183310fbe19c41588655084e10d42bf8eeb1382259c46e866110762964202806514ba04940a3816d02de448a2bfc68d120e270c13a851d13bd10d6276902c884f0a2433086730fba1fd42138ff304da242a213c8dd122d094e0cc82c10cc219cc3ee873f0db2094c0d2892486d71604111425383320b0436c8435100e198433987e50df61f7439f868d12c6428453386bf178a31e44f186710562094c5cb8065102e2ee4092814702ca387c5a142538a5613b48dd894b1be1066616086710562066412986d90512)))) (q (q (ReplayFast.packedGroup 6 0x1ae42e08235145602340ed81f580ca07d2372c201028e1cb419e834f070622bc2ce86d5055e049c2298bbd0833157c20c44538e5a0abc0a384fb08d61bda156cfaf072e3ea2152ce75054a3a02100c72d07060abc0a3829f123e005400c820108ea11e422988dc84031cb4157814707060a7c48f81d709f614ac10082ac82b313ec29586e480070ba40018158923f1b545f7472da42e1cb248ec7ef217a191423782a09237049c3f4439d9a3a0e72156c5bd0559242630485bd0fa240ca40bc4fb12111cb64a4915a8abf205c2af457383b201ac016872d0ae5245e885850c92171d9c1b2490988be237646e855f120f0fec2a7907087031ef41c048df905a0d9246ec83b102f383c40b43df94a20f7c5f4404b80962fb245fc50d06c920be6fa8622809b01341ab4147a42e20bc1578f7509f2051c20cc419045520be0a38949114d051e0a386b7053e0a744a488bf05fa320c2f485c70d6e13e4410836119f10bbe02581c10ca620bc2c181d88393077c5f04147a42e051c5fd81c91d7240b414f82ef1ecd225e4918f96911f377c6e941c9828e12dc0e484f890b740941ab4839880230d22e4d1e922360bea0a3d217028d0bbe09a9078828f216c0a386711eea13e475c81b703a60bbc2e48785003e3ecc6c9888e8b933d043388f7509f2225c7f485c91071225e840831c8b9314340f190670b920c3c6fa907490f3172483a42ef828e19c47ba84f91d7221e43c282ee911f04d47b34879828e216c7a081d30ce23dd427c883b107121ce01580190239216e0a386711eea13e442d804f107605ca42dc1470ce23dd427c8173107620f6606835690773ae482c839720d520e653a865518ce19ca396c0c904b21cb22b9c1d9051600b40e180b70ae61cb241bc6bd21a20f52132c265159d0fee60283fb1811202e7238e4d071239223acceb51d0a172475f40e98c9a190c5cf408d811a1bca001c1470eb2202c2958003242e03a4372c2010b79183e2fa8dd907f1080614f84771dc6190c326820103f637dc064916081d3485c093852b0d7203a418781fb0b73107c2b840e98d7214ac356859d0a56485c35c86ad106e183c8478239046a05c42b880e905fe172c88d85b88c1f013c29586b900d616e42b886e510f2183a41bc299242e1ae441b908f0cde362a41bc04f0a1a119c0ec866f0381063e831905b0b923f9a0aec1b502ba0e240c74003a42e01c440586b90ece000c416d0291d320e5c80b4003a2160c3c0fd8df50192107c7ff846f00060a820adc46f0672056a405c80b102f136c2648ca0901713ec90b8d091d71201e2f786028fb341d4801861b20d51ede06487b68fa3285460f47b7816e1eda3cec4ef08bd1d9e74c8a1b20511d6615789490d660c0437c827f02a6456a3a0c64f0b0e16241c0c8af0541051e89087670e8213e40a38bfd12ea2fd408483810f0a2bb4092829f1e650e0627c8bfd1292440c57641478ece1d0427c8147192a1e1465a85d5087e0e0409287588f0b3ca42b64759946e43ec4398f33021226fa1c0c93902121d6456941478ece1d044dd8cb1192204243fc878507022ccc519812500ca051a3a0c2af0e821e744108609142a40ca3cec741055e252441090bd0fde182431f86450542485c025811d005608043ce8353003e1d223cec82d1f3217e4655812516590e8e21583a28e83307c35c8c930f3a265c29381090e821f446534741855e1ae43a047d1865a35f4433479d937a324c3fc87810ef61c7c39b82af060209a428382d31ee2275c3fd89cc8ecf1dbc3ce82af100e1fd43e887d90ecd201e4ba81a7180d1d9e4d58a250ece1fe408480650f0a0e040a347f5931a069c63e47d19942069c4cc479d8f3a30843e8879d09ea1dbc813843119c11f8667087d9834e26fa3e8ccff0f3b13d485e4767824a2c8a3b1c1fd152518a62148c5c86c303248d4415997a20d840ac45038542012c85b44c7868a075c83086ab053e131a1b0ccfd055e0d8425b90bc86c30abc359868506c225247ca8b31024a32ba1b0ccfb13720abc41086b30d0a13cc27887410c52141c647850305a633cc084876319d60d845c24763961e2b4421f875886c31d641b0843f0e722f2c50b47598a4e1a44165871a8e4f0e347e2415997a2056467e84b708bd0e761ef8be282b32f440e48cfc829b05340ac41c999f60abc85e8c1b055e1acc3ac839d10421a0c31f8645054211b40e486ad046a485c691915d205210c451041c9855e0e7435986830c8a1d64150846f0c7e11b43568727023620840e481d9005a080452847278bde1c9c8144759873a38ca393c4310856310a383cd7d20a90e76157839d2179117e15790bc873b0abc1de84ef073a2cbc64589b7195a305c8518527087e049422f87850702051c0328a2e873b0abc1de84ef12921c1c1ce8c2916062fcc61c842b1f250e7615783bd23621c1c2778b110e4e0e74359874183a61be618086f905f90e766258ca51816338c215832707391c9e2c68dad06a2405a383c4ef0a5a1c1c2f780698dee01a40ac47078d660abc341864520f6320a37dc57915611bb64c7851d18e51b662658ca88daf1b5c294851b12391b5e48d851d14f518e6191897a8c572c1c293893a8a07262c28f85271351131e0e78414890b020403e87d8886b1df42814181904e32e40828180884f32dc28e89a6862f) (ReplayFast.packedGroup 6 0x180c84290b11a1607641f69137038622f486b84910c120d9468980651462063c1c884fa811b00e414f82af00062564046801500560d5c052c65b06c90236157803900060a7c4ac8d4f011900e614f800300721c5c35c829907060bfc88d839903ae073c0e980a505ae03ac109871921ae00ac87085728dcb27d44f889e913e6240c7c845738ae61b9238cc39903a6000c14c829f00721ae417f911b03ae029416b8383039e03ac10987170dca1ca4393849b0d760ab638c82ad1ce91c9e001829900720e640e981d7014a0b5c1c181cf01d60a7c35c82ff2236084c37287170b7a16742cd874b0e4d1ca62b687a30a191c9e73284fb0e4e0f747be8a068e4f3b4c0998ee08393072456f47118e22236c3d8878b1da635ec2d5808917c11c464b584d712e90e6601c86b905fe446c14f80030e2e0abc1a88727241a1c441cc85bd1076127420c4727853e000c01c87170d720bfc88d913721ae10661a884191efa0e8238cc4fb083204cc1cb8e608e230c340b991c917ea04244ba44438886472201cc2af0072162e27e8d4f053e3a5a18ac1d7021b073c075c5810785023686b822a8073000c224829f05320e0c04681d703a6029416b836b1a460c542c5859d0b360cf4329873b01d61b9401c82ff0d521cac248849f021900e6157808d03a6000c14c81d7014a0b5c1b58d23062a11242c5859b0dca0e0c19e873b01d6194c2ce8455053e0ba429f846b0a1a12a4252822b028e47240a180388dcb18243e889f7200e3afc0f88fda8b17000c14f855f8e66112424043158426023216bc6a1184d023614f8299055e000c0468d23024e0c540e581d10b160c8c1aa8d8b061e1b94388849f05ae3df42af47118a1a0b5e3e88173181e300c60c82d717cd1b9635b85ed0c59162e09384490e6611dc35586a90c5a1a2424d84910d7a162a18ac1271a4611248218acb20fe1ccc35586a90c5a1a2424d84910382162a046c00305320e0c33683151aa2410c2d3808d0c210c5614f82990006112423b866d011611d450e804f062904ae1a8812a8787353439e802e821b348c22a829f00060ba4286849708d61c6408680650abd04362af8039a3921bcc0b58039021a0f0c38881331ce61b0c73744138826102475746d19c9e1e647ae45538aa611d2344c5bd02e60c3457681591dde304a32dc83b0733196c1cc83951d6d196e756839b20ad185e1cb87268ae716f41b082028abf13ec29ec53d085210c4501453d944610ac4fe44fb8e523ada229c4950b79106675681391f510c360b989f4828f137c26d8a248007485c0018147061a106422986b3055e13ec27a89490a6a1c942b88541104207fc3b387d1122913ee34f815b207d114e0018419055e114c27d801d0a5e1b4437344fb8006045420c8453055e1c9400e82570a5e0a3c8e7817e88a7000c20c82af061a13d448e903e88330c34001841909f614bc00e872509f20464910817c8833000c18684f9083213ec08c853302fa1b9c35c8127228e0fd465d8d050ae11066001830d09f2046427d86e70d7214cc22981d303ae1062229c003061a13e408c853309f61b9c35c8383024e114c2e0904288a7046429988a517d6106661b80a0861b117c18689490b8d0c360018c65053e10620f5c20106a205c42d38119118611ca095c83b02e604aa0accc1d17ce10bc603414780061adc0a38159061a0abc0f585e912aa1fbc344863f22a507ae0a3800302b20c34157804f1042114c27a835106ae00743928f31005a0c440f58ac888a70804157869f0232056c15090430c961d3a186c00309f213ec08c86e70126012418681190a6605f435b90850ee2455c0ec430d823214cc0be80931aa2410c54b917282b3117c0ac42018a6614d41a84159828e1adc001820101260c3408c815908e50c360018093028e1adc7ba8351036e185a100c147000614cc29a809306a1051e100814700060c34157903f09ea1f5c3928d4303460d843cf430d8d6e000c27c84fb01261a7c08c8e6b0dce229432186490c9a112c5f590850d5a01ac6a182371bee14f417f42018006117c100809311bd0806001845f01260a7c7ef8f7510760d920a3c0030a6614bc27a8003028e117c0494147a41a117c00185330a5e1dbc35586b7159620bc3bf83648007485c0a380030d6e0804229846b1236051c39682af08a613ec100804f00061adc906904300d6421460088d7061a47ba229c201009e1cb414f80030d6e051c22984730c92112c84287e906a9114e396829f028e0abc29584188403000c35b872d055e051c14f84530a5611dc324844b0fd208041b244538e5a0abc40b42018b7a07ec20f8d4282b31924225804f210a0d52046cde9000e453488e8d84802f02dc3b040038e5a0abc1008003039e0d92001c1470e5a080401681cf053e070c0de81590b4e14c400184730c8637dc48b4003828e08040e781590b4e14c439682af024e072c25b846708a607042e983f50006196c33987dd0f4e373c515866f09f606f40e180170ae602320acc72d055e0a7c0a3815908f220ec295855e82b3051c39682af02b1080639682af04021b941b24201828e1cb410083830dca013c14f86d511ba11cc29885538aa6143246ec1470e5a0e0c100804f0daa11ac15786e5024e114c2e9829903b217cc6c5865b096e000c33987dd0f4e373c3f1871f09f6)) (q (ReplayFast.packedGroup 6 0xa74089811b0072002c00180e103a6072c07588bd115e348c8ae830d0a7a051c835846f02f21a22075c081015e38b459f40e18016044c08d8003089200e410c88bd05de190404b820309220c3c8728aca812f023439d833d1211023669190430d1100e601c800b1056000a01cc0390d6e14dc3f4836506a2023201cc0390d6e002c04b80c70de20bf204bc0390016000c22482850502086413e86b70196025c1508645158e035c2af800281af013c1f440978072002c140827d050a086406580e30d6e171c0e4846d0fd2237a01cc6b700160c0201ac1870312035c89781308017049c00582af000600d401c87a1010e007c1b2809718de125424b85bd07ea2334052c29b0795025e35c85350ae900e601a800b0a6a0abc0018039012e0d2c27e8d4f053e429c0be40978bde14d42ff84fd053e05f48978096807300d40058535055e000c01c868b06ca00cc1fa88cd02320454948883c806700cc046c4fd0cb500e600580350a6a0e0c15780030072023427e929108921c4c76d8771226e01ac40681c322ee124c05283f50305029600580350a6a000c23d853f01c1023601c80350016000c880829f0ee2023201cc2af0016000c019858a806b002c1c18003006a0bdc01c80a502ba4384075852f0aea31bc24784970a9a03b46bc40eb801600d417b8039014a057415784fd01d505762ce86c081d7000c157800b053e440416b40a580060e0c0058035007202946328c6f0a5e451c247849701da03ac37340ed821e045414d870b0ca5029600182af001600d401c829f0bfe13f405286ab030603ae5f58236814b075c1478f9d012f06cc2cf4039806a002c01c820106a21a2c08c889080730abc001800b006a00e417b852f0aea0d942298c6e80cf0a9463740398006002c01982af014900d60058039012e00d42ce9146806b025c01c800b07060abc0018299053e075c0e7859b0786348c11f847b2202353c1a98303061e3d9c83590031d72417c7eb803503e2019a04bc0390016000c04b9147053216646328c6f091e125c3294097853e002c01c85ff055e059201cc0eb001600e410083511aa2000c0f581190b4e0e0c23d818302fa025c89782990c2208e445e84970a7e348c070c18f01c103ae821803980160abc00182f5006613f429786b9097a15c4285848f092e3cbc14f841880671124476400b855e000c01c82f705e6002c324863f0d4a001c01980eb01da0574203834b0ae213f20aec6a50d4623dc20040ed800e43640cd80050d4a0d940ae840706223aa40dc85710e9206d447180ec81d7436433a802b1c2d00ce6b3802b0419002e01c82af01d60ab41e0800b21d6007c2c5400b81d600e417b82af001600cc84785f30c0613f2019c00b055a000c14c829f009e07640e1823e801700e407582ad07820bcc17b82af118a0f1c10885f304fe42c430183f31a9e47a4835904b1d723c847eb906701be062c0288033049a002a1e3c2ad01d6000c14f804f12b2216a1e0c3ed07d50ab6075803905ee0e0c1578003055a05d419d801f100e46ac22884fd11ee190470b83f8855b03ac01c82f7055e0ab484785f30c06029627e80a4855b03ac01c82f7055e0bd414f88f715962dbc1fc852d219215c20cad06710f23fa2075c19501d6072415680030532166c11fc493073107262378d9281d70ab40e982ad032a00e417b838300060a640eb81cf01d6072424d84910d7a1664101823f0931072601c82ad039e000c1c1829903ae03ac8f4829f10aa065417b83c11c1616f41e384930b06083c0e443c780060e0c14c81cf03ae03ac14f86090fa2063c75f43c190aa17a446385bd0c4621f40e4c9f717d2072409f86d0855b065401c82f7055a0d4423586ad046a410a156c29f000606541e085bd093a0ab21e0c2af06c9072674080590391065601c82f707060abc00183c1078e0a6414f88f723d2075c0e781d30b3a03ac3458515093e14342a98509032a3a5c38b856d0eda0fba2a9c50d0a2a00e447b829f05ee0e0c1578003050a14240ca856d0a9a1d42284d12f1f1a12b20cac195116e0514471449f861e165c10184998c46382a1f7c71114ed0f1e1e080390706000c14c829f03ae073c075865b078e15b42a6854b0f0612cc3e88e971ede050c75f43c780060a7c39982af05ad0f061578003053e0bd41a8804f0892154c1b242f5855e0292152c54d0a961e0a0cac28702ce24fc48c89751e361bfa076c563135900e6093803881c33a9c7468e611d6e39d41528ebb048603840ca80ed081221b48af408d809e216a01cc039053e0abc001808d0e6a007c0b2c4fd05ad023601c829f07060abc001847b05d2023417f86a70d521ae417a8b6f09fa013c19c849f039600bc2b9912f093a12641b288bb07820ff4811816522c2348c13185a107de39e41e384138a123ad20b2c8bb02ca0fbe09f8e5287830fbc6b2823a82cb3a9c7468e611d6e3a0473c841300aa01dc0b283c10e1a1b0a1e3ceb10eb20f1c75a4573853e0e6224fc003011a0bfc35c82af05ea13f42248039053e2dbc02781d90382127c1ccc18f1a250bd6157808d05fe1ae401c829f0006256416bcd4f1d2d023601c829907060abc00182f5011a14b48478365226e23142b88495092e45dc30885bc831f04fc09c8f36811b0bd401c829f05320e0c1578003011a2dbc27e846b009e) (q (ReplayFast.packedGroup 6 0x139c632446b8702291a22ccb0719260e04647445392762c1c40184d70c6216b221bc4371b4a253a16bc2d7114110de16482cb125110b62658cb2872b0e544f244278a8e0fba20cc65f1001101e2f4808e87f3053c018823a87e7243c502808913910e565608bd315820e52110c26d04410c362f0830c87df070436343eb8d3e04644528347066a224a1f4c29305923f4a15bc7910f720a0c15b8e1c85e3046429982f107c744dc1efc183227a02cc6bc43db97e2000a15bc2b70b9d0f4e2fc83bb1aad0bc600181190a662f7427182f087970a0c39c8e26855b0ab43d943c79b023162156c2ad11410f0626e89888743198414986d2873b24ac1648912872b09b4534438b8716268c28d8980871714a428e8c3a86ef0ddc4c28447130d0e067368d971dd50c464b083110f490de61c3800286ef110421f899086d70cbc855434f83a2072c1c04339839e0ce21a4c5db07b50ce6385834886231cdc5e5430d84da1e32181c99f084d0bc60e781d7082a1b541a291dc8093060c024817c848b0bc44b282cb1689080e122820285ef44d468842f589c611246b4847485e30b3c163894c85df13dc63542d78c620592142c6ed0a4e0a1215ec2f107ed0ab632e86611601080e66885e11545012602482028313195426b8441141905ce0b98a6902e60622147c5eb067e462a145c32f1ac2482a142c519134901663688059026a0f42140c1391f4509f67ad81331f45095e65a8125166d0936239872b0c86425211bc3fb046d0136439804c848b17942ee8aa6847f046c0b842379eb204fc7524223869e2a42101c183014202cc17041c9819244420d9cc8d0ec62d820cdc1f70fa241320ccc27707ce1efc1758458831f2de45e382d51649062e64987bb191d06261678926830f3eac0c39057071e414a0c3c395071641720bcc3e3165105d642281fd1109056683b8158827b04f4806417385a20b344b241718daa3e020b4d0411d460e4481e41658cae1b320aec9432061056e2208840828f480c6604131885e0912095c4d7184504761648b84821b0b2438d40f58bf23392075c6a902fd038e07185e10bbe177453f40e381c62abc2f38c4c81c7178c2f28a8480cf3384667853b1969012e26584dd185d00e6322865123d500ce29d8c328017385427f4003a42e00e4005800300661c94025913f0a9a31ba025c039000600cc005801d228e08d43eb801d00ce1c9412b8c650516039463786e701ea123c24b829d05dd00ce02581d30016000c41580390006038c00980270d3e0d941ab803281c70d94071804a8163072c0e880b081c700e400580030066013c3b9830f0ecd012e00580031056012a070c29d0ca5012e07080390016255402540e18072002c07082a1022a0464001882b09fa0d9441e865a81c3191414e886b0072002c00187ef00660d9201cc12700721ae4005830100721ae4075812b03ae000c005828104320bf473f80e3021a1bc400582a103ae000c01c828101c204740158d9310aa031c107820307bd038e0058281000600e407080e3053a229a071c50301c60a5c094412b81d60a0401c8e7f2086000c005813081d700e435c800b00060ef4095908f03a617240a3915d061a03ac1a8816881d71384075850c828f002c0018039077a04ac0e986b9211e08d43b2835111bd04c61de88de8257002c01c86b90df1038635c80e081d71384161830f11a1038627084368073002c038803881af1a9435180071d8620e200dc007032639dc8f4801a8073002c001882b0071025e51381a712210236566842d129900e604680390016000c298809701c203ac15080d716d903ae00180eb0eae14c4154811b022605d40958203057a02dc0e587610d4e1eda095c53106720fdc35385f30c1e0c02075c37901d50386070821881d71d047558222812f00e400580970fd606640058039012e1fac0898175001600e429882a9012e348c09580eb0a1904ae18681731826212c57640eb82b616f204bc5310006112433681c1012e16d4150822302361d040ec80e18be6228a04bc735053a0daa01cc00b000620ac01c808d8016012e27e8d4f205900e6005808d00720a843f5829702620d9402580d71059012e0058039011a1fac15082970262242a01cc039011a012c00580030236044c07081d30f861c2c14e81d30f86112439d833d21ca124404b40e1853a00e4025811b232a044c046800b000603843ab80eb0452072c15e86bd061e0ddc24d84b30cb60e72075ce0b1596080a070c039011a012c8f48689039222fa046c00b009600e404682a1052e16d407081d30f8604c2070c2a106ca20b4027817107d1023600580030236044c14e88bd06d605c446f404b811a00e4005804b01c2348c8ae80eb03a6051c4bc828713d627d44f684cf0dc90386005804b05420a5414b86450ca2023401c800309fa353c33a812b06f2074c0eb8219005d012e04680390016012c07040eb86a20e84186853d20ad03864bc84fd1a9e364c1e9865b025607b414381d322ba1b92025c0030cda023401c84fd1a9e04ac2c0804a811b002c046836105f1023601c800b000603841508295011a074c0e880eb06ca0e040768d2322ba051e29e800081db0de42da408d80160a8414b821901da04c45658203011904c639d80d30d563f82076c00b05420a5c00185b506f2035c39d88de81c3) (ReplayFast.packedGroup 6 0x119e33f867d08ce170a284c2470a191046358908e87f7027c123819b00060ac41fd804d1b4e0a640158547025a19f428443fb813e091c0cd800305620a7c027829906b2092c0e586d5084e10445f283fa884f19f421343fb8a9e148a125d137025a0e6204fc19b00060ac429f867d07f6485c14c824b0b7a0a7c27a8003056219fc2d6912f025a04bc8c981f7002a44dc059908f013e1ed44bb45ada42e0e622d3c24b0b790fee00182b10a7e19f427792170532092c2de854f00060fec16f81f7209d14fe14f80030562485c32d82230a7e1dbc483453fa42e000c3c28508844711d423c86430d521a020cdc0030562088c0cd452387f60c740a2887e84471abc0e980030b59066e29f819b00060ac433f867d044613d40eb82990a461aea111c2231691066e14f853f2216091c00182b10b4e448428682df0c12066a221c4430cf1169e304910b048e0d642a7850d0fa20fec75e8f6d028641ca29fc1d300060ac429f867f0cfa485c14c85a70b5b363430c835a8b4f092c2de87d10c12000c16f81f720a114fe00182b10a7e1abc3a288c68a7f485c32d860900060a7c0eb81cf0aba1f4416f853e8abb1b5423a453f83ee448482645238bde4232284c22b174a06944b644c3a122069c0d28b9082bb18242a7806702b905d60ba88f4896714d415441d58c1206ea088c3450222167a0e6c1cd03aa00ba24acfc10d92156211dcd990475115e4a186091ed10cae2f486b70682157476f8371065510ee2f087c11c7510d60d289928333195c0cc44259abe1fe21a6caa9034e249a08bc0bf0ffa0d3408b8478882317141aa84748333066431a86370fe2105a1a1cc61065e3252178c4fd1e5508564a18f251fd60854803415982b233743148c1c847745ec3b04081810201f411d40c5818a031c30941af815603e204cc53501320d0a071c19d0ab102ae001867100be058c07186b705e214bc1ed846d1e8231bc74986730fba1e9c3be80ab13a61092055c0030ab618541c382e907ae17ac73f83c9029e06d40558035035e1c5421d42f181c61adc001805f0ce2104425b84570d3e14cc08c825308e6221c17886490b811046001805f086a14cc08c90191e8219cc3ee87db0f4e1e1c29142538d6e17ac19f8b5281c7017c071913b00be19c412980e30b1a34641ed844508221f742bd877d084b323c24a8c5a81c7094c07181d10396000c02f84571b3a1a7c29981190daa105480c83231e821eac27f87dd0f4e10946e744578afe10d612984450fba1e9c4e98434884b178c62f40e384a6017c071852f17d61ae437c829f22e21b9a071c2190ce2094c02f842505e216340718435104628ea212c05f0ce2094c2c680e3043210442bd82f10869094e02f8253013614d43b8817f021e045403f829f016200b43e64419813617cc35c908f1ce242d2129c05f0a6a000c33882530d720f6c6a48c6f1d263d0429c86730fba109428487a71182274c29f8caf1662115c20c442584a6017c0018c6f0a721ae46a485350ce20f6c7498a95153a367c2594253884a1f6c3ee805f0006094c25b84c30a8b0cfc86644c38ce22a2c51d84c30cc20a4c3848ded0a123d8c7894253884a1f6c3c387dd0f4e000c12986010a47274c6578b3119b638c46654253884a1f7428482530a7e148c523453f8f4e274c3848b848a47198480f8abe84a7147c7898253155514263d389d3191d134e3ec819509a63362212c44509fe198421244d98bd61adc87744c389ba135c5ae449ba42a340c0be44358a12316a212cb25147613642618aef0c022c4a16bc5e502c9017e02f80f8829b0ac41a740699dee16ac78c405f85ae000c02f86330cc23d0449d86010c562c1c0348a3b088a1f743be8bce80d33d0435c8d4880bf13fc3ee87a713a6017c2d38cda80bf0b5c02f85f30a5a2d04034405f884a05345a0805e829b18c43178661148e2c9449d839d0bca148c0b2405f884a000c16b84350c0223240a689231372336c02f8cfa829b10d4212800305ae180446486b7210a3c445c289b9029a225a21ac923084a267427f87dd0ce2195c6f688a11b662a545458a4714ae10d4550442580060b5c35c84250d1a175c2298b410c66198449d839d0a8a2c1a229c52d0935109600182d70d7214b455f89b91bbe179416886932322126c647414d8bae17940a68a9e85af14fc16b869b08a50b5e21282d70a7e424a2cccbc7059e26b216bcdbb05ad14fe212853f0b3215ec2d3c1a7137114fe592853f19b516662f184dd0821114e57d8661212e15ec62d4425884a2bec3308b4118b5109607c84530cc2000c2f18b8109fe15ec3ee87a7084a0cbc4bf82d71246072c0e88c8f11f205c2229c0030bc63dec16b839d03960744437817108a5165e6e487b28b1702241dd8f1c817f112c05f41a39f961d6a0abd0d9000e107c68f86a10d4a068c0ab45898a5e05f214ec29d10d5160e25f87228a4f149c2fb456381be42a22afc58911f5154e0bf91bf030514fe2bd8dc28a7b09b4458450999b6174464742d78d260b5a24ac525065e45942d640a3892a028a20cc1250831140e65490fd18dd13f6197832917ed12ce21f8418893f0b24559449d8996232a24dc4ed0ae9044632681111cd5126600382f300e1125e297885e892b1ae429585710aea13846cc448fa38a07dc1af8f5e88b3284c22c8c8888db))))) (q (q (q (ReplayFast.packedGroup 6 0x463c2cf41bd8336010485c80b30251066e09084eb076504860de80730d4e13ac0cd8121217e167c1d38167853e03a2090c23709d601cc1ba90d906da1a84335819b094644bc0e3829900e61acc27591750cd61d6c8e3806f031e0b4c35486a103363c9c329812101e6074c43484d10b36474442781670cf104863e586a90d421acc3858121053e395c0e6804705120e8211bc2371e4e13ac0398375037a1acc03782df2336074c2338289074e348c8b4423780de025c03986b309d6066c16f81bd08ce0e9c14f8423046d119e0cd86a90d4e167c14f8869217d108e03986a10cd613ac0cd84a3128106f60eb80730d4e13ac0cd866b0d420db425089410b3e06f4253806f053e3b5405c819d08ce00ba0f0c1e106b50f862f48d8d0d5e108c4088cf880770f847e1803a8a7f049449645238d5e2042286c8290ed5142e13682e48a131acc157875d0fdd13f66ae809289eb163c20b44ad8cd219b427c42e190ae0b82247c53302322292240c185035e3c2a1fdc6690d010e4e3328b3682d305a41c983fa88ff31c461d8327180501ae0358fee88fb1024207906488cf19343278102889b01bc27982f71a810e4e1cd83932075110e38591aa884f33c4559406d803201b4093426380060b7a036c6e100da02dc88e80d681db000c07c4027804e03b41e141fb8b0219a46fb91610192098c0fd8d5887c719a435783d5802e1a0a007c57f001d00262f486b50c46107443e8009118d0e86221916886ab04047fe431980060ac213ec14f05fe054e35392008277404414f901102a60ac409d803105fe053c8e686b904fa047c897850b0f6a2d2c1aa413ba022054c158803105fe053c8e686b90276047c89787b5008242e418c8355926626ac1d08944863343542b0415382a64042126c29f2399054e0a98015053e09f20a9c153029e0a7c1264313a1aa12b2126cf9d0275054e0a986b1242e13cc2b6829f027601cc79441538a0e466a00ac14509d6054c88b80b3002a04a209dc24d026604ec7ab424d9e5a05047cf40498a66427c7ef844d0091051e0a38ca884972d341d842398682024a115c6591b35088e1a285fe84030b7c00341e989da35520e1c4dd09ae282a0dec4a5094207020cdc66b0d0d057e03c8812828b04b40978015016642e208bd001020311fc7c5847d1f0d03a61158141028a394204fc4c5097e31fa035ca871991005e00182b1013e19a400b864705be001c0f18d530b76107413181e90ea9005e00182b1013e19a414f80170fee01ac2c0829901d2194c354810102f901ae14f80030562005c04f815f0fee19a414c819b009e045c0ec806b03860c620cdce6b0446193433f80e882bf000c158809f0cd20a643cd9217002e0a7c0af84f50d02196c354902107c5057e00182b1013e0a7c00b86b101d2066c8a9864d0a5e19a40de841102bd06f62fa82390305066e32686690a5e182c0afcbeb0b49016611a8288802f000c158809f0cd2005c33f80e90c9a16042c3805902be013c1aa8c410b49057e14f80030562027c00b867f01d219342c0848100b103a614c86690b860c64074916101920f5202cc29900060ac404f86690f36005c27a8299242e000c158867f096e0a7c04f866902be078c1ea86bd1bea032405b80c722c204bc12585150a5a42b46c281eb06263df402c89f9140227fc40289fa82bf027c00182b10cd20a7c00b842701d209346f6800305be13d48e1881b03ee08042a8819b082244dc2d285570e9a057c02387b50379109e27a8e7f0402093690b85bc840312dc6088c1b17ee080486e8c04849716e41ea41bd9b7a25ca00bc29f00060ac404f866905321a043548017049a088c23981bd009e03a42268836802f000c158809f0cd21a0435886a90d4e0a6490b829f002e092c3cd865a802f0a6433481d310ba368c0eb86bb03c6005c1ea424b8ede000c12543fb9d3e0e3c75043e385be07dc11b431d9e5215aa18cc653063237da0f5c0c90d89066e1438b93172e2e344a88b8f0bba160a04fc003013e485c16f8007076e033c24781e6813f027c011812d0026445c2b9409f80060ac40cd81eb0d5e0a7c04f8f31063a384c29983e2863b07ac00182b1013e066c14f82990d5e0c7433e84f50a5e182c0be8acb07de3414431431d83d6000c158809f1e62066c1a892170cb6027c14f81eb0336000c15881f705be0c743b7904a863b3cc4297860b07c50c4e7be89f6849707dc16f8ea3027e3d5a11bc3131cb2050c09b8e688403304427e8be883d7066c00182b1013e08dc123910b009e045c42d81d90496070c233850c822f0a6402781cb022e19fc33e91af0b7d045e10081eb022e46bc33d85cc8497000c4fb829f009e348c12382b1051244dc42d81d9025a109c0e18466846f000c158921705320fec04f829f242e000c125912f1e52464c0fb8589046d092e04f829f0496148c00189f71a460ac418e867f09ea46bc28445238a662292284cd23000627dc90b9153047208d43e886090de607dc16f8be920720f84823431da42e088c284876f0639142690b9153046a109a125c19b053e485c1254427a39208ac09b81431ce90fee32d867d0b4d027e0cd80030562027c123910b07f6013c14c84270b9a19f428644278532027c027819b07f6442c1238003056214240e586d5084e1432284c0030562013c0ec81c30a12) (ReplayFast.packedGroup 6 0x3a2a0cbd0b3032d0aa68ce81a70a7d0a8e0c1814f07310a2e4fb8c1f04da3aca069c2c90d22034a140c449096109f66c884e9002d096651f80ab1489092e34f848e849314ac73e8da080d31754034424784d6143211fc2c7079508e65038529122203be08c835881b7370406d80ee83c335740f04237a186113210ac53307d5070e28d81c28427146423142098d1a0ada103c65706d5062634781888043135c01041fb8d1a0d220f0d0d911f907362ef8620838f177c76441c38bb23ba20dec1d7067106ce292828a835313cc00141a189a2482c1978fb88337430c0cbc06f002d05ce357823d1c26005c160416b9e76059e3548e38826f0a6424840ef8bd204dc6e081fb067a03ba0afccd5164503ee3be879101f504de19d81fa80fb3c9c03e41118bb21fca073cbdb025d037e43d87ed07b2164206ac34b0a621b545bf40d38bc20a8a022c33f0c0213b422981531dfa0112062cf511469030e3708247080102ee691884a80fb1abc036c3411aba04da01dc0d5007501761a080c280b706e415440559cce38c2028c11302360ce2027c57b0b21009e2f48110803713c41588d9c802342d40a782bc8013002400886b5004e015400d852b09de15ba00dc5e900a2013c00481bd10860d4c036801a80ab06f42f481e509de03ba00dc0090006074c00d4051804e01bc00486b50335013e013806f001217a435a819b0b3d009e013800901d9006e2f486b50d5a006c31640278012024c00881bd004e14ac6a14027871637b400181d302e62af42b684b7004e013c638847f02120f9a027c04f034a2eb2027cabd02e61f4a013c38b12ea268c4c087c51319006e30c90ac801300442f48009080e18541c3805d04b2482401890291d323f8c81780df0a220144204818d0eea057c8b08fce8013074c008856d09e60ac42f480110ada13cc0de8ec7080e1ad443184e70ae2145442a86a500ba0bcc0048d5b00364824018804f004e26fc084813f0366390a027c4b7070e18547a086730fba1df40278f231e3e3c5c7818ef708fa144406f819700aa057c3ba404f896e013c6e0832302d60ddc21c898e809f041409b80c50cde166c02d8398803706f420382f3001200441c386b510c6215430a9209053e3b7400d4027937e2b140448c60803748240188e611ed63d947a58f5b00a209242b1401183a6004400d8495080d006e0e185e90d6a18b401880110dde06f471e807d1b32172c00386b50342006c2b4816705f9006e2f486f6802306f42f486b51c7a01f4008854b19f100463368dc10b0215340de85e90d6a1d4431680e501ce006c19980270e2e034c0084027809e16041a98e1b004d01f60e981bd1c7a071c03780bb0006024c03e80f9035102ee2f4805d001e0ccc05d41c7817a02e42ac41c38bd201720deca55037a01bc741801707c106f635a81bd012608e427e8d49026d06f652a85e90d6a0f2447b862c8353211440c88f51156162c469419b8c820f5205dc0bb017a184a0cacbd719c206a44df403986ea19b425a80390c9219341e1418195f610bc59a415182da072c11f41418b6646e209bc35b006217a44638edf0636092a00dcdc10c7e006c37181e0824319342cd847681f711040c040f39a463f3a077c85d1b46013c2d440db874a368a066c2811d4d01a62fc827105b5010685785ae801f03cc00740298cba0e4a007c00f008242e4057802900d20eb41b6873a80d3003c02090b9015e1c2c0148825016a081c22191a1156a02dc30680b30062053c07e84e700d2250c8378215198501a62cf86a7110203e2014c00f008242e405783370e75003e8d08ab5008203f400783a701e600a403490b90562036c077406981f233da014c041001e0e9c1d580f3068a0d048d08ab501fa0e1c0a790b9006200a4034911d05f101a667b8e1501b60a7c034817b0dce03ec189406980d22b843ec40699366321c6a28cc48053010485c80db019a02dc05980b50062053c01591a108f6083c4598029053e05040908137031601a41ee815109ae417a0a8c5ab061213747eb4141928604de09090631ede1bac79241219faa41bc2d5905c81e7468455a8041217200c48bf400fa342003c55a804101fa42e401880b3016a074c0a88627005203e44a183951fe900a617382f8801f003c02090b909ce138c8d08ab501fa0ac47008041217202d405b860d05623d24018814f096e01840e9829f223a0bfc13e91cd1bda00a44a18cff011a3c941a687f507e6196421d40299bda385462b86730f661f8c1ce871f00520b444c189bd122238fc4d640299396452455c400f875a0dc4228802b0052468455a804101fa048425380f3006215b485c82b108ea074c3aa8213016a1824104800f033504861d6837123422ad407e81210bd233e435b82b08243074c8d08ab508a20484011802901fa0a7c3908137128618240a0845702663ed20a0c1411edd04de0158451095e010401490c90c1242e401880b50412116426b87d9032a33ea090c3ad0052468455a804101fa19048f184a5118e167c8d5856d0c121aac2f883cd053e00f40c18ded217200c405a82090242250c32a819b15160f0445481371161066e2b684d2826f2a2c0e1826d17bd04867b78fb7026e41d207ec4eb00e619ac3508121033611448c480fd0ca6166c1d6419b824201bc27580730d4e066c0de89b10626)) (q (ReplayFast.packedGroup 6 0x18c222417582ea05de0d78cce82eb11541428f49007636dc28a85eb101e450435a80c3213a01c40db875d04f905c68fe816389fe018e3ee87a713a6332a01dc07508aa235466685dd00c6333c50f827100761a7479e852523fa13fc387878d0fba1f9c20587a7077e06ac8fa82511cc60afc16c8433065a219c43b86048077058c61e803b02e1058e0318ccf065e47f43d48cca8077058c6668a1f00c6333c2ee84d7088a352c76287dd0fc60c8c19683c50d9e23bc1468aa1081606b401d885280c7018c0b8c1a51349018e6668a1f199615ec13880630bba11540b88f490d622dcc1728aa1211e13d4002871c82e3332c6b682c716e5018e61e8da9199a17740318c05143e09c476887c7228221820b4c15d1541018e6668a1f04e230f419785dd1a1a1f242178cbf2186018a0aecbbf04220a246668129143e09ac7f98a1f1636066c6638069199504ae5df8523033604a60d68cbe8157287c0558ccf236204a40ef8cc68157000c50f80ab1982074c0eb8aa102ba04ac6918169199a01b40048e01187a32fc6eb8db50142179c69884dd0dfe3bdc3f1821b03e505a613691f91cd904ae0558cc1039e19840018d5d0ea604aa0aec0ab198219840018a1f03b6077c6638d5d156a04ae64e8b7303a62a8461e85e7039e075c46c86910592133465f81711b6e2282094c2af236203ca08ad00303e23f5a057c6b30fde19ac49b8f99060209fc05790b9007e04cc7aa40af8d661fbc335893722b502560d68c7e8107074c111809521f2211440c88d3115605d40414095815e044c70c8094815f0d140eb81cf082a022c2ae409582260d1441a809509c60bf439d409580a2046c385873b012a0d141b781e1064102561a28835053e057203dc2c9087501b635b832b00d901e616682d280ef0b44169407580f601d417480f880eb01d403d8e6d10d901d644a809500ea01ec05588e880eb1f740e9873f078a2224424807700ea01e416482c5044a087414985e704d2219442886b71a6d025644a807b015623a40e988490fba0f142f0883100ea01e4110407b80f6207c04a81a51129029e0cd852280f723fc04a807b11c206b444a407b8d6214bc053807b0b821ac403d91af0a5e432c0578edd079a313c358807500f238f46f48efb1e0215ac1c484f3113a2262057c07b045e454a03dc07b00ea01e469781151a7e02bc6a341159a5e455c04d811504ba082c00380c918690456697912f00f601e46b78dc50a1e106c6e540a78d6201ec03c80a71a5e476c6e2841b10c5029e04a90bb014e1ac408a84e9002e0bb208ac52f1c19029e85d80a7023204548a9807b00ea01e42ce835106ae0fb41fa82051dfd029e08c91530ba614bc35890bb0a2604a40958177014e20c40bf8169051215d443184e90b7a0f8c0ff417f82fe019403a880a82ff01ec03a8079079a3bfc72581c503e23bd20b4c07b00ea3c147848e45071a0f3478340a780ea01e4143888d107e27dc44d8899059a09ac053822a825714bc0bf852f2176454c358857509d2005c03b8079025608c47dd412b80ee01ec7de41298a5e42ec289810f22a61ac403b807b226217ac86984e9002e04a409583f11f7904ae03b80751de23bb47208ee703c6185c1454129a3ce218a07bc1a908bd02be6b282e0812b23fc35982af236204ac479886d109620c200dc11900360122017c4e10ada14ac04a84e11d960b0c0118de90402002419e85f1064638a438b8081089202bc18f84a50b02070407b8485005d02be07c838b1c563094057819f048a0614610812904ee0c2c6308ccf19fe33f41dd81c68253380c6ff838f1bf102be07c86dd05be06140b48c20812b02bc2f982c309c2008c04a8ea9079215b204ac023015e1c5c09484e105be0d9404a80f9030a0ac46c3900d1d1e0e6c8054129815e17cc29583fc815f0ac40578023025211bc11480f905b60d920cfc1c905c6067c3bb877918910b6e16f8185201240341c7900a825302040944229861e371a094c2c300bd02be38b805f01030464040853302f9020608c80230006008c2998f3b056244bc0c186e1114d017e0ca805f1781008e040834709c611241148023015e02e47c790b902521fac16e80b9004604a415885c68453138c0e584491f0208a41ba84ab21aa35c2114c1cb01020cd445782f5068a0b6c2248d6307de19ac15884e320321aa4355822907f20ecc2548398845308a412e82fe85bb19ac0378ed48103138c1618d290b6e1aac35482fb01020b7417382b1069e0bf61b683af0b26458c18942dd9a521aac17d80810b6e1aa4271829f069e406c16e42fb89c60be601883b485cf0a7c34242db89c61a94694863f0892192c3238a1d05020e9c09342d78d6e384a169c57905ad0af60558c74856f19b42274255a0d232d20c8d2eb019210320b7cec1064a194a095d11504aa0bea008c8c9002212dc3c9816f17ba074c21b401182de0024095868d00221014216416f835e1b62095c4cb195d012e636852518650046008812b0a36132c619401180960adc0088191093904ae09591fd09fe1f743d389d30996326a095c011056e05bc2658c988023318c28d812b057a012c28a84b70ce22b947ba85ef0682357400842bda24a43b422d851923fa1ea215bc4cb1336147464e404b9e22383c7a484dd096e132c64b851b0a8a012a09acf89026a) (q (ReplayFast.packedGroup 6 0x3d42fd85fd0a72063406e84ab02560574642914f0576152441380a91c3900e62ad85d50d1a36e401c8ab3059205e201ccb29052619844758c5101da17543468023190a412426786730fba1f8c3f287910d9e0dfc6838d2d01ea14e40e581d10072009c08f8e1d056a1f3a069c027028e213205fc0451e91021e11180ec80cf430c6554045808a13c422f80671a821d7c08c919a80cf011427885310c0238342a7405b8cce1bf2022c045010e06bc0698027067e14c43008f4100b602fc712830300ce19cc3ee879101aa17cc1fb83b71bba32a206acf411c4a19cc3ed87870fbe1f7467680f906061954013868f124203641418ca91c62080a05fd0f9039e075c19d80d480b7034c02d81d302a5016e147814f0c0201142a780870a6203e4033805a810f011406987e0808b01143538452808b14c419f83ff106a192427680bf01a6021c0a6804481a72fc41118531067e046423b843d08f212dc30080270a9e019c0d482530306026c0d58ce10a2e095465a8cff19de095c5628b890916195c1be80d2835706bc76687dd0f22334c711845c83530b7c0d540678352019a0d5c2b10902403a0d4c1af028d067e4e98cfc82733a1c09c8f8283330bc4034416fa18605ba0bbc4db00d105d6215806882e30cb403441538bd235741a0833b12d2054c5754045808a07a2068c0d118a2274c62d4137865e0662055c069242e01940c282df1d1d01a603480ab02de04da055c00310ea2e6203ccee5004d01a660a8003173201e40cf8aef0156306c0bb85a102e204dc14389f703be01a40798c1f002e485c03e86af010205d4608909d17ee081c5f4419f80062e641638b54815725dc0cf82cf0155067e60d857d02ee0a1c0cf8c110bae05920cfc1d300f1066e6918fd080f304dc03c807d183e02ac53b826f059a0ba40bb85a1050e18243e889f708760a246f1407982ee3044055828700f229da0bfc1df1e8d05de2d089f715de077c001851502e204dc0798017242e05d435687470cfe3d24604910118ed05d68d981f7019d05c64fb8171026e1a8c355874f183e000c0ba8271173105d60b885f1000607dc60886570be6174c0558be916aa3ce40b9c51b004d05c60bb8003173229dc60d89f702ea30440b88b55026e0d8c60a806f07c505c60bb86ab0d4604dc77989f702ea000c60886571c6a174c14381f7033609dc0bf82eb02e605c40cf826b14da345c539419f9716345c5ca4173826e1a8c00181730985066e09b88ad02e63d220bfc1751822195c0018e350ba60a1c3a682b914b22e541dc8b3882ef000c144828b03ee0b7c7fc4175800638d435586a3026e37f42f78289051605d40018c1f0ba60a1c0fb82df1fda37447fb801702ee1d345c5842f172105de09b88ad047a3d220bac6ab026e1a8c6fe8c1f00060a2414581f705be05bc3048a151ff505c6537826b175d037e2bd80de826f03b461040db8af203fa06cc93504b22c5413a407d826e1abc2f4817100e6036c15787eb037a142401580d900f905c6001813782e2074c36486af0bd204dc6e08cf8826f05c40e98fc10ef21b2476181370c32363209bc6af01b607942c08811026e368a0b8c5e90d5e18b206dc0db03c901f600481a300fa14da0b7c6b100de005c4084169822a3ae20b1c1331f6501d603a824e82c301d4182415d80ea0582095c075242504a603a8278818b031488c8a6b04e2272a055c0031731018e5e48b57175d00ee6f08566804f04ac0948aa1163602ac5df8027199e018c60288d9218619a40bb8cbf198200ec639824109e2008c35086a90abe32740b78125098a3eca095cd23143e2c6c66381df01562efc5b982df05aa3f42094cb1b143e02ac5df8027199e05740958cc703be091c66080090251009e8fe802702c63302060c1d10da9009e0608cbf0caa018c60288d903a62a840b48ccd1bda332c2ed84ff0fba43044d2802718e62c645b9416983a62a840608cbf143e018c60285e104da1c3c2178c3d1aba331c7d08cca8183287c8fe8169199a05c45df827109fe1f741e280c103a62a84665821f16e505c60558b1a82d30024060c1711981018e0b48cc10182333c0ba806282d3287c0608ccf02ea11143f1871f070e019400181d3177e07e455040c1870e000c0b480c102ef074c550812b02b903061c38cc106f22efc01d8c730182005c11e806f2335030650f806519820de45df803b18e605d41c392171d2a13bc2728cbf0a9e03020b4ca1f00ca287c663816902ee2c6c0ef8cc1199a177469241778d5e05fc50f8cc7070e05da0bfccc702d233042bc819b02fe2a820cdc1750bda17cc66683a3187905fe35586a7198e05a46608579143e05d43b587ad06ce05fc66685eb187a0ca46ea839f197e0d7c64e84e90ae905fe3b587af070a3f1a0b4c387000605fc0e9816882ff287c0328cc7070e1abc2f48177a42e187c58d417589be136c2648ccf197e01bc64e403b82ee287c01d84550b1a05d4602832d02fe269460286af00ca030c1a892171d59030e2f58535213a030c0934175807605d4191832f187a1ba417c84f3025105d601d8f27193a05d40cd81e5198e15e41b98500833700ec7938c9d087e05d425b84390f020bac69a8cca82ff00ec50f832d02fe066c3c082eb10ce332a0cdc4b7065a11920bfc1e5198e2c6c2bc81df0a021ebc1c281f480c7) (ReplayFast.packedGroup 6 0x46562800b8072074c01c800b010e00e400580ed008a004470a834501f200f43f58dbb0042231c028812101164792010cded18ae10dc4504011801603b401c90610d4e3cd484480f90432131c37c400b8072074c0208039001600f401086711bbe03b45bb801109fe1f743be892300a62174355902105de0a7c1514053864603ec01340418072002c01e802101da2ddc0088d5d1e9237b4702888e80431a3401c800b00821754076802116ee0042010c039001600f40768d5d0042014c7a484450f661f94164837f039e2a24555875322d634b2029cb7914ae2d8c13684cf1a4238dc0348d5d16b501063468041007a3d24029910f0139014e01c800b0b0200f407687951c0a014c6b98d5b1569014e7a48e7a8083002c01e8f49007203b40e78753002211143ee877d00820b245618a95062e2a72020cb8716c60c5c5b4400b807a3d2407c80391bda002c029804100ea2adc04c4053801600f407c80390042074c70a807500f22afc0298ac280f337b470a8f4900f22e14164809d9bca228203cce151e92176c02982ad05922e1a03ac0ed025613643ca400b9bda00f47a480f9007200846918075241a38040df8079001602742ed82ad05922b540eb81df01423f2410b8ef6813b3d246f68e15170a0b2470288a0801737b455f8f4914ae2a242ec82ad0afa002c3ed87370fba1ee4013811105662f2c5234079957237b47a48079013329e415640799502314a03acded1e92195400587dd169e0a0c0e9807516f20b24555407580161f8c3678e1514f201d4029811d157d01d667d8947170e0e040c0861c80a701d4235403d807200f42f7852d00a603b41a08e9b1b5e03e4296914718de106c2c98e0702f9014e020803d0072014c06a807880a7122407681d700a501e601c80090082379401e802100f2026406c87dc81330534005407980f21f7427f86610c5501e634a8de501322dc454a8c8f00f2324a04cc6951bca24a44dc89bd00f309b47d0814d1b5500f601c81d300f203e404c86b9007a1b9c14f901a813301e401c80f9024e451c2ce8c6501da139c63783b11b32107c071849680f3009c84d8437007238146f68009004201e432a88a10cc2443c49d853d15f501e606e86d7114101d62fc830c80a71ae42f7852d068242d404e85710166352411d404183a600e60d78039135e01040d78ab319d6014c03a844900721d0c32a802700f2363c6288acb01120eec076820d1e1e138c14f863908e901e606a805280eb03b4008807500a6010401c8acb035e1d0c0228d890d7e363c013820d19d62acc6698c5109da36fa03ac04102a9014e0208039035e24840d7805300ea1d0c0d7859680eb00e40d78f6080a701040d78426808306bc0208c85007226bc59486611b9219cc3ee877d00f1010601c8041035e23ac0a880ec808306bc66981a7135d00e607c81af00a6008403a8ceb19da2df40d78b291cda1f743c8801d19a603b41c3802700723214022808118a2034c65440398a2e06bc5948e6d0fba03d426781af1652198473687db0e6e077414987e506fe1e1c3f186cf0702314401c81cd1a0e34b46548273024604940208161162d01d60d78b7d035e2acc1648ce70e8601d407681af0e8602643d980bf1b7101d60d780ed0ce21ae41ed8dc9190a2ca40bc84450cc22bf43ed8d490f0e140a029c02700a614bc0d7867101da03e4594846d07b631bc65484831909014e03a8052813306bc25b8011220231d203ac0f902520af407c86b7004e04a47a48007235e06bc76687dd0f4e01d407c81af0caa31446758b7d190a34f41044075800e1adc8d780d080a706bc076838702ba174c34c8d89028e29041eb8045013219841498c752106009c54681890fba1f6c33b810b020e11043be87370872014c18381d9036201d20aec0ed035e1d0c0a98f4902f205560d7849f16f9054e89b8533023201141ef414796f6176c5264021828e054c010855b01da074c0438bd9008a240c36f89cb140e179c26e87b282a706bc51589db03a624140e98bd90042156c7a48a131396133c26087b2829b3574076412b82a603b2010c0f9035e00845138009145500865138021035e074c5154021825606bc51580ed146a0aac4e58a130bc2135c22287dd08da24441688020825703b409584ed028e073c4198248825728240954147835e28aa095c4450fb61e1c3ee877d1432284c32f843f0ff2244450c89cf024a122c29c8c6e8253001c16b411f84e2284a07dccb9191d03d628b84cf01f503763308a46807f1a7c01f40d98caa0a0c317863715ee149c87f40d5808a03b202bc5e30a0900fe2768048806b0c9c0344007800e003601886a50d420bfc0a78552800f01c4174800d019e001c01a86a504663d1201ac3b703ce015c10881550486455401a8c351c7a06d4201841d03de04a430d81ba806b1a9404d8f44801b1a9435086a304220ba42a982f32236126c01a809b045a055400691d5121a45542a081b904ca18541f28129081e064a00ec01d029e1b9c01f90db217231bc25e80b5816a40aa00ec0d501b2007435c852f1011036625e803502aa24342a08c6e81ab106406a8c6f1c7a126206ac52f046a1bda05dc4f308bd02a605d8cf68093046484f889f009100e623d80ed00722ca44728c510cc2137433987dd0fc61f943be87910d9e0dfc68381cd1a5a)))) (q (q (ReplayFast.packedGroup 6 0x13b4295831d01f604a40a88007031201e4001804501a200e4051801101123b4c14f8ed8800f007c04e865901b2001c0088019003a002a00fc0770006007c0108b7701b2002c003801104da1854094802900460a7c68d4029813a01dc001801f00422ddc05984bf025235740eb80070072042427b807916ce3eca011cf4d01ce3cda010c00b0c2a047200fc00702f20364005801104da02fc1728040803b041c03d80be803301dc00586151e9201a400f81790082001c00880d90a1602fa003c09d03a605e4005800701a2015c3d683690a4a051c05f86910c2a01dc02f90cf059601e400e80bb0082003e0e18026800f001c32c809c800f001c03c8187017e0b2c083805f04ee0bac0e9816102f1001e03b8007001b46bc04d824d001a02c4016802b00321f32006c07f01d5002e069800d00420bbc03b920d001e220c007817900ee48340838f490006017c5658043011a320c1488023053a1ef40a6800b008e00a41eb80271fba056c054404380ee1adc80d80710b92000c259800b0046239c710400b80ee4834007817900861adc2e48fcf00be056400580e30116024c04c404380ee4834029808705920142007c077241a000c35b800f00da01c410c87e91bd606f4150810f0a6d008603b80d3241a008400184e7010a15b2010c0d3001a00240bc8077241a027423081871906192c1488e7f01a20cbc020815d020e15ec05984bf04bd003604e80d3001a010c050802100820174004817900ee00e4013814702f23dcc109405d80ee000c35b85eb1cfe14b4600807505e6035c2b88ec3029e055c1d8402180ee48340048179029a15e400880d9004202cc0ef84bf01fe349c06880051cfd010e32c80770006017c0838021017e0284149800909ce010c0bc8027029a15e40c084410052450a021c4e700123f9446782b700860cca006c0d309a20174084800d0101024e164803d01e9003603b920d0706000c03c8041021606fc055800d005212cc0a683750b6a0c540498178815701dc90680bf002207f40df800d00ee12cc068920d017e008400886590006024c0bc8b77004e053422080e4801b00340a54093828e4374013408181a6134428f815d004202cc05f80810f1238c40134081887e19643be85b1116a15dc19188c702f215ec020405d80ee134428f920d00be00440138107017e1104086401f8006007c02e8d5d029e04740ea406982e601a407c407785be0444158901080d31464013405f80be05e42eb804080bf01042ed80ca805f2ba4655402386ea16d2000c0ab015a008c03480810002017a011c069004602b4001802e80d3008c05680770586000c158806880ef02b4000802300060c64160805e800302b40118319004602b403b87170e6a024c0958000812701dc38b8023015a024c00181548157008c0014077804602b414f800301560362011c08300ee008c89b8f8e80ef02b4011817909c6053488080b90d2e01da05cc0ad09c644040c38179029a15e402280230242009c347816480ef061c008807700f102b6070866b09ca117c224816b02360a040568045004606a42d240ad81721394335816b05021124089830f015a165205cc0b90227059c6fd40b989ca19ac0b5828106f61124089811b08be0b7c761881d01721f2c25790e90aa903860b59105034619ac272845f0892046c08982810352161407040ad818e02b438140e5877615f40fd40cb83a6004205dc0d3085e028205ac4410365021610c82a50e5d00e601c80030176027400180bb010a042403c40858d7214bc2b886b9020a1b9c04280e5016a0bfa042c1050a5e05f404286f5010a0d84082852f02fa050463286e7010a03dc2a1814f114e0bcc72a801d09f61f5c2e5819d0196098409c861b1efa28d2042c5070282007435c82ff020a14bc0be819d1c163e6c8a385d30dce05f417f8269029202140208021002202fc1f482c90e02089a09cc10b027105060828141003a14bc0be819d001244e20a0c52f1a8500e601c814082db3aec2098e788283041400181410a5604140018383008a1cc48dc816d0c9217d437b41a9879a08020c6c34703b101a681492171d320634034902d203a138488592171d3206ac27c86b1035106ae237813f1ea906a627c84ad0d05069e050853b016503b628b851b01d901a61c88068833f0e5c034406580ca01a20cac4d500d1064e2188068831b0e6c03441898f3a0f6a041c1a30105054e0a98002830f009c28e8078830b0ca40344183875a061c03441818af2105c46783230586051a06ec42900d101d6303862280a3037403a80510bc600f2054c0d10a620272005c00b015105e60058cee82c3002c0cf415f80161f82055c00b0155020e005808282bb002c12a41598016057a0aac00b032905360058cf6828f002c1a1413780160f1a095c00b02b104a60058256811b002c046412380160e52090c00b0975047600589428223002c0c2410b801641b2083c00b1c5503ee005890081f3002c61540f580162be2076c00b1889038e0058b0481bb002c51240d9801628da06ac00b17ad034e0058cfe81a3002c63040bf80162e22059c00b196902860058ce0813b002c64a409980162b4a045c00b1489021e00589d880f3002c4df407580162812029c00b139101460058a108083002c67e403d8a42134409b40399d8e000a010c00b166d) (ReplayFast.packedGroup 6 0x3aa024c011035a2de407982c70092003c5928ca304e218f2024c0fd000231fc32c8f49001e2c948f68f42808b000425b806d017202ea012c1ad19a5004e045806f00463d32008c08d0012008c7ad4009a2a2021a000c00900220004921401180d202ac004808d0ac20044004800101e214ec013401180d202ac004808d0ac2000403480ab0022002402280f1098a3ec40d681070092039404d400b835a01fa004c009002603ca004c0010012004c6514009802600042a780090002015c064805d0022014c5bc8691011a01ac013800b088e02f40248b2501ee0a4c0048001009e2c9404180c9008a3dfc6698cd7188e043c8834013801214ac03b8574801301e4009818300d20d1c05480b100f200040088013008a020c05c854f03b20094024808b0012040405740b180d21aa405486a700f203d405883470046072c45c40b18d5201e408c401380d21aa403c8013001625c405b90b9076a03a40118472802701a404180a90d4e02c4012801301ea0762058c6a90d4202c403c80c10abe045c14a865301d20466011847881d3000403c801100d20e9c23480e8822f01a404186a900f206346d040c180d20dbc35480790396030447840d58d56035203ac30f00e9006e02184d101e5005e00b801a814b029400d410b8216006a059c0b3003502c6058801a82270a6c00d407980f2006a080c355022e040424340df81be31ea088d037208a067c753410f8a2e146c623410d8126486c4e240e1818a02ac63f40af8132038421a40418082263a00fc01f15f5005e0578016806f010c0b880ea8017002c00080370b46112c238401f803e2ffa001c16f0005029e053800280fb01f40014063803e018a085c1970005041e00f82a881fb03f40014103846e000a00ac0150005016600f805881f7104400140f9803e45d207bc01f0b3103d600f848481e7007c0c740f1803e4712077c01f147103b600f867881d7007c78540e7803e3d7a072c01f0fa9038e00f919a81c3007c8ce40df803e1b2206ec01f1f8103668a9800281af430c00140d5901e000a069cf2700050346798800281971ba4001407380e6000a064c241000503162798002817f13ac00140bb8d02000a05cc6b1000502ce33e8002816319ec00140af8cd6000a056c669000502ae278800281531abc00140a3803e2e8a050c01f168d027600f89668137007c4384099803e2eea049c01f175d023600f82de8117007c1444089803e2b72043c01f17a9021600f8bc88103007c5e8407f803e2f3203dc01f178d01e633f800280ef13bc00140758006007c86380c9016e07ac2108d0080e3000c03982f680df007c0624067800601bc033406d832a05dc63f402d801e013c0168029a42e00a2034c00100ad0176001800109e2015e00b801a801f007c4f3800f035a289a007cbd9001d008e14f801a801f007c02e8a2b001e015c503801b0046061400b8263000245d45098351032a40d2011c003003e28c402b8a0700ba28ac2f18657218601b4509806901de3b1c5b58a350046037a036c003139e430c516866500ae0174515800f140e1494197805f143210fc25f81250f2e1dec3c390e70915017e037800280bb000c00f800f0d6201f41fd8a2d00be068c07e8a131432182415381d3097e0172034c00300ae08e202fc0030d62003c1fd8a2d00fa28d402b8a0702ea28c42be83d3004d003e00184e9143213bc509843f096e015c5038a31001e3b5c515400f8006015c5038a3109de284c29284e9143213cc01a87970f020c2c03e8a3502ea003a02ec0c50512401202bc0510a5a000c00d801709d20072029c01b0002011400b40519d06000a027c01f242e098c513818f008f01947534043803e471a00cc01f0031010600f81a5175d00fe0328e60805f05c4383402980ca3ada00fc003055e006e001801f0052010402186af1e4e148c8c9802f06c21b2c01f901b0036009a021c003007e1acc05786f88037006c896403f85be0102014c02904c6404200dc01b007d01060149010805f000c29180f28037006c0ef802e8053000c01486b30ffd00fe6ed8b24807331540ef8afa805b03740c98c5e805345d40169217005100b601680031eaa3be41508297025a04cc7cc402d80063be48e2801f031e465c38281ad15b9008665584c519ad007e0018d33003e008490b91750053019474c401f8042007a011c2a71459008607b8002803f0b7c00183bd003e0a841928f4e803f000c1de9197003e13cc90b893c803f04ec09e401d9c1a000a00dca190a76289a00cc095175d004600591971d8211ca005c0030a6614ac22f919a8013000c22f80c4800f0fec001c00b03a6002c0018009000e057a001c00302460a2415880110cc5001e003800b01060072005c019000e0004005801b0581002e05f80070032041c0bc800304960c8c0058045007e03541638027008204dc076804e8017004400182df000e0004005401b8036005a00ec2c10002005a00dc003000e011400d40198032069403c401980060352008c0030221002e00b90108007001c001804500160104008808302a6061c0bc8657020e04dc046827b0f1e00040598027000e00040d3884d01a100460038003008a020c020800b02f200040e5815f0a661a7c10a8d9d0232092c81080c10532040c1918149004e069c07880d08017001c00086b90006)) (q (ReplayFast.packedGroup 6 0x335c062802b0a5e0072005c0030012000400c80d3001601fc04c8017000e0514044814f01460eac092881500aa009a005c00b002600640088ce480170004004800d0016001c1d583a9002e007c00d8e05007a156c016401b8036002200fc00901de006e2f6805e8017002c00cc013001200342d0800f0032000c0698017003e2c4c04c857909a2211c01940198006004c00684b9002e06b40518063010a178c31d4017800200c4065400d835a013a002c06100030024006800300ae035c0008005002e013c04c808100f6008405185eb00b2038a00bc009002e195c006805701ae00640d68b251946336c7bf843f0d1a15ec00d40218076005a00cc009001a035c0d6806a802f0034008c0090026035c011400d8012004c00080050042003c0068b2903be00444d7800301a6007c00b80251a460062012c013010a182c01240198012004c5948125010a003c00c80c50049006608a8f7901ba04ba008c013034a0212006c009004215e4006802f003200a4008809d02122ac4051810301c500a600c8021001a00a40e581ed0662002400781df034a26f400b8fd7018a038a014c00f0052211c0d28928805300240178b351276291c069876b084a2c4a006c0190042003c2bc8001000a00e4008801700522cd442381431586003401380b518bd005e00484b701a600dc00b80348023002404380d3002100e600480210af200040028039009e021c06980d1013203fc0514039801200842bc8001000a06b409f8043008203440078579156200fc01c8246808700240148cdf1562014462f404181c200dc035403f8012034c01f860b194603fc62340338012034c2ad803f0bda009c02d854f034200cc01c8fd8807f2a7407f8a888043004c0048001000a2cb40228ce500fe00ac00c8cf501a600840688cab18aa47643bd87371c222e0a015c07f034a26d2010c009096e034c01b8020802f156c03984d10055000601f855b002e023400085651d4100fe01f8057001100fe00b84b7006a00de004800700e215b201ac06b097e328a00dc0f316f20a4c13387fa802f00240098017018a006c011c0250109006e0048017018a02fc00d809900f6009c29d854f1d75006e00d8009002e06b4070401b8012005c06280bf003606b4651401b8012005c062801b005a47643bd8737006a002400b80c51c22008a016c1ad188d006e0048017018a195c00d802d006b06b4592402d8012005c00180cb04d203140338f3f004706b45bc401b8012005c06285d723e5005e00480070006034c007801b032205a400b83b480370ecc004c0090033185400140098012000c027802300fa485c07c803700ca3ab4029806d01da01340848e608013098c90b801b0012000c03e80a700a60064088401b8012006a011c02d001d0026011800f001200b2011c00f004600b61319217008d008e0d2806d01d9006e00d8035005201f40078043005a00fc011804100de178c18840358036000c90b807d00a600d407c803700ca3ab201ac07d00a6098c007803502e240da01ac26300d2014c131921715ea019401a8e9c8037003c0738263242e006c024807d00ca012c0298d0f1d39006e0738263242e000c03e80530036019474e401b806a017200bc01700e90006000801a806f000401b40738002027a038c01700e101be000819880db005c06140638002018a003c017000d01ae0008c7e80cf00047a4404d8002013202fc0171dbd017600086da80870004021405b802e189202cc0172139015e00b807280a700041a8404f8002024a025c001190101260008c86808b00046444041800230b201fc001160d00b60008c848057000463640298002324a011c00116c5007e0698ca8802f02a4001401380fa000e046800300260424082800f002e0024076802301e6007c0158869005a064c014402d817e00fa015c6a90a6a01cc016401f80060414009810901da007c897812f1e5205140968869018e00ac0138535041e04fc0b6401f80060024009810901da04141cc800101e2008c079801b029e23340bd801f029204c4013403f8002006c0b1402380be14bc81082a2802f04ec00b4019835a03ca00bc003027e3a9a009c0130002024c08f8c928027000404980950002004c001805f021602cc31f80230082041406c852f012201642c9801880270004001810501160434009801700be03140118019029e1b9c017c0010081008e00080b9063a14bc0204019820a04d40a18858802f000400c40138002024c00b810b012900460008093097e0262001c013011a000c00b8057242e0114085801103a6008c07c80cf20963d6c0668113012e1f2c1e78492804700040468065007e3a9c09380a5006e3ab2008c0010006005c0858f49008a485c04680110026003c0328ea70086039c017804e8007004400980230006042c0e9863f01f60124007800100be02340298659097e026403380f1186238245898b69009608fa029c001011a010c304818b20a101260118013021618fc07d81d3018a000c046904b0002010c07380eb0df6007a011c0010092024c32c807b09a2022405086910526008c0568053013210fc3b481250cce1dec39b878704b6016c1ae848c8047348c0008049012601ec2688089001e023402e80e7004605fa034c1df033501767ad80530276465c0664053817e008c7b3404f83a6) (q (ReplayFast.packedGroup 2 0xea41d58057015a334c65180170b6a00545928c470036049419780df07a235d444540058016004c004800d003201ac00280d3002e00446698ca301b6311a002c013000a002c006800f0032334c59291ed03be349200cc0030012035404780310001004600580090002034c01a80d50062023a006c00b0012) (ReplayFast.packedGroup 0 0x9002600040058005000e053c00180d701c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34829 : (runProg 6 (evenMask 217) (s34829,get4 s34829 0) p34829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h52 h63 h64 h76 h80 h82 h84 h90 h91 h93 h94 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s34829 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4068 u93 93),Z7727,(R u1 Z5 1)⟩,⟨Z1044,(R (R Z5144 u84 84) u117 117),Z1044,Z1044⟩,⟨(R Z1976 u104 104),(R Z5681 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2849 u63 63),(R Z6584 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4402 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,Z5263,Z1223,Z1223⟩,⟨Z2198,Z5774,Z2198,Z2198⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6816 u52 52) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4732 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5468 u91 91),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2299,Z5886,Z2299,Z2299⟩,⟨Z3445,(R Z6977 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z703 u94 94),Z5010,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1815,(R Z5578 u93 93),Z1815,Z1815⟩,⟨(R u121 Z2535 121),(R (R Z6228 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,Z7235,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4120 u63 63) u127 127),(R (R Z7754 u28 28) u104 104),(R u65 Z27 65)⟩,⟨(R Z1099 u18 18),(R (R Z5174 u84 84) u117 117),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u71 Z2022 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6652,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z296,Z4516,Z296,Z296⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2226,Z5800,Z2226,Z2226⟩,⟨(R u126 Z3195 126),(R Z6851 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z497 12),Z4931,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1706,(R Z5491 u91 91),Z1706,Z1706⟩,⟨(R u62 Z2362 62),Z5988,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3515,(R (R Z7032 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5032 u109 109) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1843 u52 52),(R Z5604 u117 117),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2613,Z6404,Z2613,Z2613⟩,⟨Z3762,Z7262,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4221 u109 109),(R Z7787 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1135 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6715,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4602,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1469,Z5310,Z1469,Z1469⟩,⟨Z2247,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2247,Z2247⟩,⟨Z3320,Z6884,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z4968 u93 93),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1750,(R (R Z5517 u93 93) u117 117),Z1750,Z1750⟩,⟨Z2412,Z6060,Z2412,Z2412⟩,⟨Z3594,(R Z7063 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5059 u84 84) u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1893,Z5632,Z1893,Z1893⟩,⟨Z2723,Z6464,Z2723,Z2723⟩,⟨Z3824,(R Z7358 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,(R Z4348 u91 91),(R (R Z7830 u52 52) u116 116),Z141⟩,⟨(R u71 Z1172 71),Z5240,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,(R (R Z5752 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u57 Z3022 57),(R (R Z6746 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4671 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5444 u91 91),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2269,(R (R Z5852 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3376,(R (R Z6915 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4987 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1779,(R Z5549 u93 93),Z1779,Z1779⟩,⟨(R u16 Z2461 16),Z6144,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3653,(R (R Z7156 u52 52) u116 116),Z3653,Z3653⟩⟩,⟨⟨Z938,(R Z5120 u84 84),Z938,Z938⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨(R u62 Z2787 62),(R (R Z6528 u52 52) u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3861,(R Z7648 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4086,(R Z7734 u28 28),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R Z5148 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6595 u52 52) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z267,(R (R (R Z4419 u63 63) u93 93) u127 127),Z267,Z267⟩,⟨(R Z1230 u84 84),(R (R Z5267 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2210,(R (R Z5782 u63 63) u127 127),Z2210,Z2210⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6829 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4910 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1672 1),(R (R Z5473 u91 91) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2310,Z5910,Z2310,Z2310⟩,⟨Z3456,Z6986,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5014,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1819,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1819,Z1819⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,Z7244,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u84 84),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u82 Z1103 82),(R (R Z5179 u84 84) u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2041,(R Z5713 u117 117),Z2041,Z2041⟩,⟨(R Z2928 u104 104),(R (R Z6668 u52 52) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4540 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),Z5296,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2235,(R (R Z5806 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u126 Z3202 126),Z6857,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4936 u63 63) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1724,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1724,Z1724⟩,⟨(R u62 Z2368 62),Z6004,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3524,Z7042,Z3524,Z3524⟩⟩,⟨⟨(R u16 Z774 16),(R Z5038 u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1853,(R Z5613 u117 117),Z1853,Z1853⟩,⟨Z2631,Z6420,Z2631,Z2631⟩,⟨Z3778,(R (R Z7270 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4251 u63 63) u127 127),Z7791,(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5222 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z5738,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2959 121),Z6724,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4624 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1509 62),(R (R Z5420 u91 91) u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2251 12),(R (R Z5832 u109 109) u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R Z4975 u93 93) u117 117),Z599,Z599⟩,⟨Z1754,(R Z5521 u93 93),Z1754,Z1754⟩,⟨(R Z2427 u63 63),(R Z6084 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3613,(R Z7108 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R Z5071 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R Z5642 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2735,Z6480,Z2735,Z2735⟩,⟨Z3828,(R (R Z7576 u52 52) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4362 u91 91),(R (R Z7842 u52 52) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨Z2171,(R Z5757 u117 117),Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z6755,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4691 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1606,(R Z5448 u91 91),Z1606,Z1606⟩,⟨Z2274,(R Z5858 u117 117),Z2274,Z2274⟩,⟨Z3384,(R Z6922 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z657,Z4991,Z657,Z657⟩,⟨Z1790,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1790,Z1790⟩,⟨Z2481,Z6168,Z2481,Z2481⟩,⟨Z3663,Z7169,Z3663,Z3663⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5127 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1949,(R (R Z5662 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u126 Z2809 126),(R Z6544 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,(R (R Z7683 u52 52) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z1076,(R Z5155 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2876 u127 127),(R Z6612 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z287,(R (R Z4465 u63 63) u127 127),Z287,Z287⟩,⟨Z1235,Z5274,Z1235,Z1235⟩,⟨Z2217,Z5786,Z2217,Z2217⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z473,(R (R (R Z4920 u63 63) u84 84) u127 127),Z473,Z473⟩,⟨(R u65 Z1692 65),(R Z5478 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2319,Z5942,Z2319,Z2319⟩,⟨Z3471,(R (R Z6996 u28 28) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z5021 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z5591,Z1825,Z1825⟩,⟨(R Z2581 u52 52),Z6264,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3735,(R Z7250 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7767 u28 28),Z35⟩,⟨Z1112,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1112,Z1112⟩,⟨Z2047,Z5719,Z2047,Z2047⟩,⟨(R u57 Z2939 57),(R (R (R Z6684 u52 52) u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4560 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5301,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2239,Z5814,Z2239,Z2239⟩,⟨(R u126 Z3302 126),(R (R Z6867 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4957 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1734,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1734,Z1734⟩,⟨(R u126 Z2391 126),Z6020,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,(R Z7048 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z811,(R Z5047 u117 117),Z811,Z811⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5617 u109 109),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2657,Z6436,Z2657,Z2657⟩,⟨Z3784,Z7287,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4327 u91 91),(R (R Z7796 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6731,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4642 u109 109),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u62 Z1520 62),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2255 12),Z5840,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3337,Z6897,Z3337,Z3337⟩⟩,⟨⟨Z620,Z4979,Z620,Z620⟩,⟨Z1759,(R Z5525 u93 93),Z1759,Z1759⟩,⟨(R Z2449 u109 109),Z6103,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3620,(R (R Z7132 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5102 u84 84) u93 93),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2744,Z6497,Z2744,Z2744⟩,⟨Z3835,(R (R Z7603 u52 52) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4372 u93 93),(R (R Z7849 u52 52) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1200,Z5252,Z1200,Z1200⟩,⟨(R Z2183 u122 122),(R Z5766 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4706 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5454 u91 91),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2282,(R Z5863 u117 117),Z2282,Z2282⟩,⟨Z3390,Z6926,Z3390,Z3390⟩⟩,⟨⟨(R u16 Z666 16),Z4995,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1796,(R (R Z5563 u93 93) u109 109),Z1796,Z1796⟩,⟨(R (R Z2504 u80 80) u104 104),Z6192,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3675,Z7176,Z3675,Z3675⟩⟩,⟨⟨Z976,(R Z5133 u84 84),Z976,Z976⟩,⟨Z1960,Z5666,Z1960,Z1960⟩,⟨(R u126 Z2816 126),(R Z6560 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R Z7693 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R Z7747 u28 28),(R u65 Z23 65)⟩,⟨Z1086,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1086,Z1086⟩,⟨(R u71 Z2016 71),(R Z5703 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2882,(R Z6636 u104 104),Z2882,Z2882⟩⟩,⟨⟨Z291,Z4471,Z291,Z291⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5278,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2222,(R Z5790 u109 109),Z2222,Z2222⟩,⟨(R u62 Z3191 62),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4925,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1700 65),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2354 62),Z5964,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,(R (R Z7020 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z5027,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R (R Z5597 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u82 Z2593 82),Z6280,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3754,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4203,Z7775,(R u1 Z40 1)⟩,⟨(R u82 Z1121 82),(R (R Z5208 u91 91) u93 93),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2055,(R (R Z5728 u109 109) u117 117),Z2055,Z2055⟩,⟨(R u57 Z2945 57),(R (R Z6704 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4586 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1458,(R (R Z5306 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2243,(R Z5818 u109 109),Z2243,Z2243⟩,⟨(R u126 Z3306 126),(R (R Z6879 u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4964 u91 91),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1743,(R Z5509 u93 93),Z1743,Z1743⟩,⟨Z2401,Z6036,Z2401,Z2401⟩,⟨Z3574,Z7055,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,Z5622,Z1876,Z1876⟩,⟨(R Z2662 u116 116),Z6448,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3803,(R Z7322 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4334 u91 91),(R (R Z7813 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z5235,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R Z5748 u117 117),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6739,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1574,(R Z5434 u91 91),Z1574,Z1574⟩,⟨Z2259,(R Z5847 u117 117),Z2259,Z2259⟩,⟨Z3353,(R Z6907 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z626,(R Z4983 u109 109),Z626,Z626⟩,⟨Z1763,(R (R Z5538 u93 93) u117 117),Z1763,Z1763⟩,⟨(R (R Z2453 u109 109) u127 127),Z6120,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3644,Z7142,Z3644,Z3644⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z5113 u84 84) u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1925,Z5653,Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6512,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,(R (R Z7630 u52 52) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4392 u93 93) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1206,Z5258,Z1206,Z1206⟩,⟨(R Z2188 u122 122),(R Z5770 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6777 u52 52) u116 116),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5462 u91 91),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2292 u76 76),(R Z5869 u117 117),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z685,Z5002,Z685,Z685⟩,⟨Z1805,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1805,Z1805⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,Z7223,Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5138 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z1972 u104 104),Z5673,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2826,Z6573,Z2826,Z2826⟩,⟨Z3879,(R (R Z7703 u52 52) u116 116),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4069,(R (R Z7728 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z1046,(R Z5145 u84 84),Z1046,Z1046⟩,⟨Z1977,(R Z5685 u109 109),Z1977,Z1977⟩,⟨(R Z2850 u63 63),Z6585,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R Z5264 u117 117),Z1224,Z1224⟩,⟨Z2200,(R Z5775 u117 117),Z2200,Z2200⟩,⟨(R (R Z3119 u116 116) u122 122),Z6818,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z436,(R Z4904 u84 84),Z436,Z436⟩,⟨Z1659,(R (R Z5469 u91 91) u117 117),Z1659,Z1659⟩,⟨Z2304,Z5890,Z2304,Z2304⟩,⟨Z3446,(R (R Z6980 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5011 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1816,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1816,Z1816⟩,⟨(R u121 Z2541 121),Z6232,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,Z7237,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4136 u84 84) u93 93),(R Z7755 u28 28),(R u65 Z28 65)⟩,⟨Z1100,(R Z5175 u84 84),Z1100,Z1100⟩,⟨(R u71 Z2023 71),Z5708,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6656 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z297,(R Z4524 u109 109),Z297,Z297⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨Z2230,(R (R Z5801 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u126 Z3197 126),Z6852,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4933 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1712,(R Z5492 u91 91),Z1712,Z1712⟩,⟨(R u62 Z2364 62),(R Z5992 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3517,(R (R Z7034 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R Z5034 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u52 52),(R (R Z5607 u63 63) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2625,Z6408,Z2625,Z2625⟩,⟨Z3763,(R (R Z7263 u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4224 u109 109),(R Z7788 u104 104),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R Z5219 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),(R Z5734 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),Z6719,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4614,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1470,(R (R Z5311 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2248,(R (R Z5828 u109 109) u117 117),Z2248,Z2248⟩,⟨Z3321,Z6888,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4971 u93 93) u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1751,(R Z5518 u93 93),Z1751,Z1751⟩,⟨Z2414,Z6068,Z2414,Z2414⟩,⟨Z3595,Z7064,Z3595,Z3595⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5060 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1894,Z5633,Z1894,Z1894⟩,⟨Z2729,Z6468,Z2729,Z2729⟩,⟨Z3825,(R Z7359 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4356 u91 91) u117 117),(R (R Z7832 u52 52) u116 116),(R u12 Z158 12)⟩,⟨(R u71 Z1174 71),Z5241,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,(R Z5753 u109 109),Z2161,Z2161⟩,⟨(R u57 Z3032 57),Z6748,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4672 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5445 u91 91),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2270,(R Z5853 u117 117),Z2270,Z2270⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨Z652,Z4988,Z652,Z652⟩,⟨Z1787,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1787,Z1787⟩,⟨(R u16 Z2463 16),Z6148,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3654,(R Z7158 u104 104),Z3654,Z3654⟩⟩,⟨⟨Z940,(R Z5124 u84 84),Z940,Z940⟩,⟨Z1945,(R Z5659 u117 117),Z1945,Z1945⟩,⟨(R u62 Z2789 62),Z6529,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3862,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R (R Z7736 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5150 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5694 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6596 u52 52) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z268,(R (R (R Z4420 u63 63) u93 93) u127 127),Z268,Z268⟩,⟨(R Z1231 u84 84),Z5270,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2212,(R Z5783 u117 117),Z2212,Z2212⟩,⟨Z3124,Z6835,Z3124,Z3124⟩⟩,⟨⟨(R u12 Z455 12),(R Z4914 u84 84),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u1 Z1674 1),(R Z5474 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2313,Z5918,Z2313,Z2313⟩,⟨Z3458,(R (R Z6990 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5017 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1820,Z5587,Z1820,Z1820⟩,⟨(R Z2556 u117 117),Z6252,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3719,Z7245,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4176 u84 84) u117 117),(R Z7763 u28 28),(R u65 Z32 65)⟩,⟨Z1105,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨Z2042,Z5715,Z2042,Z2042⟩,⟨(R (R Z2929 u104 104) u116 116),Z6672,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R (R Z5297 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2236,(R (R Z5810 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u126 Z3207 126),(R Z6858 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4952 u91 91) u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1725,(R (R Z5499 u91 91) u117 117),Z1725,Z1725⟩,⟨(R u126 Z2386 126),Z6008,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3528,(R Z7043 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z5040,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1859,Z5614,Z1859,Z1859⟩,⟨Z2632,Z6424,Z2632,Z2632⟩,⟨Z3780,(R Z7278 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4252 u63 63) u127 127),(R (R Z7792 u52 52) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1145 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z5739 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),Z6725,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4631 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1510 62),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2252 12),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3328,Z6894,Z3328,Z3328⟩⟩,⟨⟨Z606,(R Z4976 u93 93),Z606,Z606⟩,⟨Z1755,(R Z5522 u93 93),Z1755,Z1755⟩,⟨Z2432,Z6092,Z2432,Z2432⟩,⟨Z3614,(R (R Z7116 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5643 u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2738,Z6484,Z2738,Z2738⟩,⟨Z3829,(R (R Z7592 u28 28) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4366 u63 63) u91 91) u127 127),(R (R (R Z7844 u52 52) u104 104) u116 116),(R Z189 u76 76)⟩,⟨Z1193,(R (R Z5246 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2173,Z5759,Z2173,Z2173⟩,⟨(R u121 Z3047 121),Z6757,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R (R Z4692 u63 63) u127 127),Z387,Z387⟩,⟨Z1608,(R Z5451 u91 91),Z1608,Z1608⟩,⟨Z2276,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2276,Z2276⟩,⟨Z3385,Z6923,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z663 16),Z4992,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1791,(R (R Z5559 u93 93) u109 109),Z1791,Z1791⟩,⟨(R Z2501 u104 104),Z6172,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3665,(R (R Z7170 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R Z966 u84 84),(R Z5128 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,Z5663,Z1955,Z1955⟩,⟨(R u126 Z2812 126),(R Z6548 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3868,(R (R Z7687 u52 52) u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u117 117),(R Z7742 u28 28),(R u65 Z20 65)⟩,⟨Z1078,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1078,Z1078⟩,⟨(R u7 Z1995 7),Z5700,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6620,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z288,(R (R Z4466 u63 63) u127 127),Z288,Z288⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R (R Z5787 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u62 Z3181 62),(R (R Z6843 u28 28) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4922 u91 91),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1694 65),(R (R (R Z5480 u63 63) u91 91) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2320,Z5956,Z2320,Z2320⟩,⟨Z3472,(R Z6997 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z5022,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,Z5592,Z1827,Z1827⟩,⟨(R (R Z2582 u18 18) u52 52),Z6268,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3737,(R (R Z7252 u28 28) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u82 Z1114 82),(R Z5190 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2052,(R (R Z5724 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u57 Z2940 57),(R Z6688 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4564,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1449,(R (R Z5302 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2240,(R (R Z5815 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u126 Z3303 126),(R Z6869 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4959 u91 91),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1735,(R Z5506 u91 91),Z1735,Z1735⟩,⟨(R u126 Z2393 126),(R (R Z6024 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),Z5048,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5618,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2658,Z6440,Z2658,Z2658⟩,⟨Z3787,(R (R Z7288 u52 52) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4328 u91 91),(R (R Z7801 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5232 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),(R Z5743 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6732,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4644 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,(R (R Z5429 u91 91) u93 93),Z1553,Z1553⟩,⟨Z2256,(R (R Z5842 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3339,(R (R Z6899 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z621,Z4980,Z621,Z621⟩,⟨Z1760,(R (R Z5528 u93 93) u117 117),Z1760,Z1760⟩,⟨(R (R Z2450 u109 109) u127 127),Z6104,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3632,(R Z7133 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5650,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2772,Z6500,Z2772,Z2772⟩,⟨Z3837,(R (R Z7621 u52 52) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4380 u93 93),Z7850,(R (R Z193 u76 76) u84 84)⟩,⟨Z1201,(R Z5254 u117 117),Z1201,Z1201⟩,⟨(R Z2185 u122 122),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6761,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4707 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1637,(R Z5457 u91 91),Z1637,Z1637⟩,⟨Z2285,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2285,Z2285⟩,⟨Z3415,Z6928,Z3415,Z3415⟩⟩,⟨⟨(R u16 Z667 16),Z4999,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1797,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1797,Z1797⟩,⟨(R (R Z2505 u80 80) u104 104),Z6200,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3677,(R Z7178 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5135 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1968,(R Z5668 u117 117),Z1968,Z1968⟩,⟨(R u126 Z2818 126),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3876,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4117 u63 63) u127 127),(R (R Z7749 u28 28) u104 104),(R u65 Z24 65)⟩,⟨Z1090,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1090,Z1090⟩,⟨(R u71 Z2018 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z6640,Z2888,Z2888⟩⟩,⟨⟨Z293,Z4475,Z293,Z293⟩,⟨(R u90 Z1317 90),Z5279,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2223,(R (R Z5792 u109 109) u117 117),Z2223,Z2223⟩,⟨(R u62 Z3192 62),(R Z6847 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4926,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2356 62),Z5968,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3505,Z7023,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5028 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z5601,Z1836,Z1836⟩,⟨(R u82 Z2596 82),Z6284,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3756,(R Z7256 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4204,(R Z7777 u104 104),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R Z5209 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2056,(R Z5730 u109 109),Z2056,Z2056⟩,⟨(R u57 Z2946 57),Z6708,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4588 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1459,(R Z5307 u117 117),Z1459,Z1459⟩,⟨Z2244,(R (R Z5819 u109 109) u117 117),Z2244,Z2244⟩,⟨Z3317,(R (R Z6881 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1744,(R (R Z5513 u93 93) u109 109),Z1744,Z1744⟩,⟨Z2402,Z6040,Z2402,Z2402⟩,⟨Z3579,Z7056,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z830 1),Z5054,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,(R (R Z5624 u63 63) u127 127),Z1879,Z1879⟩,⟨(R Z2663 u116 116),Z6452,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3805,(R Z7333 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4338 u91 91) u109 109),(R (R Z7821 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z5237,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2147,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2147,Z2147⟩,⟨Z3018,(R Z6743 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R Z4660 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1577 u63 63),(R Z5436 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u12 Z2260 12),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3372,Z6909,Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),Z4984,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1764,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1764,Z1764⟩,⟨Z2454,Z6124,Z2454,Z2454⟩,⟨Z3645,(R (R Z7143 u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z917,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z917,Z917⟩,⟨Z1926,(R Z5655 u109 109),Z1926,Z1926⟩,⟨(R u62 Z2781 62),(R Z6516 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,(R (R Z7632 u52 52) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4393 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1207,(R Z5260 u109 109),Z1207,Z1207⟩,⟨Z2189,Z5771,Z2189,Z2189⟩,⟨Z3104,(R Z6808 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4726 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1654 u94 94),(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2293 u76 76),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3437,Z6974,Z3437,Z3437⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5005,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1808,(R (R Z5573 u93 93) u117 117),Z1808,Z1808⟩,⟨(R u57 Z2512 57),(R Z6216 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,Z7224,Z3707,Z3707⟩⟩,⟨⟨Z1023,(R Z5139 u84 84),Z1023,Z1023⟩,⟨(R Z1973 u104 104),(R Z5676 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2828,Z6576,Z2828,Z2828⟩,⟨Z3881,Z7704,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4074,Z7729,(R u1 Z7 1)⟩,⟨Z1047,(R Z5146 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u63 63),Z6588,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z247,(R Z4416 u93 93),Z247,Z247⟩,⟨Z1228,Z5265,Z1228,Z1228⟩,⟨Z2206,(R (R Z5778 u63 63) u127 127),Z2206,Z2206⟩,⟨(R Z3120 u122 122),(R (R Z6827 u52 52) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z440,(R (R Z4907 u84 84) u93 93),Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z5471 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2306,Z5902,Z2306,Z2306⟩,⟨Z3447,Z6984,Z3447,Z3447⟩⟩,⟨⟨Z705,Z5012,Z705,Z705⟩,⟨Z1817,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1817,Z1817⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,(R Z7238 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4154 u84 84),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R Z1101 u18 18),(R Z5176 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2024 u104 104),Z5710,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2926 u116 116),Z6660,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z298,Z4528,Z298,Z298⟩,⟨Z1358,(R Z5294 u117 117),Z1358,Z1358⟩,⟨Z2232,(R Z5803 u117 117),Z2232,Z2232⟩,⟨(R u126 Z3198 126),Z6853,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4934,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1713,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1713,Z1713⟩,⟨(R u62 Z2365 62),Z5996,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,(R (R Z7036 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1846,Z5608,Z1846,Z1846⟩,⟨Z2626,(R Z6412 u28 28),Z2626,Z2626⟩,⟨Z3775,Z7266,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R (R (R Z7789 u52 52) u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5220 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z5736,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),Z6720,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4618 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1472,(R (R Z5312 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u12 Z2249 12),(R Z5829 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3322,Z6889,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z4972 u93 93),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1752,(R Z5519 u93 93),Z1752,Z1752⟩,⟨Z2423,Z6076,Z2423,Z2423⟩,⟨Z3596,Z7067,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5635,Z1895,Z1895⟩,⟨Z2731,Z6472,Z2731,Z2731⟩,⟨Z3826,(R Z7378 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4359 u91 91),(R (R (R Z7835 u52 52) u104 104) u116 116),(R u12 Z161 12)⟩,⟨(R u71 Z1175 71),Z5242,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,Z5754,Z2162,Z2162⟩,⟨(R u57 Z3033 57),Z6753,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4689 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5446 u91 91) u109 109),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2271,(R (R Z5856 u63 63) u127 127),Z2271,Z2271⟩,⟨Z3380,Z6920,Z3380,Z3380⟩⟩,⟨⟨(R u16 Z653 16),Z4989,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1788,(R Z5552 u93 93),Z1788,Z1788⟩,⟨(R u16 Z2472 16),(R Z6152 u104 104),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3656,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z942,(R Z5125 u84 84),Z942,Z942⟩,⟨Z1946,Z5660,Z1946,Z1946⟩,⟨(R u62 Z2790 62),Z6532,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,Z7654,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4090 u109 109),(R Z7737 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5151 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5695,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u117 117),Z6600,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z269,Z4423,Z269,Z269⟩,⟨(R Z1233 u84 84),Z5271,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2213,(R Z5784 u117 117),Z2213,Z2213⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6837 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4917 u84 84) u117 117),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u1 Z1675 1),(R Z5475 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2316,Z5926,Z2316,Z2316⟩,⟨Z3469,(R Z6993 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5019,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1822,Z5588,Z1822,Z1822⟩,⟨Z2560,(R Z6256 u28 28),Z2560,Z2560⟩,⟨Z3722,(R (R Z7246 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4180 u84 84),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u82 Z1108 82),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2043,(R (R Z5716 u63 63) u127 127),Z2043,Z2043⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6676 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4550 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R Z5299 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2237,(R Z5811 u117 117),Z2237,Z2237⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6861 u52 52) u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4953 u91 91),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1726,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2388 126),(R Z6012 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,Z7044,Z3531,Z3531⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5041 u63 63) u127 127),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5615,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2635 u52 52),Z6428,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,(R (R Z7281 u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4313 u91 91) u93 93),Z7793,(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5229 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z5740,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z6726 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R (R Z4636 u109 109) u117 117),Z334,Z334⟩,⟨(R u62 Z1515 62),(R (R Z5424 u91 91) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2253,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2253,Z2253⟩,⟨Z3333,Z6895,Z3333,Z3333⟩⟩,⟨⟨Z609,(R Z4977 u93 93),Z609,Z609⟩,⟨Z1756,(R Z5523 u93 93),Z1756,Z1756⟩,⟨Z2434,(R (R Z6096 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3615,(R (R Z7126 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z5099 u84 84) u91 91),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1919 u109 109),(R (R Z5646 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2740,(R (R Z6488 u52 52) u116 116),Z2740,Z2740⟩,⟨Z3830,(R Z7593 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R (R Z7846 u52 52) u104 104) u116 116),(R Z190 u84 84)⟩,⟨Z1195,Z5247,Z1195,Z1195⟩,⟨Z2175,(R (R Z5760 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u121 Z3058 121),Z6758,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4696 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u16 Z1609 16),(R Z5452 u91 91),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2279,(R (R Z5861 u63 63) u127 127),Z2279,Z2279⟩,⟨Z3386,Z6924,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z664 16),Z4993,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1793,(R (R Z5561 u93 93) u109 109),Z1793,Z1793⟩,⟨(R (R Z2502 u80 80) u104 104),Z6184,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3672,Z7171,Z3672,Z3672⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5131 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1956,(R Z5664 u109 109),Z1956,Z1956⟩,⟨(R u126 Z2813 126),(R (R Z6552 u28 28) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3873,(R Z7688 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R (R Z7743 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5157 u84 84) u109 109),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6628,Z2878,Z2878⟩⟩,⟨⟨Z289,(R (R Z4467 u63 63) u127 127),Z289,Z289⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5276 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2220,(R (R Z5788 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u62 Z3182 62),(R Z6844 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4923 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1695 65),(R (R Z5482 u91 91) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,Z5959,Z2348,Z2348⟩,⟨Z3475,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z722 7),Z5023,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,(R Z5594 u117 117),Z1829,Z1829⟩,⟨(R (R Z2584 u18 18) u52 52),Z6272,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3738,(R Z7253 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u93 93),Z7772,(R u1 Z37 1)⟩,⟨(R u82 Z1115 82),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2053,(R Z5725 u109 109),Z2053,Z2053⟩,⟨(R u57 Z2942 57),Z6692,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4576 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1450,(R Z5303 u117 117),Z1450,Z1450⟩,⟨Z2241,(R (R Z5816 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u126 Z3304 126),(R (R Z6872 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4960 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1740,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1740,Z1740⟩,⟨(R u126 Z2394 126),Z6028,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3551,Z7050,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5050 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5619,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2660 u116 116),(R (R Z6443 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3789,Z7289,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4330 u91 91),(R Z7808 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5233 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R (R Z5746 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6737,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1554,(R (R (R (R Z5430 u63 63) u91 91) u93 93) u127 127),Z1554,Z1554⟩,⟨(R u12 Z2257 12),Z5845,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨Z623,Z4981,Z623,Z623⟩,⟨Z1761,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1761,Z1761⟩,⟨(R (R Z2451 u109 109) u127 127),Z6107,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3633,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u82 Z909 82),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5651 u63 63) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2774 62),Z6504,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3840,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4382 u93 93),(R (R Z7851 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,Z5255,Z1203,Z1203⟩,⟨(R Z2186 u122 122),Z5768,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6762 u52 52) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4716 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1639,(R Z5458 u91 91),Z1639,Z1639⟩,⟨(R Z2290 u76 76),(R (R Z5867 u63 63) u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3425,Z6965,Z3425,Z3425⟩⟩,⟨⟨Z677,Z5000,Z677,Z677⟩,⟨Z1799,(R (R Z5568 u93 93) u117 117),Z1799,Z1799⟩,⟨(R (R Z2506 u80 80) u104 104),Z6204,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3689,(R Z7217 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5136 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨(R Z2821 u117 117),(R Z6568 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3877,(R Z7696 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4118 u63 63) u127 127),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R Z1097 u18 18),(R (R Z5169 u84 84) u109 109),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2019 71),Z5705,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6644,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z294,Z4491,Z294,Z294⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5284 u63 63) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2224,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2224,Z2224⟩,⟨(R u62 Z3193 62),Z6848,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4929 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5488 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2358 62),Z5980,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,(R (R Z7025 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z746 71),(R Z5029 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u52 52),Z5602,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u82 Z2605 82),(R (R Z6288 u52 52) u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3759,Z7258,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,Z7778,(R u65 Z62 65)⟩,⟨Z1129,(R Z5211 u91 91),Z1129,Z1129⟩,⟨Z2083,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R (R Z6712 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,(R Z5308 u117 117),Z1461,Z1461⟩,⟨Z2245,(R Z5820 u109 109),Z2245,Z2245⟩,⟨Z3318,Z6882,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z555 12),(R Z4966 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1746,(R Z5515 u93 93),Z1746,Z1746⟩,⟨Z2403,Z6052,Z2403,Z2403⟩,⟨Z3589,Z7059,Z3589,Z3589⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5055 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1885,(R Z5625 u109 109),Z1885,Z1885⟩,⟨(R Z2664 u116 116),(R Z6456 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3806,(R Z7356 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4340 u91 91) u109 109),(R (R (R Z7825 u52 52) u104 104) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z5238,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z5750,Z2157,Z2157⟩,⟨(R u57 Z3020 57),Z6744,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4669 u63 63) u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1579 u63 63),(R (R (R Z5442 u63 63) u91 91) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2261 12),Z5850,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3373,Z6911,Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4985,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1765,(R Z5544 u93 93),Z1765,Z1765⟩,⟨Z2456,Z6128,Z2456,Z2456⟩,⟨Z3649,Z7146,Z3649,Z3649⟩⟩,⟨⟨Z922,(R Z5117 u84 84),Z922,Z922⟩,⟨Z1928,Z5656,Z1928,Z1928⟩,⟨(R u62 Z2783 62),Z6520,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3859,(R Z7646 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1217,Z5261,Z1217,Z1217⟩,⟨Z2194,Z5772,Z2194,Z2194⟩,⟨Z3107,(R Z6813 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4730 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5466 u91 91),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2294 u76 76),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3439,Z6975,Z3439,Z3439⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5006,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1813,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1813,Z1813⟩,⟨(R u57 Z2518 57),Z6220,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,(R (R Z7225 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z1032,(R Z5141 u84 84),Z1032,Z1032⟩,⟨(R Z1974 u104 104),Z5678,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2829,Z6580,Z2829,Z2829⟩,⟨(R Z4062 u91 91),Z7714,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4082,(R (R Z7732 u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z1049,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z5691,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,Z6592,Z2857,Z2857⟩⟩,⟨⟨Z259,(R (R (R Z4418 u63 63) u93 93) u127 127),Z259,Z259⟩,⟨(R Z1229 u84 84),Z5266,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,Z5780,Z2207,Z2207⟩,⟨(R (R Z3121 u116 116) u122 122),Z6828,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4908 u84 84),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u1 Z1669 1),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2308,Z5906,Z2308,Z2308⟩,⟨Z3451,Z6985,Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5013 u109 109),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1818,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2547 121),Z6245,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,Z7241,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4171 u84 84),(R (R Z7759 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R Z1102 u18 18),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2036,Z5712,Z2036,Z2036⟩,⟨(R (R Z2927 u104 104) u116 116),Z6664,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4532,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1359,Z5295,Z1359,Z1359⟩,⟨Z2233,Z5804,Z2233,Z2233⟩,⟨(R u126 Z3201 126),(R (R Z6854 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z519,Z4935,Z519,Z519⟩,⟨Z1723,(R (R Z5495 u91 91) u117 117),Z1723,Z1723⟩,⟨(R u62 Z2367 62),Z6000,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3522,Z7037,Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z5036,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1848,Z5610,Z1848,Z1848⟩,⟨Z2630,Z6416,Z2630,Z2630⟩,⟨Z3776,(R Z7267 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4250 u63 63) u127 127),(R Z7790 u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1141 7),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),Z6723,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4620 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1504 62),(R (R Z5418 u91 91) u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2250,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2250,Z2250⟩,⟨Z3323,Z6892,Z3323,Z3323⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4973 u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1753,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1753,Z1753⟩,⟨(R Z2425 u63 63),Z6080,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3610,(R (R Z7105 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5069 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R (R Z5637 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2732,(R Z6476 u104 104),Z2732,Z2732⟩,⟨Z3827,Z7572,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z164,(R Z4360 u91 91),(R (R Z7838 u52 52) u116 116),Z164⟩,⟨Z1177,Z5244,Z1177,Z1177⟩,⟨Z2164,Z5755,Z2164,Z2164⟩,⟨(R u57 Z3034 57),(R Z6754 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4690 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5447 u91 91),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2273,(R Z5857 u117 117),Z2273,Z2273⟩,⟨Z3382,Z6921,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4990 u63 63) u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1789,(R Z5553 u93 93),Z1789,Z1789⟩,⟨(R Z2475 u64 64),Z6160,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3658,(R (R Z7168 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z943,(R (R (R Z5126 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨Z1948,Z5661,Z1948,Z1948⟩,⟨(R u62 Z2792 62),(R Z6536 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3864,(R (R Z7671 u52 52) u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u109 109),(R Z7738 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5153 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5696,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6604,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4452,Z270,Z270⟩,⟨(R Z1234 u84 84),(R Z5273 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2216,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2216,Z2216⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4919 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1689 65),(R (R Z5477 u91 91) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2318,Z5930,Z2318,Z2318⟩,⟨Z3470,(R Z6995 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5020 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z5589,Z1823,Z1823⟩,⟨Z2566,Z6260,Z2566,Z2566⟩,⟨Z3733,(R Z7248 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u82 Z1109 82),(R (R Z5187 u84 84) u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2044,Z5718,Z2044,Z2044⟩,⟨(R u57 Z2938 57),(R Z6680 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4554,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1433 90),Z5300,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2238,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2238,Z2238⟩,⟨(R u126 Z3301 126),(R Z6864 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4955 u91 91),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1729,(R (R Z5503 u91 91) u117 117),Z1729,Z1729⟩,⟨(R u126 Z2390 126),Z6016,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,Z7046,Z3534,Z3534⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5046 u63 63) u127 127),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1866 u104 104),(R (R Z5616 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2637 u52 52),(R Z6432 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3783,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4316 u91 91) u93 93),(R (R Z7794 u52 52) u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1148 7),(R Z5230 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),(R (R Z6729 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4640 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1516 62),(R (R Z5426 u91 91) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2254,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2254,Z2254⟩,⟨Z3335,(R Z6896 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z615,(R (R (R Z4978 u63 63) u93 93) u127 127),Z615,Z615⟩,⟨Z1758,(R (R Z5524 u93 93) u109 109),Z1758,Z1758⟩,⟨(R (R Z2448 u109 109) u127 127),Z6100,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3619,(R Z7128 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1920 u117 117),(R Z5647 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2743,Z6492,Z2743,Z2743⟩,⟨Z3833,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4368 u63 63) u91 91) u127 127),(R (R (R Z7848 u52 52) u104 104) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1197,Z5248,Z1197,Z1197⟩,⟨Z2177,(R Z5761 u109 109),Z2177,Z2177⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6759 u104 104),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4700,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u16 Z1614 16),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2280,(R (R Z5862 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z665 16),(R Z4994 u109 109),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1794,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1794,Z1794⟩,⟨(R Z2503 u80 80),Z6188,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3674,(R (R Z7172 u52 52) u116 116),Z3674,Z3674⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5132 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1957,Z5665,Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R Z6556 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3874,(R (R Z7692 u28 28) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z1084,(R (R Z5161 u84 84) u117 117),Z1084,Z1084⟩,⟨(R u7 Z1997 7),(R Z5702 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2881,Z6632,Z2881,Z2881⟩⟩,⟨⟨Z290,(R (R Z4468 u63 63) u127 127),Z290,Z290⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5277 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2221,(R Z5789 u109 109),Z2221,Z2221⟩,⟨(R u62 Z3183 62),(R Z6845 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z484,Z4924,Z484,Z484⟩,⟨(R u65 Z1698 65),(R (R Z5483 u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2351 62),Z5960,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,(R (R Z7007 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),Z5026,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z5595,Z1831,Z1831⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6276 u104 104),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3753,(R Z7254 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4201,(R (R Z7774 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z1118,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨Z2054,(R Z5726 u109 109),Z2054,Z2054⟩,⟨(R u57 Z2943 57),Z6700,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4582,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1455,Z5304,Z1455,Z1455⟩,⟨Z2242,(R Z5817 u109 109),Z2242,Z2242⟩,⟨(R u126 Z3305 126),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4963 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1741,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1741,Z1741⟩,⟨(R Z2396 u109 109),Z6032,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3572,(R (R Z7051 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z827 1),(R Z5051 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨(R Z2661 u116 116),(R (R Z6444 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3801,(R (R Z7292 u52 52) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4332 u91 91),(R (R (R Z7810 u52 52) u104 104) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,(R Z5747 u117 117),Z2141,Z2141⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1564,(R Z5431 u91 91),Z1564,Z1564⟩,⟨(R u12 Z2258 12),(R (R Z5846 u63 63) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3352,Z6901,Z3352,Z3352⟩⟩,⟨⟨Z625,Z4982,Z625,Z625⟩,⟨Z1762,(R Z5537 u93 93),Z1762,Z1762⟩,⟨(R Z2452 u127 127),Z6108,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3642,Z7141,Z3642,Z3642⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5112 u84 84) u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1924,(R (R Z5652 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z6508,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3841,(R (R Z7628 u52 52) u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4390 u93 93) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1205,(R (R Z5257 u63 63) u127 127),Z1205,Z1205⟩,⟨(R Z2187 u122 122),Z5769,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6763,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1650,(R Z5459 u91 91),Z1650,Z1650⟩,⟨(R Z2291 u76 76),(R (R Z5868 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3427,(R (R Z6969 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z683,(R (R Z5001 u63 63) u127 127),Z683,Z683⟩,⟨Z1802,(R Z5569 u93 93),Z1802,Z1802⟩,⟨Z2507,Z6208,Z2507,Z2507⟩,⟨Z3690,(R Z7222 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1971 u104 104),(R (R Z5671 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2825,Z6572,Z2825,Z2825⟩,⟨Z3878,(R Z7700 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4119 u63 63) u127 127),(R Z7753 u28 28),(R u65 Z26 65)⟩,⟨(R Z1098 u18 18),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2021 71),(R (R Z5706 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6648 u52 52) u116 116),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4510 u63 63) u127 127),Z295,Z295⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5288 u109 109) u117 117),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2225,Z5796,Z2225,Z2225⟩,⟨(R (R u62 Z3194 62) u64 64),Z6849,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z493,Z4930,Z493,Z493⟩,⟨(R u65 Z1704 65),(R Z5489 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2360 62),Z5984,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3512,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),(R Z5030 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1842 u52 52),Z5603,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6292,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3760,Z7261,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4207,Z7779,(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z5216 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5732,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6713,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4595,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1464,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1464,Z1464⟩,⟨(R u12 Z2246 12),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3319,(R (R Z6883 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4967 u93 93),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1749,(R Z5516 u93 93),Z1749,Z1749⟩,⟨Z2405,Z6056,Z2405,Z2405⟩,⟨Z3591,Z7061,Z3591,Z3591⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5056 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1888,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1888,Z1888⟩,⟨Z2665,Z6460,Z2665,Z2665⟩,⟨Z3823,(R (R Z7357 u28 28) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4344 u91 91),(R (R Z7828 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5239 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,(R (R Z5751 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u57 Z3021 57),Z6745,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4670 u63 63) u127 127),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z5443 u91 91),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u12 Z2262 12),(R (R Z5851 u63 63) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3375,(R Z6912 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4986,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1773,(R (R Z5547 u93 93) u117 117),Z1773,Z1773⟩,⟨Z2459,Z6136,Z2459,Z2459⟩,⟨Z3651,(R Z7147 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z926,(R (R Z5119 u84 84) u109 109),Z926,Z926⟩,⟨Z1931,Z5657,Z1931,Z1931⟩,⟨(R u62 Z2786 62),Z6524,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3860,(R (R Z7647 u28 28) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4400 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5262,Z1222,Z1222⟩,⟨Z2196,(R (R Z5773 u63 63) u127 127),Z2196,Z2196⟩,⟨Z3116,Z6815,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4731 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5467 u91 91),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2297,(R (R Z5872 u63 63) u127 127),Z2297,Z2297⟩,⟨Z3443,Z6976,Z3443,Z3443⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5008 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1814,(R (R Z5577 u93 93) u117 117),Z1814,Z1814⟩,⟨(R u57 Z2525 57),Z6224,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3710,Z7232,Z3710,Z3710⟩⟩,⟨⟨Z1038,(R Z5142 u84 84),Z1038,Z1038⟩,⟨Z1975,(R (R Z5679 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2838,(R Z6581 u104 104),Z2838,Z2838⟩,⟨(R Z4064 u91 91),Z7715,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34829 ok34829)
