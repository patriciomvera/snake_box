import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33922 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 107764488994884) (lf 90117)) (node (lf 1035927981061849222) (lf 8412553052910864777244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153092) (lf 125351037190230) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 909391) (lf 127558247759880) (lf 909391) (lf 909391))) (node (node (lf 81000833945388945089052676) (lf 1116987274648551468) (lf 1071984267414585406) (lf 81000833945388945089052676)) (node (lf 11879694480) (lf 7527172396562072010796) (lf 11879694480) (lf 11879694480)) (node (lf 119311307530437) (lf 1130512367516958732) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 7453376395475658784780) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182981046450943836164) (lf 136348502524010) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094124077) (lf 8412670160794827784246) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 1130534359494672422) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 972878684648833046) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 13422510152) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 136347495645248) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497435301) (lf 972858889278226440) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490125) (lf 7969885240535582031904) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 12214255627) (lf 999907980739330118) (lf 1335431)) (node (lf 6862972516324592599178) (lf 7822338307344378200092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1117018059967332442) (lf 130305886822541) (lf 130305886822541)) (node (lf 3014766) (lf 8781316788803793485836) (lf 3014766) (lf 3014766))) (node (node (lf 385035) (lf 102260621656075) (lf 385035) (lf 385035)) (node (lf 12013838485) (lf 8265096202707324796972) (lf 12013838485) (lf 12013838485)) (node (lf 48934106488855) (lf 138000521674774) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711431637323710524) (lf 7453178241490100633620) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 819742003734659206) (lf 100067101294636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 860289795624386718) (lf 102260353269818) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15034212558) (lf 138003608895582) (lf 15034212558) (lf 15034212558)) (node (lf 3244321) (lf 7305631313796454940698) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808796176) (lf 123159530176596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 9150539933640156676168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 855771894291628040) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178845) (lf 127555161325604) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 127556101013566) (lf 4630618117)) (node (lf 130303739125901) (lf 85769021210652) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 138004682154094) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 8191048000041778364428) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 918844280247222283) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297584173128) (lf 1130514567479771162) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 17249018081) (lf 1044939577087213588) (lf 17249018081) (lf 17249018081))) (node (node (lf 837756402579759242) (lf 112162400469046) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 6644359235) (lf 1026922976333479994) (lf 6644359235) (lf 6644359235)) (node (lf 17248821471) (lf 999906877268279364) (lf 17248821471) (lf 17248821471)) (node (lf 3522861) (lf 8781505947684724785178) (lf 3522861) (lf 3522861))) (node (node (lf 6644129827) (lf 125359358771296) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 954875278302806092) (lf 13490512069) (lf 13490512069)) (node (lf 136355080093924) (lf 104465416306696) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424615) (lf 127555161341990) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 85767946993675) (lf 1071978769453793374) (lf 1630343)) (node (lf 7449600047) (lf 819749697295401004) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 138003205521416) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 7969759128750899150860) (lf 974935) (lf 974935))) (node (node (lf 3422724115) (lf 7114244107) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 954863182198341686) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1130496975964553252) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 792723704437309462) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 126456320278586) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021443) (lf 116554004594752) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 138004683096174) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 882802294725836832) (lf 3506497) (lf 3506497))) (node (node (lf 11611185285) (lf 774704903854850076) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 1008922871206690900) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 891817184522125320) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 1044957170481479718) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 15570763952) (lf 286731)) (node (lf 19864535048) (lf 918820090991345692) (lf 19864535048) (lf 19864535048)) (node (lf 13758980293) (lf 1026943867054456918) (lf 13758980293) (lf 13758980293)) (node (lf 61030076833839) (lf 5903624713299868942348) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479093893) (lf 100059853537291) (lf 8191327254005001420868) (lf 112710479093893)) (node (lf 11289668611578869858322) (lf 8265042159511796252716) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 117112149942421) (lf 1130485979774369812) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956185273) (lf 1044946173620207628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670547) (lf 102265050841116) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009373) (lf 1008906378532306998) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130512369530224682) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 7969849206241004863510) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 13422641224) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1117018059967332416) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062975421309026468) (lf 101165136265224) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473749) (lf 1044957170078826528) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 12483387450) (lf 127556906254410) (lf 1597579)) (node (lf 837765199679471754) (lf 8486421093999130017820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 7231799293808627335180) (lf 958547) (lf 958547))) (node (node (lf 1187979) (lf 102261695397899) (lf 1187979) (lf 1187979)) (node (lf 101167016476820) (lf 9150539918246993887276) (lf 101167016476820) (lf 101167016476820)) (node (lf 103367511432038939215151174) (lf 1130512368188047382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105581) (lf 7010483405318030360596) (lf 2105581) (lf 2105581))) (node (node (lf 819742003734659206) (lf 112161729380396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 1035930175722225722) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269275294) (lf 104465953628222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 828753601236353050) (lf 3309863) (lf 3309863))) (node (node (lf 123705863938193) (lf 136353669906516) (lf 123705863938193) (lf 123705863938193)) (node (lf 927851487757353094) (lf 1035937872303800392) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805189808295) (lf 101166210138120) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 8191210142822503530532) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 972885284000301124) (lf 13221601413)) (node (lf 130303739076749) (lf 85769021243420) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101190349) (lf 137999044263944) (lf 15101190349) (lf 15101190349)) (node (lf 1859763) (lf 7231844329804901122060) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 112156226453515) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 1116987273641803820) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 1130493677161185312) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 7969885233938512265236) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 125356540198966) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1035930175990972474) (lf 13624713411) (lf 13624713411)) (node (lf 17248821465) (lf 1130522267014070342) (lf 17248821465) (lf 17248821465)) (node (lf 3359035) (lf 8191246166121964421146) (lf 3359035) (lf 3359035))) (node (node (lf 15235063971) (lf 126459138850916) (lf 15235063971) (lf 15235063971)) (node (lf 15638012103) (lf 1026932871938097228) (lf 15638012103) (lf 15638012103)) (node (lf 136355080077512) (lf 118759067680776) (lf 136355080077512) (lf 136355080077512)) (node (lf 3441003) (lf 891813892429758502) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1138699) (lf 837764092583575563) (lf 8191237178713918963774) (lf 1138699)) (node (lf 16040468655) (lf 8264979109117012951084) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 138004682096648) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 855780695619387404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 123154631229530) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 1026920777310011446) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765561280206010400794) (lf 1130512369127571492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178765) (lf 7231871356900223533078) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 13690830912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 1035944469373550656) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 96766418583560) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 855785095008075808) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 774704904928591900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1117009263874195540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 892973) (lf 1071961172301299720) (lf 892973) (lf 892973)) (node (lf 3424633) (lf 855780697632653354) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 972881984928546878) (lf 548899)) (node (lf 58827831877675) (lf 1008892084880932892) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 126450951569494) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902862) (lf 792714907673067532) (lf 16040902862) (lf 16040902862))) (node (node (lf 7526974222789667537028) (lf 100061329932299) (lf 1044946177512521798) (lf 7526974222789667537028)) (node (lf 1466515) (lf 918828888023990316) (lf 1466515) (lf 1466515)) (node (lf 121510330671253) (lf 1130507970007253012) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315186360) (lf 5682272796012252938260) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295474325) (lf 116558702215196) (lf 14295474325) (lf 14295474325)) (node (lf 4362592315) (lf 1116992771199811638) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 8191237156723686408214) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 13690945612) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 918844281186779208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 972859988789870600) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277145) (lf 7010528450110397169700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 13422362635) (lf 127558248431710) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 8265096193911231774748) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449862223) (lf 1035953265735155812) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 112155286831115) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 94565114232876) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 1130491477735243802) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986864223) (lf 8191075026037589147668) (lf 7986864223) (lf 7986864223))) (node (node (lf 85231410240267290920763402) (lf 123156845821996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047702560) (lf 8265060181606887161914) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690018337) (lf 1130514569895690302) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 7010528444612839030810) (lf 3162411) (lf 3162411))) (node (node (lf 123156108132496) (lf 15435874390) (lf 123156108132496) (lf 123156108132496)) (node (lf 1035941177349128326) (lf 1117002666804461640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 1071947978161569800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375461) (lf 1044953871812329508) (lf 3375461) (lf 3375461)))) (node (node (node (lf 882795696851353733) (lf 1138794) (lf 999907981276201030) (lf 882795696851353733)) (node (lf 1062944631225090188) (lf 1035913683316555804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101173905) (lf 138000118136840) (lf 15101173905) (lf 15101173905)) (node (lf 958565) (lf 828753600296828940) (lf 958565) (lf 958565))) (node (node (lf 11879456909) (lf 112157300195339) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 837769592020877366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866671304) (lf 138001058627616) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260675) (lf 5903651740395191353366) (lf 3260675) (lf 3260675))) (node (node (lf 51129237069837) (lf 12482773050) (lf 51129237069837) (lf 51129237069837)) (node (lf 14161600707) (lf 1008916274136809536) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 999910175803162698) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 7305649331493499338784) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 136354877866086) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906181) (lf 1035940071327088716) (lf 128107668906181) (lf 128107668906181)) (node (lf 13355938164705535475786) (lf 104465953177608) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3285391) (lf 127555698212902) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 94567060389932) (lf 8191246185913173721150) (lf 614411)) (node (lf 12819226791) (lf 918828887084367916) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1130491476795719692) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 972874285931233292) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 9329000538) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 900819987072614454) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 1130496976098770982) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 891809493309505558) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 15033172032) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 123151745466432) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604257418382180388) (lf 127552744161288) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260743) (lf 1071957877122252832) (lf 3260743) (lf 3260743))) (node (node (lf 6912663591) (lf 819740900128636956) (lf 6912663591) (lf 6912663591)) (node (lf 927853687049044106) (lf 116555346821204) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 1071964470836232200) (lf 15906676941) (lf 15906676941)) (node (lf 3539321) (lf 7453340383171314171946) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 891820490170613828) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 7527172387765978988572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480325) (lf 123152416637018) (lf 15906480325) (lf 15906480325)) (node (lf 131407076245678) (lf 7453151215494289850380) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139275) (lf 102258876825611) (lf 1071984267951456326) (lf 139275)) (node (lf 12550824099) (lf 918828889097732140) (lf 12550824099) (lf 12550824099)) (node (lf 990909030104334484) (lf 1130491477466808342) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056379) (lf 6272586620770541846548) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856606773254) (lf 125354795368476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341815) (lf 1026920777712959542) (lf 4228341815) (lf 4228341815)) (node (lf 6510338127) (lf 138001461411902) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 6125039693076896153626) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 13691076684) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 954873078205808712) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643239) (lf 101165404733448) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 882802294994272292) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 1106006) (lf 891817192172601406) (lf 2483101701)) (node (lf 97318390292621) (lf 9150539909450900865052) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 137998776573974) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 7231817308207136849932) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 123151745286155) (lf 1302663) (lf 1302663)) (node (lf 105015777091763) (lf 1035922479141044268) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 138000521707546) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640652382) (lf 7453250299084138692628) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 102815008792731) (lf 136350985551916) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 8265096210403906191418) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098144) (lf 138004280098878) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3375405) (lf 855785094605422618) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 15301640282) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 1117002666804592712) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659657) (lf 972870983906312200) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506533) (lf 101166882275366) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 819740897712504843) (lf 999917876880851032) (lf 319495)) (node (lf 4228243499) (lf 7822239236948668891180) (lf 4228243499) (lf 4228243499)) (node (lf 113263389507728) (lf 138001460477960) (lf 113263389507728) (lf 113263389507728)) (node (lf 8121147495) (lf 7010528436916257636364) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 123154362794070) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651826838) (lf 8486340043499488362550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554312) (lf 1130514567882424352) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3482023) (lf 7305631311597431685142) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397525) (lf 12482953274) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 1008918473160097856) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 127558247948382) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 7305658338692754096160) (lf 3375425) (lf 3375425))) (node (node (lf 6778363941) (lf 774704902110019612) (lf 6778363941) (lf 6778363941)) (node (lf 50033081294923) (lf 9150593979034708475980) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355938164155175485482) (lf 122058139484168) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457393) (lf 8191237165519779430438) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1663115) (lf 1008900880973791243) (lf 8191327250706466537534) (lf 1663115)) (node (lf 97318457409680) (lf 1008900880973955116) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974708232082422267924) (lf 96766419443724) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 206716307144792) (lf 7453340366678639755276) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14161240211) (lf 123154362876000) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 8265060179407863906358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 1071953478404653078) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 16643981376) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 123151745499200) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 96766955520008) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 1044939577892519968) (lf 3195211) (lf 3195211))) (node (node (lf 127005875298467) (lf 7379535384781250838556) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263322349706) (lf 9150593983432754987092) (lf 113263322349706) (lf 113263322349706)) (node (lf 1957999) (lf 972888576092618760) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 8781505956480817807402) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 108864000622662) (lf 155653)) (node (lf 1035927981531652230) (lf 8486340029205837201436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124504285601153036) (lf 126450683035734) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909359) (lf 130857453862920) (lf 909359) (lf 909359))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 8191246189211708604484) (lf 81000834017446539126980612)) (node (lf 11879678096) (lf 7822320301741961707564) (lf 11879678096) (lf 11879678096)) (node (lf 119311307530389) (lf 1130514566540247052) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775456441) (lf 7969885229540465754124) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243039678052057092) (lf 136348770959466) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4094124061) (lf 1008906378532274230) (lf 4094124061) (lf 4094124061)) (node (lf 105180088500219139439820828) (lf 138000521838634) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3227925) (lf 127555698081814) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 123158724870216) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 123152416636992) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062977070778040516) (lf 999880487445102600) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375445) (lf 1044943975939096608) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 12214951990) (lf 127556637818950) (lf 1597575)) (node (lf 783720904639398026) (lf 918820091662532636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 126450951569498) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3014764) (lf 5682272791614206427148) (lf 3014764) (lf 3014764))) (node (node (lf 647179) (lf 102263910252602) (lf 647179) (lf 647179)) (node (lf 12416491669) (lf 8412670155297269645356) (lf 12416491669) (lf 12416491669)) (node (lf 47834326425623) (lf 138001058545686) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105595) (lf 7969687075554907602964) (lf 2105595) (lf 2105595))) (node (node (lf 86871553228934) (lf 102266124582956) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015844192430) (lf 102260621705274) (lf 105015844192430) (lf 105015844192430)) (node (lf 123160269275294) (lf 15570698357) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277089) (lf 7969714100451206758426) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652048) (lf 125358553464916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007083520195) (lf 109957203279944) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 891800691847462920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 855785095276511268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 1071961177267748926) (lf 4630683653)) (node (lf 97318390243469) (lf 1008892084881145884) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 137998104625160) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 8781343810401557757964) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 954873077803057163) (lf 1695919) (lf 1695919)) (node (lf 135802505339063) (lf 1026915280154820652) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210438565960) (lf 1130525562596212762) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249009888) (lf 7305793440084505690132) (lf 17249009888) (lf 17249009888))) (node (node (lf 837755303000948874) (lf 116560447045686) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5570650179) (lf 1035930175722438714) (lf 5570650179) (lf 5570650179)) (node (lf 15101321377) (lf 1130525565414785092) (lf 15101321377) (lf 15101321377)) (node (lf 3277107) (lf 7305793443383040573466) (lf 3277107) (lf 3277107))) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 9150539935839179931724) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 107763951239176) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457383) (lf 1071953479478394918) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4899020805) (lf 1026906483658555403) (lf 130857454469230) (lf 4899020805)) (node (lf 11879702699) (lf 837764092986343468) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 138003608223752) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 8191120057635816423436) (lf 974903) (lf 974903))) (node (node (lf 1812127763) (lf 136348502523990) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399003) (lf 100061330014262) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287955625001034) (lf 138000521789476) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227913) (lf 7231862349700968775702) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 12483117114) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 116554273030208) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 666609712007053320) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 891809493980594208) (lf 3522881) (lf 3522881))) (node (node (lf 15369347237) (lf 8264916049926136627228) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 1026937269984608340) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742765) (lf 972881979022753800) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 8781650069469870669862) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 130854233178222) (lf 548875)) (node (lf 19864518664) (lf 954848888547180572) (lf 19864518664) (lf 19864518664)) (node (lf 14832738507) (lf 1035951066443415638) (lf 14832738507) (lf 14832738507)) (node (lf 7449960527) (lf 6051198665889813790732) (lf 7449960527) (lf 7449960527))) (node (node (lf 112711552835717) (lf 100064886784054) (lf 1044953873959813188) (lf 112711552835717)) (node (lf 1499315) (lf 8412616112101741101100) (lf 1499315) (lf 1499315)) (node (lf 121510599237829) (lf 1130491477332590612) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303956054201) (lf 8781559983183671934988) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14295408787) (lf 10469507100) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 1026920777310224438) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 8191210135125922136086) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 136352864600136) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 126450951569472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062977070777794724) (lf 855766396733407240) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490133) (lf 1071984265401319456) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 1105984) (lf 999917876343980120) (lf 1335443)) (node (lf 1417261) (lf 918820093004709916) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1035951066711900256) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 102263910383674) (lf 1187975) (lf 1187975)) (node (lf 11946721428) (lf 94564040491052) (lf 11946721428) (lf 11946721428)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 7231844334202947633172) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 102261695447098) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14966964382) (lf 138004682702958) (lf 14966964382) (lf 14966964382)) (node (lf 3408169) (lf 7010510430214329516058) (lf 3408169) (lf 3408169))) (node (node (lf 88521290514576) (lf 737366) (lf 88521290514576) (lf 88521290514576)) (node (lf 8486430125394151096454) (lf 109958277021768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 855775192826560520) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490145) (lf 1044939578160955428) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 999906881764573252) (lf 11074183301)) (node (lf 792728653582860428) (lf 1116978477548650524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101190345) (lf 137999446966280) (lf 15101190345) (lf 15101190345)) (node (lf 1728691) (lf 7305631306099873546252) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 112159514902604) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 7379535399074901999670) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 1130494776672829472) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 8191246162823429537812) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 126456051843126) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 918844280247222336) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 1130525565549002822) (lf 15101272225) (lf 15101272225)) (node (lf 3391803) (lf 7969903251635556663322) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 15301689444) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906183) (lf 1117004865827684428) (lf 128107668906183) (lf 128107668906183)) (node (lf 59930564976683) (lf 122057602613256) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 94562295316491) (lf 1044942878440718398) (lf 106507)) (node (lf 11745452199) (lf 8486340038001930223660) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1130484879725854732) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 882802293383659532) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 125351037190155) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 1035927976698970166) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287405265141786) (lf 1130514568150859812) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 1044926383081701398) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489035404) (lf 14227767360) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021381) (lf 116555346772032) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134604257418382426180) (lf 101164465094664) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162439) (lf 891813892027105312) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 6863008536317934354460) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1008922871206723668) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693645) (lf 909834881834975240) (lf 7315693645) (lf 7315693645)) (node (lf 3449251) (lf 972874287944499242) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105931) (lf 999903582692819006) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1026906483658850332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 136347495776342) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902830) (lf 7010429357724455305228) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046280383705464964) (lf 100061598367755) (lf 8191327255104513048646) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 8265060173910305767468) (lf 12550856883) (lf 12550856883)) (node (lf 990910679573217476) (lf 1130525562193559572) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315055288) (lf 7231799298206673846292) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14295408773) (lf 10469687324) (lf 14295408773) (lf 14295408773)) (node (lf 35738356211759) (lf 8412724203990356328502) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 12349472885) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 8191246163922941165590) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 123158993305676) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219142) (lf 999881586956746760) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342681) (lf 8781415881189735350308) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1089541) (lf 13422911560) (lf 1071978768916922462) (lf 1089541)) (node (lf 11068532865973856059404) (lf 8412670146501176623132) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1695947) (lf 1117018059967381604) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 792718206208000012) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 116553870213131) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 1116987273641639980) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1130493676758532122) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986864191) (lf 828753600833699860) (lf 7986864191) (lf 7986864191))) (node (node (lf 85232590831888008332066826) (lf 125355869110316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 8486421110491804434490) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457348696) (lf 1130522266477199422) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195179) (lf 7453250302382673575962) (lf 3195179) (lf 3195179))) (node (node (lf 123156108116112) (lf 868438) (lf 123156108116112) (lf 123156108116112)) (node (lf 1646665) (lf 1008916274808094792) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 101166478606344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391845) (lf 1071984265669754916) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 16644104312) (lf 127556637884486) (lf 1105927)) (node (lf 1062946280693858444) (lf 6863008545114027376684) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101141137) (lf 11812118536) (lf 15101141137) (lf 15101141137)) (node (lf 958549) (lf 7231871351402665394188) (lf 958549) (lf 958549))) (node (node (lf 1187981) (lf 116557292945492) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 837769592289312822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007636) (lf 1130507970812559392) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293443) (lf 6272586621870053474326) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 109963645616186) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 109958276907072) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 1130525565817438282) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 1044925284241145888) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 16643981418) (lf 15235113123) (lf 15235113123)) (node (lf 15638143177) (lf 112157300310092) (lf 15638143177) (lf 15638143177)) (node (lf 13355938164705535475754) (lf 107764488110088) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375473) (lf 1071957877524906022) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155211) (lf 94563771711499) (lf 1044943977952362558) (lf 1155211)) (node (lf 16040452263) (lf 954857684640202796) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 127555161128972) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013723795) (lf 136348502523994) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 8412616117599299239990) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 138000521805862) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 972874286602321942) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 15301640256) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 125351037157440) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 675621309442588680) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 7305766425083811184672) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952352403462) (lf 8264961085922410414108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1117009263874228308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 972886377069330440) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 7969849217236121141290) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 972885283463430212) (lf 1335429)) (node (lf 102816082665643) (lf 7822320292945868685340) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758931085) (lf 1117015860944044122) (lf 13758931085) (lf 13758931085)) (node (lf 24696963180) (lf 7969660049559096819724) (lf 24696963180) (lf 24696963180))) (node (node (lf 253969) (lf 918836583665713163) (lf 1044957173836922968) (lf 253969)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 990910679573102740) (lf 1130493676490096662) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 893021) (lf 7010456383720266088468) (lf 893021) (lf 893021))) (node (node (lf 10256777031044682629126) (lf 126454307012636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96111964126363120197550110) (lf 900822184887844922) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087639) (lf 138001864065092) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 6272613645666841002010) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293663) (lf 136353133035596) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687899719) (lf 8265096218100487585864) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 909811792090447880) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 891809494249029668) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 1138774) (lf 909831590682116158) (lf 4630585349)) (node (lf 130304007577771) (lf 85767947468828) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 137999716098084) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7305604284502109274124) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 125351036977163) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 94565114265644) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640652350) (lf 891809493175287828) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 954865382698156090) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 1071961172771455038) (lf 15101321437) (lf 15101321437)) (node (lf 3391789) (lf 882806692369694746) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 15435874394) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 954875277229064268) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 127554757672968) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539301) (lf 891809494383247398) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 85766202163211) (lf 127557845844056) (lf 581639)) (node (lf 7449468971) (lf 819749696221659180) (lf 7449468971) (lf 7449468971)) (node (lf 123159128408208) (lf 138001863180296) (lf 123159128408208) (lf 123159128408208)) (node (lf 8121147479) (lf 7231889365801174908940) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 123151745466379) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 837769593363054646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189259) (lf 1130525562998865952) (lf 52233044189259) (lf 52233044189259)) (node (lf 3514795) (lf 7969714098252183502870) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 12482986042) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1026932871938015296) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 138004280361054) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 1044926383752790048) (lf 3408193) (lf 3408193))) (node (node (lf 11611185315) (lf 7379472334386467536924) (lf 11611185315) (lf 11611185315)) (node (lf 58829174317131) (lf 1026932872340865100) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941613) (lf 15570763784) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 8191246172719034187814) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 1026915279751708683) (lf 1044953873557159998) (lf 1155085)) (node (lf 11879694508) (lf 1026915279751872556) (lf 11879694508) (lf 11879694508)) (node (lf 102762974726246480931749908) (lf 138000521592844) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956300009) (lf 1044939576550342668) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7748434236364146507923) (lf 123152416636939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 954863182332723254) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321693) (lf 1130512369261789222) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 855785094336987158) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 112163608428616) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 125351037190208) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 855765297221763080) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260747) (lf 7305793446681575456800) (lf 3260747) (lf 3260747))) (node (node (lf 127005875364007) (lf 7527109337371195686940) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 127556905418760) (lf 7449960551) (lf 7449960551)) (node (lf 3416479) (lf 1044942877098541098) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 118759605272664) (lf 548869)) (node (lf 2617548809) (lf 837755299711893532) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939107644646129676) (lf 7114276950) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960551) (lf 5534689831825006821388) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293082253) (lf 837769590141796363) (lf 1044943978355015748) (lf 95118293082253)) (node (lf 1466419) (lf 900814489246040108) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 1130525561656688652) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775325369) (lf 7969903243938975268876) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1243039678521843716) (lf 94568469331996) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 4362575917) (lf 1026920777310191670) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 138001058709546) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 1071957876451164182) (lf 3326229) (lf 3326229))) (node (node (lf 10805829783) (lf 125357748158536) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 1117015860944044096) (lf 117111747289221) (lf 117111747289221)) (node (lf 1062977070778040484) (lf 127553281097736) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391829) (lf 8191327234213792120864) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 12483354682) (lf 1071965574777389126) (lf 1204363)) (node (lf 837765199746654346) (lf 918820091930968092) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 1117019159478976602) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 6272568601973985820684) (lf 974965) (lf 974965))) (node (node (lf 647199) (lf 1035930177937129530) (lf 647199) (lf 647199)) (node (lf 12349489316) (lf 8486457131592242069548) (lf 12349489316) (lf 12349489316)) (node (lf 52232641372183) (lf 1130507970141470742) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 8191048004439824875540) (lf 2056429) (lf 2056429))) (node (node (lf 100065692762246) (lf 11543248940) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015844192414) (lf 1008908577555349562) (lf 105015844192414) (lf 105015844192414)) (node (lf 15034212510) (lf 16846225584) (lf 15034212510) (lf 15034212510)) (node (lf 3227943) (lf 792723704705744922) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516225552) (lf 126458065109076) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486189767) (lf 1008916274136924232) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941351) (lf 972865486348091400) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375457) (lf 127555698196516) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 15301927012) (lf 891820490707484740) (lf 10000375941)) (node (lf 130304007577765) (lf 1026906483659063324) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 137998641561608) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 6272613637970259607564) (lf 2056371) (lf 2056371))) (node (node (lf 7600842271574581133446) (lf 1008916276754251848) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 9150611975841031946284) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 138004279803930) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 12214517814) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6644392003) (lf 102261695660090) (lf 6644392003) (lf 6644392003)) (node (lf 15101305049) (lf 1130534361507938372) (lf 15101305049) (lf 15101305049)) (node (lf 3359031) (lf 7453367395972985421850) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 15033253984) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 112156226535500) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 108863462883336) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359083) (lf 855785095410728998) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899086345) (lf 85769020735499) (lf 7305793463174249873470) (lf 4899086345)) (node (lf 11879702695) (lf 7527109346167288709164) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 15570214920) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 8781415867995595816972) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422773267) (lf 123154362794074) (lf 3422773267) (lf 3422773267)) (node (lf 33539064422427) (lf 100061598449718) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955625000986) (lf 1130507971080994852) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260681) (lf 792724803948953622) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084564) (lf 136351925076026) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530505183301) (lf 1008922871206674496) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 693631310173929480) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3547567) (lf 999895885037682720) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 8412490002516081475612) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1035944469373567060) (lf 58829979607107) (lf 58829979607107)) (node (lf 893029) (lf 999903577189629960) (lf 893029) (lf 893029)) (node (lf 3375481) (lf 1071984265803972646) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 891817191635730494) (lf 286739)) (node (lf 1400875) (lf 85767678853148) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 123152416637014) (lf 15906480331) (lf 15906480331)) (node (lf 7449960495) (lf 6124985642184786214924) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552966797) (lf 900819990092513334) (lf 1044957172494745668) (lf 112711552966797)) (node (lf 1532083) (lf 900814490588217388) (lf 1532083) (lf 1532083)) (node (lf 121510599237781) (lf 1130494775867523092) (lf 121510599237781) (lf 121510599237781)) (node (lf 136904835801273) (lf 1044953870201716748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312389) (lf 109961632350236) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244535) (lf 1035927976699183158) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 1130525563669954602) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 1044939577221431318) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 116561923440716) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 136347495776320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 882787994900283400) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 6272640672762163413028) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 524299) (lf 127557845778520) (lf 1597587)) (node (lf 33538124898341) (lf 9150503880653881835548) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 7969669056758351577100) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 1116994971498381370) (lf 1302673) (lf 1302673)) (node (lf 12349374612) (lf 1008900880974135340) (lf 12349374612) (lf 12349374612)) (node (lf 53332287348821) (lf 1130525562327777302) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 7305631310497920057364) (lf 1941725) (lf 1941725))) (node (node (lf 50029725442067) (lf 11543429164) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028284) (lf 900822187169611834) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 1130511271360757822) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 8191102050933888303130) (lf 3424553) (lf 3424553))) (node (node (lf 123156108132508) (lf 15033172054) (lf 123156108132508) (lf 123156108132508)) (node (lf 1035937878814244998) (lf 1008916274136957000) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 972868784883023880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 8191246171619522560036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 1106026) (lf 127556503666756) (lf 13221666949)) (node (lf 1062946280693907620) (lf 8486511165991677591580) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101173961) (lf 137999715434504) (lf 15101173961) (lf 15101173961)) (node (lf 1126035161941164210) (lf 7453205258689818394636) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214731785) (lf 1008918473160097803) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 7527109351664846848054) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 1130496975696117792) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 8191264177221939052564) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521691) (lf 12214681654) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235326147) (lf 954873077803057216) (lf 15235326147) (lf 15235326147)) (node (lf 17248821409) (lf 138004280164422) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 8781650062872800903194) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 136354743648356) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1008918473160212556) (lf 14564270277) (lf 14564270277)) (node (lf 61030076604459) (lf 15570698248) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506539) (lf 972878685722574886) (lf 3506539) (lf 3506539)))) (node (node (node (lf 221195) (lf 900814488306286603) (lf 8781532989073698357310) (lf 221195)) (node (lf 12819226795) (lf 837764095804915756) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130485979237498892) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 891809492638416908) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 126452897726554) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 100062672191542) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1810525) (lf 1130525563267301412) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 792727002972241942) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 704576) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 1117009263874179136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382426148) (lf 891789696731021320) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211591) (lf 999900283084193824) (lf 3211591) (lf 3211591))) (node (node (lf 3691307043) (lf 819740898383806492) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 1026937269984641108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 972885277557686280) (lf 7315693613) (lf 7315693613)) (node (lf 3473785) (lf 127555161374762) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 127556100948030) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1035913683047809052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 1026943867054456922) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040706222) (lf 7231790286609372577804) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046286980976582794) (lf 100064886997046) (lf 1044953874094030918) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 8412634126500250615852) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217428) (lf 1130534358286712852) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1121531562716496056) (lf 8191029990041315360788) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 954848892909928580) (lf 10469720092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592311) (lf 1008906379203444790) (lf 4362592311) (lf 4362592311)) (node (lf 6510338139) (lf 16845832368) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 1044943975268007958) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 125358016593996) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 8412634141893413404744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219110) (lf 127553415331848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 101166882258980) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 13691314252) (lf 130857454403694) (lf 872488965)) (node (lf 11068532865973856010252) (lf 8486457122796149047324) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1695943) (lf 1117019159479009382) (lf 1695943) (lf 1695943)) (node (lf 679987) (lf 828747003226963980) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 5771886603) (lf 1433739) (lf 1433739)) (node (lf 65424633159703) (lf 1008900880974168108) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 1130494776270176282) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986733119) (lf 7305658332095684329492) (lf 7986733119) (lf 7986733119))) (node (node (lf 85232590957989897477251082) (lf 126455380754476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223011872) (lf 918836585679126586) (lf 175926223011872) (lf 175926223011872)) (node (lf 12986944728738600517664) (lf 1130525565012131902) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244331) (lf 101166882177050) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 16643981398) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1026930673317609544) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 882798990016725000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 828755801064947750) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 16643981323) (lf 999910180299456586) (lf 73735)) (node (lf 1433647) (lf 819749694476828716) (lf 1433647) (lf 1433647)) (node (lf 123159128408264) (lf 16845766664) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023543) (lf 7969741114352389636108) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 116555346771979) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006204616) (lf 1130511269347491872) (lf 136354006204616) (lf 136354006204616)) (node (lf 3318163) (lf 828750302432985110) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 112162668904506) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161633475) (lf 954875276826345536) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1130534361910591562) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 792724804620042272) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 6715389547731715719196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 1117004865827717196) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13355938164705535279146) (lf 108863999754248) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408241) (lf 8191210143922015158310) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1269899) (lf 94564040146951) (lf 7969903271426765963326) (lf 1269899)) (node (lf 16040583343) (lf 94563771875372) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 1130494775330652172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206716307161204) (lf 855785093665898508) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 7822338321638029361206) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 138001058676774) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 999895884366594070) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 15435874368) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 7114244160) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425509) (lf 693635708220506120) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457353) (lf 7969849211738563002400) (lf 3457353) (lf 3457353))) (node (node (lf 100617059360931) (lf 819740901202378780) (lf 100617059360931) (lf 100617059360931)) (node (lf 113263389532298) (lf 8412724220483030745172) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906480301) (lf 999907975236206600) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 8191210146121038413866) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 999906881227702340) (lf 1597573)) (node (lf 102815948431523) (lf 900805693421453340) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832738445) (lf 1035953265466703962) (lf 14832738445) (lf 14832738445)) (node (lf 24696963180) (lf 8191020978444014092300) (lf 24696963180) (lf 24696963180))) (node (node (lf 385041) (lf 102260353220619) (lf 1071984269159415896) (lf 385041)) (node (lf 12416606373) (lf 954857684774584364) (lf 12416606373) (lf 12416606373)) (node (lf 52232775721031) (lf 1130494776001740822) (lf 52232775721031) (lf 52232775721031)) (node (lf 892989) (lf 7231817312605183361044) (lf 892989) (lf 892989))) (node (node (lf 10256777044239291965446) (lf 10469851164) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911309487) (lf 918836583665762362) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376054863) (lf 138001998282822) (lf 6376054863) (lf 6376054863)) (node (lf 3178785) (lf 7010483408616565243930) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 14227783764) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 8412670170690432434248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 96767760924680) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 909823892758544420) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 1106010) (lf 972881985465417790) (lf 1409392645)) (node (lf 95119232770189) (lf 1008892084881113116) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 138001460928574) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7453178237092054122508) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 7114063883) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 1116987273641672748) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1130511268944838682) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640521278) (lf 972874286468104212) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6862900449933387776138) (lf 12214337590) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 102260621885498) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 1130534361105285182) (lf 15101321433) (lf 15101321433)) (node (lf 3440941) (lf 909828290133966874) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 868442) (lf 6644097059) (lf 6644097059)) (node (lf 1477229061188665412) (lf 8265096220299510841420) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 136904835899593) (lf 1071950177184858120) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359079) (lf 909823892892762150) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 85770967367708) (lf 1071975470918910040) (lf 1237127)) (node (lf 4228243495) (lf 8264961094718503436332) (lf 4228243495) (lf 4228243495)) (node (lf 123159128375440) (lf 138001997414408) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147447) (lf 7305676342096147333132) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 125353386082390) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 900819985864589366) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 1130534359092019232) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 1044923084546768918) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 123157785346106) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336097181763) (lf 112157300195392) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789635) (lf 1071978764957499486) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7305676353091263610912) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 7527046286976412385308) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 1117004865827848268) (lf 50032947060803) (lf 50032947060803)) (node (lf 893035) (lf 130854232637448) (lf 893035) (lf 893035)) (node (lf 3539313) (lf 1044943976341749798) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42334217805837) (lf 94565113888779) (lf 8781623061066245931070) (lf 42334217805837)) (node (lf 97318457409680) (lf 1035922479140831276) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400518164) (lf 1130507969470382092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956299993) (lf 8781505939988143390732) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 954863182601158710) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 1130514568285077542) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 882806692101259286) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 116561655005256) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 126450683035712) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132901) (lf 882786895388639240) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375437) (lf 7969876233336327274528) (lf 3375437) (lf 3375437))) (node (node (lf 819750800901554310) (lf 7822257242551085383708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 1035944469642133588) (lf 42336231399437) (lf 42336231399437)) (node (lf 909419) (lf 127557845057544) (lf 909419) (lf 909419)) (node (lf 3441021) (lf 1044943976610185258) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 122058140155998) (lf 155659)) (node (lf 19864535076) (lf 900805692213428252) (lf 19864535076) (lf 19864535076)) (node (lf 12249124504285601103884) (lf 136347495645270) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 61030076833871) (lf 5682263784414951669772) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112710479126669) (lf 837769595577647158) (lf 1044946177378304068) (lf 112710479126669)) (node (lf 3959873587) (lf 900814489514475564) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 1130534357749841932) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956185305) (lf 8191264172823892541452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (node (lf 4362575901) (lf 100062672371766) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1130507971483648042) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 7305766419586253045782) (lf 3162391) (lf 3162391))) (node (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 125351439925312) (lf 125907840311429) (lf 125907840311429)) (node (lf 1044961022799544484) (lf 96767089754120) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424597) (lf 1044953871543894048) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 12482723851) (lf 972888581998313546) (lf 1335435)) (node (lf 837764100167843978) (lf 8265060165114212745244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 136347495776346) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 792716007184711692) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044590002182) (lf 102261695397895) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349489300) (lf 954857686116761644) (lf 12349489300) (lf 12349489300)) (node (lf 65426780905495) (lf 1130511268676403222) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056413) (lf 6272613642368306118676) (lf 2056413) (lf 2056413))) (node (node (lf 100066162565254) (lf 109962706092076) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015844126878) (lf 1026922976333267002) (lf 105015844126878) (lf 105015844126878)) (node (lf 123160269275294) (lf 138004682637422) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 6272640667264605274138) (lf 3260711) (lf 3260711))) (node (node (lf 123705863954589) (lf 14227947604) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007486173379) (lf 1026930672914841672) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 127554086502408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 7969849213937586257956) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 15301959780) (lf 909834889216999492) (lf 11074117765)) (node (lf 130304007577741) (lf 1035913683048022044) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214409) (lf 137998775795720) (lf 13893214409) (lf 13893214409)) (node (lf 1859795) (lf 7010483400919983849484) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 112159246434380) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1035922479409578028) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987481672) (lf 1130534358689366042) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3187075) (lf 8191237155624174780436) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 12214550582) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1008908578226700346) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 1130514570432561222) (lf 15101304993) (lf 15101304993)) (node (lf 3424567) (lf 7969885237237047148570) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 136354475212896) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1008918473160179788) (lf 14564270279) (lf 14564270279)) (node (lf 136355080093896) (lf 111062486171656) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391851) (lf 882806693175001126) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205138888510980100) (lf 819749693805658123) (lf 7969876249829001691198) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 7822257251347178405932) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 16846225416) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 101166882062348) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 123151745499147) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 1008906378532094006) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955624935450) (lf 1130511269615927332) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084556) (lf 13422362688) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 1026937269984591936) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 720652908340805640) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 127555161292832) (lf 3178821) (lf 3178821))) (node (node (lf 15369281669) (lf 8486276978811053899804) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 116555346788436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893005) (lf 127556100014088) (lf 893005) (lf 893005)) (node (lf 3408249) (lf 101166882308138) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 909831590145245246) (lf 548883)) (node (lf 32438747504683) (lf 85767947288604) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 1117015860944044118) (lf 13758980237) (lf 13758980237)) (node (lf 7449927759) (lf 6272559594774731063308) (lf 7449927759) (lf 7449927759))) (node (node (lf 6346382602072256233604) (lf 954863182198259723) (lf 1071984267817238596) (lf 6346382602072256233604)) (node (lf 1466531) (lf 7822338316140471222316) (lf 1466531) (lf 1466531)) (node (lf 119311307415701) (lf 138000521658388) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315186392) (lf 8781623033578455236620) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 117108525670533) (lf 112160655638556) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 100062672404534) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832738461) (lf 138004279935018) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 7969876227838769135638) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 13690912844) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 7822338331533634011208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 56631493189671) (lf 891795194289242120) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178841) (lf 828753601907441700) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 13422878792) (lf 1071975470382039128) (lf 1597603)) (node (lf 24741897609229) (lf 954848888949997596) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1117015860944126048) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 6125012663782550487052) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 109955995140107) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 1026915279752052780) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1130534358420930582) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754267504860) (lf 7969714097152671875092) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 50031738724379) (lf 11543461932) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047702560) (lf 918836584605384762) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690051105) (lf 1130512370872401982) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522857) (lf 828755800259641370) (lf 3522857) (lf 3522857))) (node (node (lf 1008894837821505680) (lf 15301640278) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 109958277054536) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8781695141208057757862) (lf 127554489204744) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539297) (lf 1044943976207532068) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 868363) (lf 972886383511928902) (lf 13221798021)) (node (lf 1062946280693907596) (lf 1008892085552283676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758963857) (lf 137999849668616) (lf 13758963857) (lf 13758963857)) (node (lf 991349) (lf 7969714092754625363980) (lf 991349) (lf 991349))) (node (node (lf 10805715085) (lf 1008918476045942860) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 7822257256844736544822) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930377) (lf 138000521756704) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 8191327227616722354196) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 109957203165248) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005191840) (lf 1130534361642156102) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522875) (lf 792723705108398112) (lf 3522875) (lf 3522875))) (node (node (lf 15235080355) (lf 15435907174) (lf 15235080355) (lf 15235080355)) (node (lf 15638012101) (lf 1026932871938129996) (lf 15638012101) (lf 15638012101)) (node (lf 58830516477995) (lf 130853695766536) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539307) (lf 999900283486847014) (lf 3539307) (lf 3539307)))) (node (node (node (lf 352267) (lf 954857684640038923) (lf 7969885257028256448574) (lf 352267)) (node (lf 16040452267) (lf 900814488306450476) (lf 16040452267) (lf 16040452267)) (node (lf 116562394103954) (lf 1130488178260787212) (lf 116562394103954) (lf 116562394103954)) (node (lf 16577781943) (lf 909823891147931660) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 7114276875) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455803985946) (lf 7822320307239519846454) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510321755) (lf 1130534359360454692) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 855780696290476054) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 737344) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 6040502336) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 909804095508938760) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 127555698163744) (lf 3227975) (lf 3227975))) (node (node (lf 3691372583) (lf 7527091322972686172188) (lf 3691372583) (lf 3691372583)) (node (lf 113813212455107) (lf 1035944469373599828) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315497005) (lf 127556502716424) (lf 7315497005) (lf 7315497005)) (node (lf 3506553) (lf 127555698245674) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 1071961176730878014) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 85769021030428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832738501) (lf 1035951066443415642) (lf 14832738501) (lf 14832738501)) (node (lf 131407076245678) (lf 7305577262904345001996) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 1008906378532012043) (lf 1044957172628963398) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 8486421102795223040044) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 1130488178931875862) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153058409375531192) (lf 6125012668180596998164) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 8486529194683838267446) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 104465416757310) (lf 6510338135) (lf 6510338135)) (node (lf 3277083) (lf 1044953870872805398) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 126457528238156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 9150503904843137646664) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 720660604922314760) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 855780697230000164) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 882809992917844030) (lf 1409359877)) (node (lf 97318390292645) (lf 954848890023739420) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 137998105485324) (lf 1827023) (lf 1827023)) (node (lf 13651122103079349665842) (lf 7010456379322219577356) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695883) (lf 6040322059) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 1026915279752085548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 1130496975293464602) (lf 66526426882121) (lf 66526426882121)) (node (lf 7449862207) (lf 8191102047635353419796) (lf 7449862207) (lf 7449862207))) (node (node (lf 85232590957989897410068490) (lf 11543593004) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 954865381624414266) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348640) (lf 127556100464702) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309867) (lf 855780696558911514) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 15033172058) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1035937872572366920) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 909820588183601160) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 8781415882289246978086) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 16644137080) (lf 127556906319946) (lf 188423)) (node (lf 3154468903) (lf 7527091331768779194412) (lf 3154468903) (lf 3154468903)) (node (lf 1008919579920498832) (lf 16845832200) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 991351) (lf 828755799320117260) (lf 991351) (lf 991351))) (node (node (lf 1319057) (lf 9060434006) (lf 1319057) (lf 1319057)) (node (lf 9076626847213796245654) (lf 8412553067204515938358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 1130512368859136032) (lf 136354476007624) (lf 136354476007624)) (node (lf 3449251) (lf 7231844335302459260950) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280076) (lf 116560715481146) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 112156226453568) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 1130534362850115672) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 6862963500321660567580) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1008918473831350348) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 118759604551688) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441009) (lf 1044939578295173158) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1400971) (lf 94564040146955) (lf 8781560010671462629438) (lf 1400971)) (node (lf 8781505959783715651750) (lf 94564040310828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 1130496974353940492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 909828289194442764) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 918834385582129206) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321749) (lf 1130507971215212582) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 127555161210902) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 868416) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 136347495612480) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681061) (lf 720657306387382280) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162443) (lf 8191210140623480274976) (lf 3162443) (lf 3162443))) (node (node (lf 127005338427555) (lf 837755296893321244) (lf 127005338427555) (lf 127005338427555)) (node (lf 112163810721930) (lf 1008922871877861460) (lf 112163810721930) (lf 112163810721930)) (node (lf 130307430383788) (lf 127556636950536) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375485) (lf 1044939578563608618) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 12214919222) (lf 972886382975057990) (lf 1204359)) (node (lf 102816082649251) (lf 8265042150715703230492) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906480269) (lf 125351439925338) (lf 15906480269) (lf 15906480269)) (node (lf 24696963180) (lf 1044916486805815308) (lf 24696963180) (lf 24696963180))) (node (node (lf 253963) (lf 102263641817146) (lf 1071984269562069086) (lf 253963)) (node (lf 12416606357) (lf 954857685043019820) (lf 12416606357) (lf 12416606357)) (node (lf 52232775720983) (lf 1130496975025029142) (lf 52232775720983) (lf 52232775720983)) (node (lf 761917) (lf 7305604288900155785236) (lf 761917) (lf 761917))) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911309471) (lf 954865381221597242) (lf 105015911309471) (lf 105015911309471)) (node (lf 6376054815) (lf 138002266718282) (lf 6376054815) (lf 6376054815)) (node (lf 3211553) (lf 7231844337501482516506) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293649) (lf 14227816532) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 954873079279550536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 101165807435784) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539291) (lf 972874287541846052) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 1138778) (lf 999903583229689918) (lf 2483134469)) (node (lf 130303739125925) (lf 1026906483659030556) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 138003608412254) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7969687071156861091852) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 136348770959424) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 1008900881645305900) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 1130512368456482842) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014103650366) (lf 127555161194516) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 711654513434574986) (lf 109963377180726) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 1008908577555562554) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 1130512371275055172) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 7305766421785276301338) (lf 3457325) (lf 3457325))) (node (node (lf 3422904355) (lf 16643981402) (lf 3422904355) (lf 3422904355)) (node (lf 1477229061188665352) (lf 8486457149184428113996) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1117020816129425608) (lf 12349472776) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408231) (lf 972874287676063782) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 85767678558219) (lf 127558248497246) (lf 1368199)) (node (lf 7449468967) (lf 8412535047308448284716) (lf 7449468967) (lf 7449468967)) (node (lf 123158994157712) (lf 138002265882632) (lf 123158994157712) (lf 123158994157712)) (node (lf 974951) (lf 7453250294686092181516) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 126450683002891) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 918834384642506806) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 1130494776941264932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 6272631657866327261206) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 125356808634426) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530236715075) (lf 1117004865827602496) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 1130534363252768862) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 7453250305681208459296) (lf 3473729) (lf 3473729))) (node (node (lf 15369281699) (lf 7822194192156302082076) (lf 15369281699) (lf 15369281699)) (node (lf 58829040083011) (lf 116554273046612) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742821) (lf 882809985133166600) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 1044953871946547238) (lf 3359091) (lf 3359091)))) (node (node (node (lf 80999653353768227677749252) (lf 94567328989228) (lf 1044957172092092478) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 94565114052652) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237843) (lf 1130511268005314572) (lf 121510599237843) (lf 121510599237843)) (node (lf 141303956299961) (lf 7453367388276404027404) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1243008891726479364) (lf 125351439925259) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362575931) (lf 8265096208204882935862) (lf 4362575931) (lf 4362575931)) (node (lf 6241820701) (lf 1130525563401519142) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 13422477384) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 7114276928) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474179749) (lf 891794094777597960) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391821) (lf 8191237162221244547104) (lf 3391821) (lf 3391821))) (node (node (lf 1035923583015338118) (lf 837755298638151708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 1117009263874359380) (lf 51132458639373) (lf 51132458639373)) (node (lf 909415) (lf 1071975465952673800) (lf 909415) (lf 909415)) (node (lf 3473789) (lf 104465954111550) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p33922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x351e67e85911a8d47563fa86eaa3a732d46608591222232fa868c6370d4243443ef51d18d7a201635090d11009473e85887b0a30b18dc8c287b0a39b011c04751cb8fea1cca8e4c16f0296029c04086f50fe61ba28e3c6990bfa2d22394c4330e514716215842f1a8d1b3e36791c38df2029a8e0c7e30edd46fe0da82288e5301cc39451bd8d32191431c82d7064546ee19e91b9894a0e828dbd15904da46d60158228a3671b2c66751b1885610bc8d7cd1f222234728b8c07522e146b68888d4aa3571c2c08c477b81b6038c8c68cb68e231c443bd8d14a34b01e48c1c43301891dee8d2918304e2017c3538699057e464419581fd016603040ca818d005e070c0b383f9199e32e463d8ce31a06348468f814b09be08bc4f0471184e2017c38881c30ef634528d4d18f014d467e3f1870aa31f1c2c3f186f8a2eb01b40378cb6a2df01cc0b0916a99d31fcc38347118e2209c402f864519d207f2695c0a722de1b7a651c4a5023d1dee15f81fc8e231a9413880730e220934192801b005e34ac05680c102da0654049808f07f20fec0a38d03005646340378ca31972348468f80e30862137c2e683eb0ef604ca38bc7d10e2d34ae138869906560afc68a4ca384e21a64695832b057e0b346514d2b83223282674c2bf0549339e6738c4d076e33a2388c699039608a2192c3251a561b1e34c82bf06450c961928cef1a02081463443258d8e0c941218d268d97056c8ca46c78d8e02cc8d446c7990e0c948d2919d19ba032c133806b0e2234448cf91a9017206540c8818d1abe32bc663814b01c6015c8b49175231e029c12b8d0103fa0abc08c87070e121b1c365871d0e26068c28a8132a3530c948cd91a4a33f0c948d282670d320c9c6438325234a467466e802b231a331c0a587111a221a9412881c31a02095c02c802f019645d403580c1032a06441fc8d5f195e35548b480e309be467a8d3c7f50e251c466438325234a467466e80cb22ea099c035822b0d3208dc1148cef005600bc01f918d198e052c03f86e90d8e1c4419380c1032a06441fc8d5f195e355407184df026546963528699049e094c03b826d23454576056915ca347071411451a18fe61daa8cfc133014e1c4c3fa86f6a33b061c8cdc6992333099c193477b8e2e1f443bd51978e3a068a8c7c0e300ae463a8cac699232701d40a0516da2da052c0398c86a3231a640c38326a31f1bd437b86f90d8e1b2c367871d0e261c2c0d181330a26046a8c6c18d22b104860748120a3171c343e88726864b0c9434c8327015a09e469351898e3e461e3fa8700a30b201c3ef51838d3245e603b91788e53103c1fa46d58daa1ca28c0c80922ff1fec3e3517d858204828bdc0d104f945c634c9170a2f309b411251778dda1b3c38180fea2eb05b434c816f02e2331c657917380ea45c60788144a2df1fcc37a516d828e05240a58c95190e45ae022808ea2d310b421491679a9e44446aa51658d320c8a8b1c05f04e245860e181fca2bf017c13881c303fd1f6630e86d98db21f628aec0af064d42ce32b86bb216619ca8adc51b1565456634c915780ea05128aac4410a5542d632b90b4864b099c6934323864a02fc191515386f245462858492a29f07340e7864ca29b13348a5c5bb0d1d1b6e36d87ee8eb31d6419746dd8fca1b7440291498cae1af236bc7e90dae1d74196514785160a9a8a2c66d05ba1a4a8a1c65f0d79450634f832ea27f1b743ac513d8dba201489c513b838a011c0f451398cc61af23a2c8070e8944de0618528a26b14cc3c287fb0f4d1e1e3f58786a26703dc3265131809607a2897c7830f2b201c3ca512d81aa09e23c6c8070f1944ae34c82f905f60a641115129805600b42b2512783a609bc111512584d6088a891c4cb0d821a3a890c61b0f53201440387d288bf19cc29987e90fd61ea222ac4550162117a88fc5830d5a124a88ec663062a0ada88dc653095e118c23a5119803200b41c65117838e071417e511585f20bf4889c077038a09b411143f1869e0fc2888c07908760d3c1fc510f8d82172217ec69905f9443603083a8a2171f443865109851a0a92883c0b7017a00c2882c6510ae2440e35087b50fd61ff2880c1c70392193287fc06108760ea287ec0610d1e19ac1d850fb888a031287cc0ef08dd148e0c48522a1ef19ac34a50f581d204520d9c0ab017206ba0d6c1b3015a06b2879c4cf0d2d43c62fa86aea1df150c21b845ca1db17242e1866b0d261a8c32650eb81aa0a02874c2690c2d0fc603c843b07e115362a685470d5d439e2a0853b0d5d439621b845d015a149a871cc5f09be318a86dc0790692436a870c4350a4b01841e083470755148629280c10a41437e0c4854321bb10dc29350db881210cc1f850d98d420cb43fc87fb0eb5435e0f381df0061435628786aea1a7138c350879521a3201c3fb50cf84de0892866c1cb0441432e32786750ada43263f387b38ff61eca863c4f30bde431611890c38d421cfc3ed87fea18317d485fc5070d5d42f627983e109d142ee27784e4a173112c22980c4a16f193c32b85b50bf242d633a86bb21671f94858c807100942be07c813ea15b191c31e85b10b5609cc0fe46778c9e197433b50ab88d611b401850a98bd2188a853c287061a0bfc17550a589de144c23484e2a14717a411850a183e2081a339c64f0ce5) (ReplayFast.packedGroup 6 0x2e405981fd1ab600bc94383f91abe34262e68d528627181c0c1818d02da030405f80b300aa1a64684921319ee332c8f28d4d19f633c490a8229045600ac017814307f2051c67e807106261fd4375807f18ea4a4693c8cf286271bdc38f80a70626068267dc60723ca063467b921302560bb40b680c1017e01540378259014e1be43f1876f19f633f42e692858c2a34026a6c035006e31d49078c8c99f7181c8f2922f018202cc02a911107f233ec19b8349094a0e741db8cf89a13030405f8d091a1f10c430a91689a1349b4917818d1a121dac3b787710fe61f8c3e886e90df21c346878d07250a096c69e92871a71343e684876f0fc61be4936818302da01549488ccd019a35346878071250e029c950c2611a214a46684876f0fc61be409582ed030605b406080bf00aa01bc12c80a7019a35348b0c5cd252134266848d4da4da0abc0c1818d02da030405f80b90166015434c81fd005600bc0a183f9028e33646988d0b019a01bc12c80a70dea1fcc38e83150341342693682af245e04ac17680bf017201546a685cd0406343c2c6859f237634226b0c0bf017245826a6c2af245e02fc05c8055040616348dd8d4d1a9e167c6b04d4d8b4e4a1c6a6529f876e0e7a943c0c1017e167430c4607a45e060c9478607237303346674607a51e46e48b8818d0c8a18e40f582db02560bb40c1818f02da030405f8055040a34646908ccf19c6181c3e8870d0e464a6494d9286a53b10c48b4529b8d320c4456952998e461c340b680b300aa1a6408c811d01b6144c0a1814703454a5e0568280a52b1adc6885293999a49a46645241815a02fc06680c91992490463852918c2a3372943c16d0166015434c81190342036c94351b982560bb40c1818f031a05b406080bf0166015491782b319a634d410281ef03e2033468c8ce524d2341c03786151a7a10c42e680a71a621be488883f90fc634bc19b876f23714a3e05680bf05014a3618c8898a45f45c40c68ca5017e48ba945c22b04f14a26214842d195644446545287828e050a942c18d0306334c066818f1a6a05b402a92851922037408d84a51a5e444469880710852029a942c18d0306334c066818f1a6a05b406080b300aa1a6490780eb18fa050c0358147014e10a421691f71a614a0e68c82b31941181e12b81b900de1bec39380a703e616343038619250548f606380c9247a31ba941d1691abd4a06071817700de0b9c15991a3826249848cf87148f4703a415347378f461cda671c69919c6340c3aac07723451bf60dc86fd06360b9c35b9275198d1bf63a887550fc61e8c39286fd03e6029c2c6843121d245a2934c1c524d149fe061845ca4fb01740c981228ee71d5c3b9527b84aa0344140527980e61a6411c8224a4ef10948f38d0124eb09a430a52738dee029a909c0cd0192332c9098c74a4e3037c06e8cb522e23272937cd0305ce3462936c077246d49ae91f8334a4d31a6403b8237044d499602a80c924c9499e06680c9199e33248e68c70a4cb01fc0339263a3da1bb2930c0e30231497e27784690a26139292ec05f245946660c69198a4b701bc1095259831a0b6a92bc0d5248d48ae327922a828301d4353869904ca09e405680d1028249568ac80eb02d5494e1828334a4a30bfc188832ca49f098c11452378d3248da926c8090e971fec3a5524b80aa03340b881a1023248e68cf87208c5f09c419342ed8d3248e44b1897705fe0cb434c89630eb61d8c3fd87650e962044176862f0eb21af291cc6992471492639b87a30de1491e1328280a48b32cc921c0d12483090c13c51cd80e6034412191cca47f1fa43ae523d84860a0a91dc1d7055548e64b1831112ed48de0e5826b04511b4e39b80130f461b4a917d171245d48d613281fca46719d4918c6a10fce1fec3fc522f8182063c65686b7244b18546575221a44a2bb491046db8db61e2a916c26522c1489634c922512c548ae32b8674a44b48944bb522990121e5e3fd8796a44f0f2422c522585fe253414382ed0e9e1d9440891390eb326f428d89b28e9348343a488070eb11fa63f587e8a4471bf405347858ff61e1290dc2291a0d2bb634c8aed2435488634c8aed1655487e663921d8d6e330a576c31906222bb289fc32d227e1d2290dc31515b5486633085170d79485e698842b1a79485603a8699044e089401580bf22b1484e0c186caa2e3062c8b8520f80ea1a64907521180ea1a6401a803718fa3244907c0eb02ba050a906c28706320bb28b7c0cf22dd482e21c86148e031c043fa86e0a41332dc2e68cc0a1c7438c624515ba2b62af2903c4450c29328e21c80c48ef7015c6868d090ef605fc65151fda3fa0caa8f2c42d08524792902c69903220b041955203831a0c9a900c2750c2947fe075918ca2d702b4059916aa2fb01740c8917ca3fb030430a51d9a3b2325c0b78c988c1f016437d8727014e183c0f947318fe61cc28fdc0c101860c9a8fccd0b222234228fbc3f523b60fec8fac035010147ce08c8c9ea3e3064416091eaa3df1c848f6c7e30dc547ae02e8126a3d3317c8888c5ca36f1a64034806d00de32d4678818d236d479e215842f23cb33f48888cfaa3c7015c053918f023d477606d80e323b94786252852b19fd477e06b854b036147768c68cb4a3b701e488883f5081e32028ecc17102ee32c28ebc49f1809)) (q (ReplayFast.packedGroup 6 0x2fc568c281199d1c9e661818919611c76159929b06221b8e34c851b15a1181e18a8ad087c70c5494d41a1817e03040d09284861f1a645728319164506860198ccb031233fc05f9191023b1adc67b4033806606841f1811d00660c3c0ca8cff23ca47748db8141196a03340b680c1017e0154930924b0e1a052c3e88c750df649e40538cf104b64a121f1c03319e60c3e18781a1855e4592019c1a100660c3a0d0c0330332045c0a08197023a05b405f8055196a33dc93081a10e1631d43f18751252233c412c82e7063500ce0cc81170282065c06680bf00aa00cc65a8cf7034231d43038147029232348b5929107c6323467a86a505460932362c0c1017e1852303c1a118ea050465a80cd02da02fc1d482e7252233c20d0c141196a01b408e80cd02da02fc0598699029606841d4872305ce1f4467886ef044a08ac01a807e87c701b40b680c1017e49e48e68cf119be096417381b707520524646916b0456084c30a87331a021fd48f392728753038c0368c930261047634c811d055e0c8c303803385660f8c38383a9028232ec071806d0332045c0cb80cd018202cc02a803300ce1b7c3f986c500260cdc1fc85211a6214b43714033815a02cc0198035007631f43938d2c8dc7050465d806d019a05b402a80670dbe1b8c3f987e30d8a1c8400981a3067632446964707817e02cc34c81b50372486a1d4c199022e05040cb83b3075234b41dd8d330a7a14821d4c1411976038c0368199022e065c066816d018202b402a83a902361c1c3f986e90e3a32440d1852d08ae0fec20d91f518f9324605680b30292052c6488c7d008a1c9e20d80908753030405c85210a7a34cc25083a91a5d0f8e0a08699055e0c8c1598cbb01c6066408b8197019a05b406080b900aa051c39381a30e421f8c371870b07c6046c1d985210a7a34cc25083bb1a5e34b41d4c34707511c9e0cc81410d320abc19181170e4e065a1f1c6a7033205040b381470d320abc19182b31976045c0cb8511019a0154033803907c64a0a649c7130fea1c7c0d187278a5a1482303c699023a0abc191831519ed0476066814102da02b405f8055023a0c3c65a806d24c21c1c38687f30fa21ba437d8727014e324c66f803919e609e493d822b0c0e31d2649c141196a01b406680ad017e33cc8e6827918ea08ac576c0350c0d1c9e93b8cf2861f050405680bf061e0a0465c430f82da033402a806d24c21c343e886fb0e4e4a3c102830e8e2b163430c4607829601fa189cd1124d233ba187c16d018202fc67181b904ae029c0f991b10b1a1864693411d833205043538167061e0c4c03686a7033205040b3805502da0c4c93082050e161f8c38a80e3028e02fc08e81330262137c1f18ce31a4208340ca926e87c702fc93c924319da33840ca928119c90c4e0a080bf040a181a08ec147019a05040b6805506261f44386872324c204740d18cc10a5a44442908cbf094a330a189c6a7033205040b38147019a045c0b680bf00aa1b941f182050c0e0c4c07191a28c0f491465c43e38d4e06640a081670e5200e405f83e286271a9c0a0816702ca02fc02a8067040a0c4c1f1cceb2486347a189c0c1017e02cc34c911107ea104c673808d2486089415191bd24dd0c3e35381990282059c0a380cd022e05b402a8cb500da038c930870d0e161f443f186fb0e2a04c4099830f0e5233f2187c06d02da191431c84df19fe065416d8cf715da0c3c1f180a6828305b406080bf0166191431c869922e206340c781830c0e48bc189814105b6484c67b8cff1996353467d8cf1242a08a4115802b005e050c1fc814719fa01c4649929b19e64a6493c87d118ea1bbc03f4c939a9a484c0d0924b0e4649c43e88c8d0dde483c03f8c748283030405f926d1926322c6878140991701bc03580710dd731dc2d3c7291a1505069368313245e060c0c6816d00aa05046838ccd019a1bac05386f90b4e1f8c00191aa8dd749b406080bf04c2185468845a7a45e060c9368ccd019a324c189816d015a02fc05980550d321bd437c87f30fc61ba4385811901b6050c681814704f2322c115807e82831bac189922f031a05b402a81410006484408c8259235105063758c93062648bc0c6816d018202fc05c80b300aa1a640a08143005600b406d83f902321c343e886fb0ee2029c12c825b03fe34c469e858d0b4e46ec69746eb81921baa0a0c183028246e40c6814122c2051c6498313245e060c0b68055014e1bd437c87f30fc61c74385811d1ab6333a8b0c2591a3105060a38c93031a05b406080bf00aa05043758c8b014e096412d86151a79322e189922f030605b402a86f50df21fcc3f1871d0e16046408e80dd1916356e28b81a2991731c49078c8a8dd704ac1768183018202fc0668c710e52458466c4141828e060c375822b02811bae0648c93062648bc0c6816d018202e402a807f24ca1bb437583b30fc61fd438586f7023a029c252825904b634bc69e85a7075d324e9368313245e060c0c7818d02da02b405f80b300aa1a6469a8cdb1a1a033403782591ab6029c37a86f90fe61f8c374870b0232036c00180dd1a42050c6498279028e483c115807f1909356e0c780c1017e356c6a991111a9610bc30a8d5e9ab7030405f84270856352c6af85a70c310c4e189818f055e181c67f926d1a1a04ac17680c1017e) (q (ReplayFast.packedGroup 6 0x185465e8c7f013a045c0c480bf0182000c30a8cbd24da329c0c38cb105ce1a642e6896298db02b41e386c78a96117204ec1170312061c0c283a90192000c93686990d8a027466f8c9105ce2d1459e8c990b9a31b43634c999abe12946574c919a6a329469e8c7d094a1ca464d8c04813b1b1408b8189030e0ea4064831b18da1b1c26f809d1a4131b621886b70da71ca464246c798fe355204ec00324da0ea406481170312169c0c3831b05ce061436380e30d8a02740a09175017e0cf426f8d5f190a1734369924319d90c6e69a8c7d09be0c6a363cccb0e5231b22d3cd0d18ee137c2d341178752033400181170d8e334208bc3a9019a0324638872919b2000c9368ccd0d8a33742e6869919a6045c173833b168a33541ee841b1669045e1d480cd019231c43948cd9000649b466686c519ba1734667809d028245d405c86a70c8a18e4669811705ce336c0c98c9901c61b4c9338cc919220592369c055007206dc369821899af335c38a814b23b5339635b8d0899c3337469e916d05ce08ac09b800d0425337e6498d068dff1bfc0534c7f8d6e354a61fc4f505ce173426f84e10022085c10c83e9187e1acc1848c7e999732b426f8caa997b357c26f91669967353c35b8d4a992f1dac64b4cb19a5e34d488884df1a61329e8fc84df1a19326e2e68d30992f341c12d8d3c99271c9c6884c91a45a0a8c16a43a9a51e0ea2644c0ad017e09e2640c055014e1be43f1876f0dee1fd439983b706720e7c2c681ff036a4a2c1094c7f838206fc2f790d09873000c936814115db0bb49048cc695a317341f6476b84b24a821d4c0030752346438892871a490ea606080bf075246c430a8d268ecf052c4fc43e586124342008c25905ce003c008813707ca08621d4c141000649b48ba8d0304b205b402a80a71a4a1be43f1870b028232e4001926d1a060b9c0b680550d4a4a1c6938767199e1adc69081931942038c08c83a9055e051c0a4814b191e31ec6b0824d22d51d9e0c487538d6e34823a8c3750b111c9e35b8d0c8e3b44446a94715a38a353c2138d548dfb1bd4053431b8e5234c2001c0c1017e185400141a19a4a166c68e4033a22234ba001c0330322000c031c06304be098467b40639a02097469e4003863600cc0c28191034202fc059869900c6340466e8d3d1abe000c6888229038a081467740038282331c036816d00aa45a405386f70fea1ccc38980c1015a02cc17381b9042608ac8b68131026a000c26f8d5507ea0fec8e484318e52321a031c31b006606440d0814100c633fc69a8cc30862343417386fd085610bc383d1ad1aa51bf62188d0d03720504661806d02da03040598055014e1bdc37c87f50fc61ccc3b782190b9a354c88883f91a960cdc1a48591253e350a218c0bf01661a64114811d838a08146764063806606442188063023a02fc1028ce280c710c40a08063197110c6218831b028205b406080b300aa1bf41768cb50e0e45d465b9209014e173488883f90df2474c65f833706921f8c65e876f253d1c1e0a09269040a32ca37ec033030a064437e86b719a51bf6218831b02da015403680a700c61bd43f986e90066064435b806d017e02cc34c8d07044a49e41158aed18f9053635b8d0680c710c418d816d00aa01b405386f90fc61dbc37b87f50ef21ccc38986f50fe61ba4019818503220304059814d22220fd41fc83fb066e0d2439486fd0e0e018c640814b23ed1c1e0368cf918ea00ec0a5808080c701b402a8591073e018c1db91c918fd1bf602a8ccb19ae3354371c591253d0536036843102da1a6408b86b719ee1c1c61e8d3109be17345a2821507d60fb417282e90d62053208bc699022e334a307c5cd16890c6e0198185032206840a080bf0d3203340648cb119a6336c66e8ccf18e249e43948ccd022f336417385cd09be2d12019c033017e02cc34c8c9d022e327c11481c5040a326a08bc033018202fc9128033193a095c0d08cad2512045c0a08c9700da30e40b680bf00aa1a6418d8cab09be17345a286b10d6e0b941748ca52322326406680a70dee1fd438987330ef208541f583ed029b17bc0078343068a43440a681328637045c0a08c9700da05b406080b300aa44441fa83f919520fec016801d066e0d242c88ca700760edc1cf876b0eda1dbc3f987f50fc61d9c36486f906da004c053847101be03340648c89193231b40b08114834300cc0a086450c721a640ca819305b6329464b8c9d040a328464d9269193e0b9c3628caf034207c43028ada834300cc0c98c9d19421b140a08c97032a32941028c9b24d2327c173811700da09740c48c99019a05b402a81a1195e190431c869904322d2439985b50fea444437b8cab0856029a0d0c19300661b142fe8cae822f02fc0598699036a06e41148c9e8067191431c81170066068438e8ad106160b6c159825d028205b40608055040a0c6c3938cb9196649a491e88890dfa32da18dc205056609740b680c1017e015403686e3199e490494981b905ce0c6c3a887530fc61f44392860f03e61c5466e46e38566062464886e3061e04bc28a89ed034e2b9a371c6990dc62b4a646c5cd1a0d1c7638e8ad1806602b405f8c8d23222b42646c0ad017e0a0468c47e18ff61f8431b471d834200cc08b86450c720c2c16d871d191a324605680bf05023482646c189015a) (ReplayFast.packedGroup 6 0x31c03686991abe310418980d905ce06e45a28135026e084c5a186b519c2037c07380e504560c242f1858f21a232540a8916f190d0f9621c806307ca10d465943e58c8218e41cb85b5192205e40368055014e1be43f18725018602dc063869907ca16445a182e706321adc68691bf03e50f960bc806d00aa029c37b87f50ef21ccc38980c70d32357c6208313086632f417381b900222d1409a813704260f9c2e585cf0d6a140407380e507c932c63fa8778994f01dc13180c4993701e41fa4c9199fe1adc6804c7599e21b3c63a4c858ef631ee2da8c738b2217f46114c7198fa1b3c6834c6f816206c23b7d2010ef51bd6053918f0235001605386f50df21fcc3f186df0ede019c002839c987f04ac34c816f23b2334c166832a987703443594c3780f20fe2599c5ff238d2b6e59a860516651d9e15985cd15b51ace02f82650189138686f8cce89bb437c66686cf18e1086668886cf190d06de38987330ef206da10bc079087a0fe41a480030a4e0fd417392750e52437c22686a70256059c34c8d1b18f6333c1db8766838302c4061827c836f0b9c12c817900da1a6427084dd002217341f482191156085c1fd85ef001a06dc0e081bf04561acc0988147061201f48688c371876011c04b47c78f8e1fec61cc8090d712d261eb91f9085e344461c82691a05031e0638b2d8006229621b852a8627344403b92371a02081418946d384e6185208ec445023a02746814431884e045c685412d84ba33ca08ec44524e9031e64880c7025a047409383dd1a69049e218806d02f20b9c093443181921b4a093cd212222357c6a5842f04b6015405386f90fc61c942188d5f04b6352c00180550c8218e434c8cff0b6a06e42c881f3114a0abc159812719590476063812d1a1a348403c8263023904b664880c71abe354c09680cd0192336c6908c85233a34d43678d0d0b9a0b9c92b8d5f187e17fc32086390d322d2403285ad07922cb261fccff1abe190431c86991a9616d4371c59116911b3e1319278825b031c6a9812d1a6a031c1eecd21066f000c8cd412d9922031c6af842b00da01540bc8261014e1bdc3fa87130e661de4096926d1a1a17341738c3f04320034098412d9922031c6af842b00da05e402a8261014e1bdc3fa873319fe04b468685cd05ce06e410c412d818e32446af842b00da05e402a8261014e348403b86f70fea1b2437a87f30dd2031c03680550d32098c93c82250452321411581b5006a020c03f83dd025a004a063cc911992031c19b86cf0e223462367ccc9018e10c600182650c5d0cde637826519a10c6e0588280818f332464880c708620cdc064831b04ce336219bcc911992031c218877b00f2030c1fc8349066e0954888929d02f601b402a80a70df21f8c3b786cf04ce3474653859119e51b3e648877b00aa32c467b86e31a5910c603c80c307f20d2419b825522224a740bd806d00aa1b3c05380c90d6e10c2367c6b70df21f8c3b7929d00aa353c6a283b70a360e72063ccc90006031c3178cd8818f031c6488c730ef6096c6649111253a05ec0368055014e1be43f186cf1a3a01e486d843307f20cdc2ff8c9a8d9f1b3c664462f80f218ba639cc91199231be35b8d270d9f01e4001862f886603642d3cc6f07f1031e00186990b4e031c936862f1a0d031e2d386cf018e09b41318d18818f1b3c64885a70ef633240018699018e31cc193806298e701e434c8229005e0fdc1fd81c5044a08ac31c91110c8216d494e817b00da015405386f50fe61ba40418c73011a17f42ff91c7025e29423bdc3251a791b3e2d38cc92222324494e817b00da01546888cf11a0e097c66580c70d9e1dea665c5a71a0e099c681477b8e16000c34c832b055e1dec64f92051a09169e2d38ccb04c6335266cc729194933566488cd18d6e349a665cc912529169e6648c91018e332c9369294818f01e40018699018e03242d382290042460a665cc910616018c664929d02f601b402a80a70dea1fcc37486b71995020e01a808298e731d41028c72999701e403686991a220894114822b005e07141fb8cef07f6103c01c8083190d332626f8cc9199634c41338d1e9997137c6488cbc98ff033463f8cd89993324426f80030d3232f41938d30997b1adc6aa4c919922482c1348d20823b1a6491b811c9923482c1348255018602d426f817b00da324488883f50e5210241fc8337194a18442c68d1d194f015421686cf193532960648c7a993701543b7839f076e346a648c2691a3d31fe8ce8d1e967b1a6403b822900421a9434c8077044a08a406281c5167931be01180c498db09d4193411d8452047467f4c39887e185259ec0d304a50ea634c814180ee09bc114802f087e0fe208bc439013b09bc30a4003817e03040a083a90192000c63787290c2a30e2001c3a90192030405f8699022e061c0c4809d23b631fc30a8003167a34d46a98d5f05ce183a59ec00318fe0ea406480c1013a476c08b81870d3231b45a28b3d0d6e326a59ecc7f0d3231b405f80c10c2a045c0c28caf167a127c28b8d570a962cfa636c003017e03041d4809d0c2a31fc06491db022e061c0c282e7194a34f469885cd18da475c6994c6d822e061c060809d00060b9c6368d2e800702fc06080030c2a045c0c4818724da337a63fc3a90192030404e91db022e06240c380bf1962)))) (q (q (ReplayFast.packedGroup 6 0x4dc29582630022031c10b832b0d3201d4001814501b645c400882ed00aa01c421585cd19e2327c15981190e1a1f4437d80a7019a032466686cb18ed085e00880c70d3201d4001814501b645c402a8d111abe0c94037929d0e1a1f4437d8217014d0fae0088003197e331c8aa921c82a30f74001852b024e0f74008800302a201e41fc802d22b2487a0a8c127072e018c1ee801105da000c38a8151026e098c649806f19ca1a6403a8003028a036c8b88011018e32bc64c8d010566478c10bc0cd0192085a09bc6a70d3204da1f2c01115d90f76058834581860a021a1c01105da000c663862f24110cae35b8706823b109400882ed00aa047403780a70df21f8c38583250b9a33f410c8caa864b015465782191a01047621280c3016e015408e8cf1193e01c415980a7231e47ca189c17d195e32ac166c5cd193d08661598118842f33743658c8682a3004490f413780ea46540a2801f01d604dc062414d894a046a09bc0d101aa05aa09ad1a10dbd049e21c927481cf004400186991976341c03a80e6823b004400186991982342c073d1b50289031e0be8181195a45c466140118006031c00880cd01ce04746528ccf0e5231fc0938325026e347421a814d1a0617340328135175d049e13a9190823b0cdc073c011019a047409380c7042e0474073877b00060864132862f02a234c210cc217018e0044064811d01ce31f43bd87291a62173410c8217023a1dec0638011019231f43948d310b9a01945d783c91a71086667b877b0c8218e42da8d2f0b22308a073c0e7042f004408e80cd042e049e2708126842f0044064811d019a086426e8c71042e49b439342178022032463a80cd09ba047410c8003018e085c1668cb300c2163a166c6410c720e5c2c885b511da163a10bc0c7023a190431c84350b6a31cc65941358792349208ec43924ea000c1668d1901cf0b9c063869912b5004600880e705ca0474073842524010476073801105ca004468c811d01ce000c10b8d1d235e10a409a430f87c60c3a10bc0e70022109c2168d1f042e348208ec0e700220474172d1b11a4d047607382e5062647e4214811d1a190c4e5a4843085cb109404e42cd9a0609bc59e421384e6482a08bc3fb08b1039e00880c70006039c08b8d27026e34748d78435029a340c0a8c5cd137905361368b3c826f1c446798d270c8218e43528699072e16442da8c231686081409b820d0b9a084468f8ab90e52093a09bcd0304da338a08bc0e7061617e421c876e81cf00440738b2d024d039e0088d1902f2045c0738d02826b455469041279a321d4c69340e780da01540089161014e1bdc3fa8713041a031c001869924de227c09b80db01c6048c65040e59a4212946504011818e000c008805f24da0994072842501ce1854093877b01b2031430588f0824f4a740638003068a45541f240e7884a09941cb862f24ea1c52072c01104ca000c0728179187e467486f815081cb004413280030d320c9c072801104ca49b402f80c70006039c30a814d07d6049c09a414d8ef6036431783f50189049e34c8126826b053468840e7886e10e407381350d6e0d1209ac4351a5d039e21c84351a9d03960088265018e000c34c80e506560abc1099275064a04d4073852b07b9084e07280110006099434c832b055e031c21c8325026a039c21b83dc826b0394008800304ca1a6419582cd24da031c0368055193e18bc12d8cab014e0c4c65886f681cf01b407184a5180a18348f140e58022099493680c700da000c02a80e50c2a325c05386f70fea1de4073834300220994072861500be031c001869905ca049e17388a301b20312072c01124da01b402a80e50872325c0538127086e34d2093c6f70fea1de421c801124da10dc09340e58022099493680c700da000c02a8439192e029c37b87f50ef20394073cd070ef618bc1898d3081cb01b402a80a70dee1fd43bc87330e2602c4008826500be031c34c82e505ce2d146408137026a1adc35a8d45001e003407380e51882436c1098cbd0612178c2e7871d07cd0fd62e58d3087d749b406380030a560d1634c8d4b1a1a357c88882e70c1e354a1a1c6f70fea1de4008926d000614ac093c0c700da357c68681271aa60c4e19e8ad085d3306428b8c0485cb1adc189415182f205ec69a4011866e0042019c64f21690046063801102a2109493a921707ea00ca0a8c011000605444528d3482a3004406c8c3d19ee031c036800300aa1a640bd815124ea018c3bd80a70dee1fd438987330ef20fd46978061222234c42e580c504c6341c0dc85cd15a22d1410a83eb001e0d0c1a282e905ca1ac42f781330e3b140486845cb80ee323447843f58ef633dc3208639072e31ea0a8c01119ee031c3208639086a10e46428d2e8023000c00884250a5605421f2c4250006149c063812b0d4e1c5403c83f50e52436c86f853d089a059c69f8cd71a920eec50e415182a24a746af842f08561c746594151884a49d2008cb2d07ca49d4648817900da01541f2927500c6029c063869902a20e5c88880110b960b9c6728b448b970184001858f8d6e343406c8ca6802305e40368055014e1bdc3fa87790e661c4c06386990626459c06c82e7037200441f388a3026a084c1fd807d028e08ac04a8c8682a3018c06386410c7216d46598c730dee1fd4399871302f2) (ReplayFast.packedGroup 6 0x1b4099439f80b60e7a03fc06b00fd0fa603883e8873b016c1ce43a180b60e820f9c05903e5047e02b811e8237015c08d411980ae04621f3c07107cd0206035808088f3194c23c447d8ca611f223dc65308f511de329847687db01c41f646758c9e19d233cc64f0cf111d632984748ed70c1485145718ca215c22b5c6510ad515b6328856c8ed31fac3e047478fd61d1a396c7eb0e591d9e3f587b48def1fec37b47658ff61dfa39dc7fb0e751b363f186cc8e071f8c38146fd8fe61bf23b1c7f30eed1d5e3b287628e9f1d943a747418eca1d02397c7650e5d1d4e3d687aa8e871eb43ce473f8f5a1e2a399c7ad0f011c6e3d6871a8e4f1f6c3e547258fb61f0a391c7db0ee91c763ed87b68c6f201c31b4715900e1f12389c8070f791c363ab879285131f44144470b8fa21e42383c7d10e451b263fa86c88df71fd43b446a190061a8237cc8010d411bde3fc86a08dc71fdc35046d38ffe1a82368c7fd0d4118de3ef86368a071e8428142898e860a22009c6d100251b3636680128d931b24009413182de04c2367c05f24691b2e335914c8d6b01dc89346b180ee4492317c0d721dd025e0398096812701cc04941fd80be07f21f9c07907e50fde03c83f68403017c10041ff80be07fa101c05f040508a603b8228844301dc110422380ee088a112c0770449186603b90cc844f01dc11342f98d320be21d5c061075504a602e8128812301cc048408f80e6023a04ac0730129048e02e812285f71a6417d42f78d320bda307c075215d04fe03a813e827b01d409e414380ea050a1d6c06107590ebe03083ae843301dc10c460d800647a2305c34f21fd173e0018c628b97000c630458f80063172270c00318b513760018c4e8863000c62543f98006311a1fac00318890fae2f886ae87cb0614090c05d02410ec6074812580ba0492098c06d01be052409843438836116219bc7db0e7d0cae20f854c864b17d412643138afe0e3a176c061076106260c4852a85cb035c22c42cd8a2e2aaa0dbc03f0d32099c08ed297064d00fe01f806281cf037408c403f826e0474132805f007e000c0db8c6901ce01d40c7812c836f06dc0a242198d32493a10bc00318ad047609b803f22e2191431c82db0256488403a80030d32317c0938c690b9a31441318229005645640c780e6807f00fc936811d15da09cc309859d198906de132859d0c25047608e80628343070c0f4414d815a02c4295411d826e04740018c5e823b00fc08e814d24da099402f80030d3231a4628842b0b9a0b9c4558b45036e1fd43b6812d0326311c0d08c5d000649b462882e71666167c63341a188560cf434c88a7000617fc1cf83a107661284872853d18c1053608e803f04ca481a0a2c00318cd04760018c59024e047206dc077219d031e1378618814f1bec053403f807e018e0018c54807f051409b800318be085c03180c70d4e191431c814d05b606840c480db24d21b3c0b3806d0006313c6238c69189631346218059056610ac01f814b019627d48e483e113e1036e3228639029a0b6c06d82178d8a031a0d0c0c7018249d408e40db8006036c6284151800631a20a6c0c7018249d40c9811c828b000c62440c7818e04de0018c58818f1a64063807704c608a40108127023a04b606c8437018904760018c6901cf1adc63140e593d60c544fb40db85ce000c34c8c4f188e1d9c63440c7818e049c57680030c8218e434c8c4f18b2317c63482e70b9a2d1487191550b6a1b8c62e40c780063142008c2690501000e008807900061a640728145005a0fe406180e68023004417680db018e039c13682750239039e34c8003064e031a072c13701b70cdc063c0e71a32039c063807900061a6409b8145005a0542063c12d018e49b40738011023a0bb2063c0e501ce0044001813722e2036c0be80c722aa32a206dc0e701ca46bc096806301ce04dc17280710d3201d4001814501b60c948b88055014e1be43f1870b00aa328410c8cf281cb04b4073801105da039493683e522e20c94189876b165a0f9434c80750006051406d9171072e1c5400882ed00aa068403880a70df21f8c3858217029a173464c811a829b01540a68d0c842f0b3465741a180aa342c6558d5300de129437a411d9a3e340c2e68d2681cb004407280c7086e0d0a072c0e7025a018c0d0869900ea000c0a280db005645c4192811d0a5604b403180e7034201d48b883250d32000c0a2802b01b604741cb871500aa085c05386f90fc61c2c195812d01ce018c0d091710d3201d4001814501b60c941cb871501c9085e31c83970c8216d40388d551956354c6a384a511bd039668f92831942039403891e2823b1a640618229023906860088cc700222cb490e412d81ce10e4096813700ea000c34c8145003e00b40738d1d03420ec2096c4390da610e410b834301ce0c9430a826f025a347a1a1c011000614ac0634325800603348d98ca4825b0cf42138071025a1a6403a8003028a036c8b88055014e1bdc37c87f50fc61b243858d03064a0cae64e91e102350c9634c80750006051407580db00aa06e40098037191d085e0738137802232e2073c01105da000c34c8127026e32ec3bd8075028a00b407385cd1a62054621983f881cf04dc07382631a0d04de093800307ba05449368265026e0d0a0a8c151024e018c1ee800307d6)) (q (ReplayFast.packedGroup 6 0x34428ebc7d50c4546d62ad91b4a3a70a4408582aaa39b13bc28a84e2a39317ec2ac85d0a38f17d4046824ea38b0dc41c08030a37f17b418281d9046942be18a90aea37b012404b51bb9b523f1c1db8fc8a3733ed47e585cd1fa546de3b387d6a36b16e42c151b38b0a192415251b183b215c28d7c0b7015211728d6c02703f946ae32582a6a35342c435d51a38e7e11d28cec4f51d4d45d6350874f24193a6e32b8ea69d3301cc03b85f322e938be74c8e9b05ce38ba8cdc4c90925465e03980750a1a04440b4519589623252717c07300ea38bc74d4e69845e39a27c8c65d1d4f193c9194e9980ee3a647c8814b029e3a9a7c8ce9900e601dc70781491c893a460ec8e90995313dc6544f8d8da23b7e3f486789953193c25d86f90da21cfc6544e9180ee3a4476f82e71f2d3b7e7c88edf05663e32792c3e109c53c6623284769da3009400b81149d2301d47924e2f9c5e0acc7488ed102a6388a74bc5550ad938be03980751e323a5c0a98e2e9e371c9c3a647d98fb21b4a74cc07300ee01d47188f1b02a63a628c8c24f231f02d40548280a2eb078c1285169900a1aea78ec64905553aa62ee85e910fd39d673a8f389d3701cc03a8e479d3645a4754814f1c8d3a6e74d8f1ca2e3091413e516f8a2a13928b6c6db08ed32b665686d099db33b423a516b8c9e325274dce9b02a638da8b4c1490296384a727c14f1c9d39d673a814b1ed1459e13581cb03fd4596024809283a307440e9864ca2c319340e982fca2ab070c0ff514d8a5202b422d512780e210a437e5125831a0bcc09e511f8cbe1aea88ac0d521ff061c06250fb886a1162877c263046e071411050e3805a351c8558114a1a3179469250cf8aaa432a866c571216b432433a50af860a0cba2b7c5550add428e02787fca03719dc1829230a0330c1486c4d5f8c3a356e36c87ec98e331c41ce4d57a45213926aac4df07cd354e3a986f88f83010c3e04d4f80ee09b40624d4d84e207f2380c3bb08e6019c38081009a9703dc8ab46f580ae1bd26a4c04f0061351e2b08d458cde19326a1c5890be217cc04b4d3f831603c40944cfd887633f269ec5d31a730c2c10682f69a6b1d0c407879b0e4e17f42e88d338c561ae2141c0d1012509ee14180af04f534c6287808d02d534be2ff861c9a5b42c435c4d2793fa0c1c58f4d258aa615b2690c463095a11da68fc5951a3b1c4c3d84d1188c6344268dc753101d3446256921908ee1e1c4054d0f8a0a124a686c0eb0279342e2fe86ba9a130de424d4d078c721aba682c4931a07191c2c14d0184da0ca266fc2ff19bd33fe069845a99fb0d3c1d543958ece1f221c5c38b003a0e5267dc6d319f31b643114cf781a6024a679c04908260d241c64cf18d1e18ec2c24cef8c921622676c73f0df133ae21982e499cf1b043574ce58a2a13bc29a4ce38fce48aa647c5df191d33863c287b30ad618c423a44eb8a3613aa664c5dd1991337e18882ee99bb078c1554cdb851a0aaa66cc5f90d71335e1be849a99ab1b4c39385d699a7191c2c28583009e0d2c1c64cd185160aa2667c7150e7133361c1858899971fa49154cc98bfa1752662c30b05f1330e38a877c997b1e1428b8cbb8f4e14ca65cc37d223d32ce2af8030995f14542734cad8f0e11da655c26d064d32a63f484770c5a19ca201c5e7080532962af855d0061055e27d815699431c543714c7f89e231fa64fd23f065d32760d481a7018932660eb8c9782220aaa64ad2310ce5324e14682f6992307141114c8f80e201bc6404c8d8fd21f220abc06d00d60c1c0ce8156990f497c3cc8c858fd219ca640c5550bad31fe23284e887870d1c1e1910c98fb01240484c7b807a015c0658c7501ce33a43744c7582a601fa639c50902d531c609a806698d3319c80f83bb2031319e1db83b92035318e0c580f1027931862fa842298bf02c405786148fff01fc3ff81a298bb05f4159811898b703ac0c18159027931660f4828f054d315e1a387f68f03095c0dc878098ab030c22c4c518a921aba627c187036131360748c4b8322048a624c1950a51311e1e9832a988b036413e4c4381d2048a620c5650c9930fe0398168987b03a493e427f84ce09fa1a9c35306a219325a4c54b08a92d0e2a681ac967b099c50e4b338ef60e32596c54d05020a0c061808d08b52bb61e383ae8f5b091c3d64ad185160a9250ec0d9050127d622082ec93d7498c04048f1832604a2476c26904f9237e05f81aa9157096c8e148a7817e43aa451c50b0d5d227e1338280825b099c0ca812c8ff306543fc4807822a03b4152480386720e72400c1a301021ffe8ea871e8ffb1dec1c847fb89fa1a823fcc27521f51c0e38186ec8fef110488647f589e643623f9c50b09291fae21a910c8fc70a7432647df8236442c00942d9819e0b623edc2490d5d1f46017838e8f9744040f447c58a62127c0d1923902351f0e37e91968f8311cc08047bd84ea185a3dbc28d05f91ed62a681b08f5b107c04947ab8eae1a823d0c5e50ded1e760c891ea8f27034c20d80928f230d1c1c8478b8e6e08523c0c07f249208523bfc6a10eae0cba3bdc34d069619323bcc0d708ad0cae34685c685b31174195845885a30b4431f82d88eef01ac93247758d324452073c17101cd020e03580828edf000c871406780aa019a2b7c6510add085603782148267) (q (ReplayFast.packedGroup 6 0xfd424781bd07220a8c25485850d1a135274ac6d90eae187434e832c8953123c32084a887eb21c47ca850707ea0ecc74a44a989521a2c26a45938bfe164a36dc6db0cf13ade2ff8315223d36061d98d81042e21c405e80ab08ba3a563c68c509c3b152c90e4d818766008c00a88710916105c1c64d7d9afa37541dd90449afb0ee41da8dd290e321c41d98023003e005470e85070a1214141c68d7d022a36026bfc65b0ce535f600f8015022a01846be8d7f07763b0a6bec3b9076a35f270ec871076602f40558457082e387492b8d8180c2360476483b71d89387643886a70d5a0ecc05e80ab08ae1aac9404d79893a20e2438d23700ba35e474a83b91de648dc6bc8e95077240b408c8e95246e35e470e83b91d7a12941d980bd015611644388c669d2b48dc030805d1de2046491b8d791c3a0ecc05e80ab00c23aec634901f093e408c43884589c3b35e491b90050772487a6bcc06100ba387491b8dc9023235e491b8e951b9937de0308df69d2b01846e280ab076602f422c849d076a370c438c78d0546106c12988711d2a3ac603186ae9d2b1a2447190a91ab648aa6bcd2371af134b61d9925691b342141dd90948dab0edc1dc908a8377129446c4119876604647ca81bb0daa34b41db83b91d2a3adc1d983b707723a5475880031d8f02f405d80ab1d8e116274ace950a76422275bc6d51a5a3e540dd8eb100060ecc3578c670f1b02f4055878c9a5b1b547ca8119037634b429d8eb100060ecc05e80bb0156018422c8eb718d23b1e878827c9d6f02ac1d980bd08b23e5408c81bb0daa34b429d8eb10832350600186ae9a5b3ac400183b3017a02ac03090930776420c6a08d2c9d6302ec0308eb10a82462a758c0bb077215049304ea58dba48aa74ac023002a1244283838c9c3b37546c492891bad372e6fb83b51bdd360e1da8dc48dab1b5405d8a1d1b9535060118015082e12441c64d2d8d5e1e3620c845883773e541d981bb0a7a15142a48dd91c02173c3468dcb24ee1aba254c48f24f606f624781bc89471a341d984d4873313c478c41bb9f2a06ec1db8399099612ac42988390cb619cc3f2878d095211a441e439980060ecc05e80ab0a8a152441b86af06ce11642f8884483773e5408c853d037506f60118015072217c41c641bb80060ecc0118015037615241cc848f072206f41c643998a963dfa0dec5f124f506ee030805f037641447ed82a3040a3eb20ddc0cd09560ecc02f805d00a615142a48d2d0996123c41c881310a63c446a0904b1fb20e6c1cc865b094619cc3f281bb037a09746bad069167a4072696c003017a02ac696908d20961a343578d7388b217c42e44d2d8006008c00a839107d60e321a0c6731a5a1f9215ac2a324f1046603081191afe3b2c1d980bd01563e5429e85431d920eec76183410686018474f8ead02c60ad470b41f38a7a117208cd28710820ecc0f983b70772046436ac0bd017214aa1a0c0bd017202ac00f813f068631ca08cc3f500be01740298ecf1d6e3a54763854b0a923ac419f8419023235d4752433f817a02ac22c411981c605c406683fb0812106c7668e1d084e052c08c42b5829620520f9cd83076607cc922925709ae36020f9c05d1ae64a2429e8d80837b05c491186d503e60abc16f41bb837a06ec31b42b18b22097c8e191c10742003c1a0833f23c60ad415886730c6e1f92944c4a110714a1e2968f94a50b15542ef856ca507156c2c252818a1649ee00f801521aa045293cc5c90b8e156c2c45277817602ac2e485f304f916ce2a9856a8b5f16cc31d85aea463416c1dc90529f2b0ecc90e46fd9f2a48c208cc06b006a020437686e9233e1bf40f781188e07054c3814f21a4ee3c840a78e4aa4ef054c0a48e3a9b2f195c35c4d77867a0f9a6bac0b9003e435409f4d679ace35dc6b1814b1ae9359e93b8d67029e365a93bc15302923592381c0810e060402938c0bb0156017c2dd8281247a3ee2937c4f70a6946c62f691b0a4d317cc357526788c611d2916c66d05ba48b2927c2051b9149169279244a4cb0c2c16d5257908220bc2598838a48b491492b92638176498650e902aa4af495c02e80bb143a3bd291ed23d103d495e41c84a100c202ec8c5ca1d2041047e0f9918b023d493e05e80b90a51427e05c9097815606c27f0cfe1212e164484f524ba0a2164483052498c2a16ca922d2452492207c05e80bb017220ac19483150a5240fa924c0bb0172017c02e82d10cda0b5c1498326a48b2104255924505ba207a922c82b062a44e440787530a661a7c4159243862a44e4920c32d247f1d5c4085225a44a0e4291ec1f1109148e620b86aea46f02ec0558280a46b08dc13c5233909220bc1cd8838a463017c7dc4f95840a3e52917c5f303c633bc152522d80be017414582d6a44b018402f92218ab616c290fc0612005487605e80ab08b9486e323864b03a9485e0c58122a4270ce41da839ca4231434249520f803a008c014802f2156125a1d5c443075531be0608c6ea413453c0fe520786ae1932902c7270f3547e609182daa3ef017c0ff8027018947d63f387b30ad547ce34c86aea3bb17ac8ee51e988d60e3a8f3c4cd22a547961b391e18aaa15aa8eec3650ad5476e0c38d4e8f8f177428a91db0c6218b43e385d0a3b714542ee8d35239947662f284f709720d9c6704d1189ee) (ReplayFast.packedGroup 6 0x154c8fa8674800702f405583b308ba0194001801f02320ecc02e84a307720edc78780e71c5a03f41fc8edb02a631cc40a43f98766128c1dc805d076e3c3c3c683f90a99128e02e83b31b220ed46c6878d1a5a128c6bc8d92894701741fc90e687eb143c0b540659f2a000c00f8119076601941db80370a8a14f42a4854b0a5a01741fc80bd01561abc381878d1dae3c4471480cd02ea045c25440658006350403243418afe0c4e14582aa80070c4c1d98e1d076602f4055800308b90cfe2858498800704641a0801f076e0cfc18980dd076602ec02f852d0a9214f42a284a3019a0fd47ec80030a810fd61fa801e86bb0d7433c44a3a46e3d821a0c313003e0ecc1a086f109ad0d061898065003e0d04429868d107214f42528e0086830cfc18984ab003e046407e83b300c2017c33888392466135425284a70a0a1264339863d0c8e1f942da90b119b10cfe18980650682128c1d9868d0b920ecc1c1833e89470c4c03284a306811bf6278846508e90d0618983b3068214b426b83410a5a007c378c3f524890d061898065003e0ecc011801510820d0434284cb244a48ca1a0c34110a50d763f384f108ca0d721a0c3130956007c1d9806100be20e41a092328ddb179430d4341894a129c2d785f906811b3601e84a88d93354c29c454182e203742a0919f0e42068c0a98a1d1cd5000e2968171019a000c05d80ab002a039c2a0919f0e42068c1028147011e0a043ed8f988a83020c62e8d7486bb1e1423a434388de1932189cf950626007c1fa83430a76150400183b306ba007c7ca831307ea0d0c1d980030f1a439a1dfc153029238fa1aecec718cd0d0e00f83b924c50c4e1899289003d0c4e91b8dc884fb0cd429c87530ec1095e2f890d483df18f432582da80cb0ecc05e80ab08ba01740328d89003e4a2441c8dd7094a14f46ec40e7817a02ac1a1406580ca007c1db80bb01ce287480040e7842e0ecc05e80ab004600543c680e7246e1bf42bf838f082e1abc887845c81cf0ecc05e80ab01ce415c0f6c40908b1039e00f811900be3f4480482051f4a017478180dd00c248c401b83b300a601c4213833d04ae1c2470e8f6f01ce05c40f681ef2385095e02f8fd1017602ac02986c9246a3fba09ec5490a8a1aba041c17f094a046a00fc083003e0ecc3c6813c8107007c1df808300c20ecc70e8c68827b02f4055845d00c2163c2a64083817643aa00fc3bf0232018402f827d1eb23d8c00f813d048608147a8401f80c200dc72580c9003e020c376807f045604f605d80ab04f1020e030805d1db2037402f8f59233e317459e8f72803f0184725805d1db2037402f8f59006e02ec05c80ab003e051c790813d05c208147a88279045608dc7ae805f00c23d640dc8257019201ac1d980530046005492d87350e6e1b34378820501063d441fd835d1f060c4c7bd427d876602f4055827d08b907b68cf80dd01ce07b436646f3840a3e6a13ec3bf02321bfc37980610b1e03f41d980bd01561c0c40a8459017602ac0308d31083609f463447038a8a1dba37fc11901fa31cc40a80b9028e007c0308119077e1bcc09f8f208de705240a380b90156007c00a80910a0e106c09f80610b1e0ecc7a1876f07763d1a1dfc3bf107113760a984dc8d9301bc0dc86c889bb032c04044a982a620021dfcdf70232018402e8d8f1f2a12a46d180dd01fa0ecc05e80ab08b20fec28383bf1be612bc41b849b083635b401e80cb0e050efe0308dd509561a346c083be8953018402e8d8f0a86152c6fa849f1be50fae2c182b18c8e126208cc3b3017a02ac08c845c837b02f405d8616823312a4438811900c206f415883eb0a96368a1f5c54b1b4e1a342a484d90a8a0ecc75d42b1837a12a4438854b1b3d06f626e84a9037a21c408c83b300c205d415882171baa374c21683390a8a0fac379876f1ad51bce37980bd0156014c00f806b0196010437f825d04ae11646e88db307f602040a3814b224a36621f5c0611baa01746c484a5085a02f405d8773074216342c886171bb90ac625488710766151415880610b1e15241f5476f8a92234c35743eb8d5e02f405d80ab00c211642fa827d1b890ac61d988710952151408c876f11a605d402e83eb1b2a35c406582b091a702f4055841f08b10fae43883eb099615143b783b31ae50fae43884a902320ecc02e83eb094a13543468d9487d70ecc43881bd09520fac26a476f82321364628887089b3144405e80b900ba008c00f83f9186e4564252876f11ad0ac60358871037a12a408c84a507d610b426e84ab0766014c6328d85028a13642a486af0bb6238c15888c79abe19e21f5c01f002a1a3436084cb1b0a37bc0a288d3022a0d9c1b1850911ba0fac4634d41876601741fc8d950a8a15243468eba89bb12a443883b300be36a46d785450a921a3402f84dd1d7512a643883b300c2017c00184a91a823f2475a8fdd0d1a487426c85491d7735cc3574d4190e23aec7ca85490a8a350226cc01f002a123408a850909b13aee75d84a9076602f405d80ab00c211642fa827d20053aee2548ebb017602ac0308205204645c47d74ebb90e20ecc3468d73817a02ac6b94e938ab6160a6c0c72310a61fb433c44a9837a0edc08c83f500be017477e8e931dd20a8c1028ee287eb129441c41bd837a0ecc19f41bd9b0221c41d98023002a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b5e28d86b8a5a74b4c58452d5961213cc57c52d38bfa332496685d1041a0c2c31882fb025613a2967ccc9259a0834185926b259d4b46336829323f30bdc17c8541027204ec8fc475d8e7a1d7419683350616066417b816b041a01ec11952cf862a2c242758b02a59b17f42e8862b0d750cc639e875d0ed608d4106807b05ee05ac185819906614b2e25f8f8ca5931bdc3ad8334a58f17a456452c589ee13bc5f852c386920fda960c5e70bd22a62561c5e90bca2b0a95fc3571f5d4af6022808ea57713e42778bd2a57313ec2778a489f2f14547cb52b7862a4862588cb11062a2e0295ac66f0ac61932959c51b0a2a303a956c6470c7a4ab2958c2fd05f209b41114b13962613bc58552af941e13bc50852ad83f216d2955c30b05f54aa68648672a54f01341c752a58c9e3e32951c21d04a14a8624c835b0add498e2ef9262a27b0a4c18e82f6993f0c5433b8c9f0fca14bc89e4cc5a29204ac662529f862a436294ec699052619b43264aff95fa13bc57f528b953e13bc5504a31a51613bc27a8a30a5172fac27d8a2ea16b177c85a91e0a39347248c0928aa53717b437b47b98f7247828d1c3671af21ee68d187b8a52b13fc94a529989e213dc60c529786d233b294ac4f109ee290a949c69921a94a460278390a517181432f86b8a5131194676528783b2432a940c4bb24f7195c93bc305192949be18286f8a4db13c427e84f7179949ae09582faa4c7178c53d4c81841a3202202c4fd060a1012930c5170d71496e27e86d29967162c2c283871965495e9208f50a4671d4c28b8532a46319243ba52258526487e33782d6a42f1d5c9294d1b8a2e346a676c65319d9365613782f6900334e435d440586d2178432986f90da236543998767080a08bc400520786aa481a604c4b10976302254ac5df15292f6e5ed85ed0bd62a625edcac30bde2f6a54ac5e30bc22a528fac46108ed479621f85b4a3c7000c446519b808e02428c5c19d0efd45f618a8afea2e30c54197514d803a0242897c0d3012144568648678a1e717ac00f5093862a2bf2606c4b11819423617b818d027d422e2aa85df2113440c2b6508586aa03e48838c36a107142c2048433092611ac61b5057896e2612828c43308b9411633585b4a03b02c461b4fef833a27027edc10900613f66330851b23a13ebe2198c369f5b03041944f9d8a3630327cdc19d12393e660168c369f2f145c6004f95897e12dc6064c9f862a327a7c1d2790b15363e32d8d8e9eff098c1144f7b805600b411480c3186d3c8e05f80c11e453dce3cb8cba9ec717947c64f618256059a7aec44f01893d6693586729903177c6404f518cc60c5435d4f4786ae30da6b5c47b0e7e1ee266accd50c4e18a42eb920509d133563718cd50f2a35aa7a1c1d3038a1612791c229005e30da665cccb10153c6625d84bd17653c3e1bd91b49dfb062c078813e9dd3035c22e4ee382560be276dc5b70ab63b3a749c5b71d253b668bf8c5c9daf197c2ff86b89d9f19ac2d54b8b8bfe2e2a5fec5ff17f93b3628a851717bd3b2e87c864c9d93146c9214ec788ca31fc762d12f08e9302e28d8c0a9d8702fc0d846dd8dba19ca2ecc5590c0a176268dd2191a3649ba75dc5b50b5a16ec8864eb58b7616b2734c37b0b11393e2fe90b29c971c9c40686ba993f327c33b4e2d870e07942c44daf8cc60c546d74e298bfe447a70ec1830189338e37b8ce29c0325b41cd89748d9306743644df78bca1a826fac4b909762ee2650ccc90bba32826f9c263050137be6468cc89bbb19446ca4dd3839609ac1144dc7897212b44bf4db38cbe36be0f881189b4712d44ce4d9f830606ba6cac5df0aaa33526c7c4b519291ffe06587fe8f8b05d43e2400b8086002a366c0cb0d99164e32f85929b1b39a47cb4d81819a068a46cc437229920062ef88008dab1b5446c47c78bfa1f1a6bcc5df23c934d62ee8d349aeb036487d4d7384ce445263ac03d18e913ae23484ea995f13bc6574777806a1dda6b8c50523350aee0e682ba9a4f063c2544d21831e04fa26ec03d09b9331e0c281228adf177c2b74cc181e2485a65fc315227132de27b8d208f5b034c3d64cb58d8243ca1d4c06d00e233048888cbf00de32dc9368cb50752331c32086391a4d173e34c8143005a464c0608c37031a00fa26cc0b900c2163c05e84d90a56173a6b6c18f0c1d186613586189aa710541208d530126006c00e822301860fca6b5c63109d1354e05780b1044600bc1f94d41888a09bc0624d2d9f3a08146e34d278b2216d44254d1f80e2238485288ee99b3070c0fe4c7185260b4a633c4cb0d25319639d823298bb1f5430e4c5183b217b4692410384ca080a005c473020500160028001001631c215dc2bb04012ede0e1820091c7188c6ad867891bb0a3417c48d781a60252469c43f018d21c669382ff0606282a39bc4f10e6d210682b90630b9a3fba400c3690add1e362ee85e70bca2f6a3b7c5e9154d1cde27f84fd14490efe1df8e4f1e451cd628284948e07267c27a89108dff17fc2fe8bb68de719bc2ad85aa8de346dc30e46b1838a07a2309c563006118461a387ea8757166c1d5454183961ac2293c6f31f7512a621e8526894f03c48be44a383220ca21fcc6110186184a08cc5ff0d76202c3a38769056e18cc2ca40e78aa643442ff8d1e80cb17ac2b5401f8cb2) (ReplayFast.packedGroup 6 0x4acc96c4af9a622021c1468af9177a0f7e1f083de95f3194c988808724da2e145ac8a93060a4364185831519262be45cbc5410cda0b746384b8588ca194c1469311010e49b41f08ca125b2146c556830516e12d461ae8a8306f64b6c98685f10d862a3e2de92310b06162c03a813b027215749834a89a42e1a82543c3e113352a0e0438a8325e22632541c799095a4bdc3e34799851a1454277908519751c8e28b8c06897310cc64d44678bfa4b821efc5fd264218721aecb5106ba1b0c96d436386c645ba1edc28d0be24c4c09d933521064bfc2c1858506ea435a1dec51509ee195c25d8c850f32202c8b7914906c704ac18588dc86bb2d441468087077a4c441ae8bf915422fdc5f58b65177a193c919435d877a4c44043926d16a20f6c1ae8c2f17062f5c5d98abf1e320d8c98743db8ca62eb455a8b7907be306a1aec653077a4c44043926d16a20a341ed84670ca60d8c25c84bd06b912e656092331709119e5ec8b5915260f7e32b84bd24ed0f6e3298a88877b021c9368b51077a4c744cf83db154e2e7c5b58ba117fd0f6e54187c707c22a3a1dec08724da2d441468653077a37d41ed8c2725d22dfc93d8aba87b737d428a90850fce19e45dc913517b90ef6043926d16a22e5c9748653051a2a1c25c83bd16ae2f5493d8a90877b12e40a38363197a301c33c87e70fda1f943b2878522fe1c8c8588401080e11d423e911f077a0f7c1ed8467007a0e8407f9097a30e1db25cbc08724da2d441468515172e12e489a90850fce19e44cd508588ca1e143cb847508ee45bc1ad80fd02564c6a5cbd2f1172e2d2c54086570976178c182916a951f2d545e18a8f1743193c8424a83969a2e3c5418ba107c20c1432792aa976345fc858911e950f194c5d88a8725022d3a842c30525952d4684b8699051a4cd422a850f25b617c4344867b054a0a9c2ba81df0afe1dd40ae864d210a108a544d2c117662d445c98a8924670c14650521d85ba451a84bd233261a46bc90e83751e8717c47a1828d19260bf40c6813b260e442465982dd0042425a983c1df2672435a919d11b010e49b49199311177a2a4c5e68b59051a194c2328305260e2f1c371812b267f146c99ec79509c948ce043911b131a021c936911b0ca64cf45ab92e915222e4418284b90df248cc5e2533da236021c4bd852109a212e428a909aa67712bc4d65339a45a425a99bc4b31339425e14690830062425c05d832919254cd608681e70555446e1fd8454997b12e465e911aa6672dbc1828aaaa26b0d8c25c91350df94cc6067932f809205a2983d30725621dd400d802f071a161a996c5fd1ea1487698685f1243a4bfc2c1532b8a824ca615f82f69a030bf468082f8a64f197c5d453258702161a991c1c30b6134f63ea87d322fe42c435c86bf0c5634f2990c7d50fa645fc8588cc91a724b3298fc5fd0cc61ae261cc6f718714c562ad8586a32b196c8ca526da4da4c5298ed31d0bde1784553531d9782178c547531ba60e1dd4958858900361ab4067c16502d2033c04953198bfa186a98bc01b005e0e3298ad31509f213bc5dd5315977a13cc5f55313a60e1dd42c24d458ab63512974d2e90bc2178c548516f88ca45ba988d3110bc2178c549531197ae17bc55f52ff8abe157497f476f8bba1dba987c30525114c3628785f1003a02241c38fae99c713c467141198cc6046236dc6db08f14c1e324855f25614c1627b84f118354c0e60d846517f14c0627b84f116f145962318cec905f000c4174ec789e23b1a7a1cf43212d427e2778bf2a12f4c1c97f508380ea009c95840878a1a021c1c1837707120a340888c3f0556077c3ba916525fe04e484b4fdb8ab217ec2e940878a1a4c0c043828d0222126461f82ab08d611b40f390d70156427c9804d038d52160a043c50d0be24b6c8418d030846043c98280870926479c22e8687017a3f6c2c1530382224c0a983c0bb04454c0e286849908da11ac3258647187e4c0c34c86c30d5e4c1c2c381df03ce435c88380ab08b54c2e97a82f92613061c0b2517b84c645ea983c57d05554c0e0889302a60b17c428686470c9611ac666877502ba3eba981c5f10a1a126c24c84d70c8e0f4c2c15301812605aa17dc2f905f601dc97d44bf896a12fc4bf52ffa5f600c409d92b0a5fb260c25b89aca2cb30fc0b5816522ca04ec0558030a5f70a6414d8030987f01d461f52f98362059a7edc5f10a1a15747ed80731f5d4bde1f0898ea5eb05940b480cf03613ebe7d78422a313098c11147f5a5822f5c60c87f517051ad617b86b50c990406080918903454bce34c82990abe1932978c3e10f8d42962898f7321494b062ee92c0a23f15643028d3d223d4bbe2ee85e915754b1e2ee92c6a5db1aa4347526b841a49aa975c5b70d294ba655d85ef17a54b9e28b8b6ea5cb18f4240868ea5a74b441859241a4821aea7edc50d0c8e157c2ae8fdb09314b3e2fe92e507c24b4c967866325ae2dc2972cb591ea22be2918c5832462162a681c49b09321a1c6814ca187c213cc65086d30dc6083439390b105ee0c2c96652e388c2124a970cd5f24554b7e2d885ad0886443296ec5f11e1d4b6e2f89292a57f3d4418a9240a107143434c85f107064afc35785830d0e420a955c4ef0dc61e5436987270a2a32bc8e6812b0c6218b42eb91d1041a4aaa96ccd3509c5)) (q (ReplayFast.packedGroup 6 0x1ecc8bf8e97045a44d265bca9f20322d8a654c5ed0bbe2a9a640c67321923a5a615c4b113592b0e33987e70f661e1474b8ac308ed2f1e16f82a696e313dc25d86730fce1e1465b847708ca4ccc6544b1985be4422397c7bb0e5e428258bd1a90fa52c1e16e8b0695430c5419643ff862a17f492b435787fe0d5c549c08713810ffe1ff8357138929d616e85bb21ed24a62ef86f11d2d15be33084690a36355c35e446f8bbe44821ffc5df0ca20d5c1468a7507fe14344b88931154219b416e8c2b054d0ffe53a828d06ae11bc494811102560a9c15582dd03ae2c641ff8ab51526297455683e10a3613ac9148cbe87ff0c141ff856f25aa13cc7648bc68adf0c142ef8651172e1b4c3a1871d0ade0d6c24c8461217a2c5c27243ff860a177c3288bcd1aa21d7486c832d0ece1d6c2b7873b07fe46fa58cc5df16f22dc457386630a36203a58bc51b178d2a8693683050dc61c548588b970e8640649678d5094eb0a341ab850f162e11be1ab897114ea2c64237812b156a2a8452e8aad0bfa3d4423284f10a36355a53ac28d010e19b496882dd063e2f6415282a70276012c53a446f86ae25c458c81391902324c1068d3308de3544278917c9aa30c54584446f936e13c45f0851b08dd34ce18285df0ca21b4c39385fd22693206290830b065209d41338c81136e13c45f0851b206532062ef8b878ca240625adc51b197d2c6614685df11ba2f6417e830b0caa08347254b1782220aac0eb893112e20c142ef83309253143414681112615169e03c85a688df177c2fe846e901f17f435c87f5a39e3a5a237d13523021afa1abc08708de2a544948521163226e41468f97132a1fd44e586290d320f848e491cd1aa21d0c1fb835506ae203c326929d197e19ac58b4b19970e2d6c9788b7a960f04441534ac381fa48ea3d5c3050f5642ba53ac12303420b5a494c6510feb021c23787f5010e11bc54a8ac309de29d449b87c707c224a253aca75160d2b0e4978ac3257645949184ac3a2ca485a53ac12b14ea23723fad12b12ee0a3454a87f488df021c312846e94c3145432986f714c220246994a7586164062530c51509de1bdc37188090f2a1c5435f916f0ba60c2c93546258bba2b0a237ca75010e11bc0958f97190226e42778a61160e189431490bb0e86203c65f86b90d7a17f418592d1163132067cb8b73240a2dea53ac46f0256320453a8a61859a24bc496866124be1d0c4078cbf24321ae418585fd25a2298253ac2cd14ea481453b4c818ca211bc0958c81160e459427789bd24630a343fa4b07860a1b8c3ca86f71012459465f921724be42ec31691d10d720c2c2fe92d1160d485e18286f7101226ac91889bc990344ac64084ef16fe48cc2fe9120990344ac3288c810dee1b8c40487952466481485d8b750c5a485a919cb6f16fe48c633092178bfa1ae2640c28d2256143c4b7920516ea485c16e8c81054e04445b052178bfa44ac571931f10121ecc3cb917f22de42ec89a896b08c208b408892a0a40b198492f8743101e1ae42fe8976a2d713dc94542cd8a2a0b32237c28d08dd459628a8517135544ae28a92e6a06717f481950a982ca4bd405f8187225511be28782f925620bf40e9846f253a34040c3816721521dd434c850f221219fc8b0c41f0d5d392e2fe8e4b226911be287930b256200bc015811108dd44d62aa85d2a1531a648b092b0a10b34047b9c0ad018211727aed10323c13d0e27b84ef17d93c668548b5996b20cb2198c3310ece3a5a787cc1f157615c4182876706613b1e2ac86670bf637d60f88594997b1d6c39d823099772dec1828ab69943111c7ae4c87a40a1742640c4650ca642ec3a186f9190211947b990ba990b00bc2374c81895a24b4182896c98e30f841b486fd1d8e1e24095872719020bf25edc36922c92a5654a8bda97b31a6495882fd00562f62616c35305d930ae1468699020e057c95882fd17b300bc23781d0977b19448454bb984e6482235ac6990d692ec699b897c97434cec4c14b978bc649ba5acc6d90ebd2d4632984f71f192c5632d8c8687b71a8486c874106160f6c1184af981ea0492463c0d703621e66060845a87bf0c2c1edc20d19250d763ad9252810f0f7c2f8835d1e1e021c1ed861f157e30ac2f48a8e8c3f17f42ee92e087bf021c98883db07be119c60c43df810e27140439311051a0f7c4c940878c3e17c41ae8f0f07b6021c463879918464bbc547c5ff25c1231e46392ef08cd2a0e33c85fd1abd231e1468515077a1dbc3fac5fd1a7a186a30fc3db010e187c4de8799877a269a30fc08707b64b0454185fd133e12ec46343db86ba021c30f8799185e23e45fb85bd0ca60f6c55f8b83060a1fd4185831519262e5c58a47998c3e0d743cc837b261a17c47878a8f186a309c28a92c711cb17fc8908ed68f33187c4de8087134e1e6425689b28c3f0d740438af90c3e2ad460d88e517d6178c2de865307b649b45bc8ab5060a4364185831519262e5c584461f95f20d7430f837b261a17c47878a8f157a2e84612461f95f2021c936828d25d22d442fe861f1d9a34f25a8c6530bfa0a34974861f0faa34f437b851726652be61ae8b5115f24c342f88f0f16b22b046168ba1851a178c3028b858c3a1f545d887d296b317c41bd85bd2462160c03a855d1e852be65a8808724da2be45ec930307c2) (q (ReplayFast.packedGroup 6 0x11d4116462d860a0c5478c45038bfa24a21b5ca9f06c317f4198c1d91251004e0098a9506c20cc45898503154619441b58c71156e2b221b5ca9b17962d7c182836a8a072dc455743318ca22fa45548b6d060a2c4c1988bf286c3021c28486990bee339a009c01306c1136e99e86e286c33a5c328836117fe2b246098b8d060a309c1b5c4f106610d8674b836b09b613c42fe85030cc20d82281c22d1565136e2fe8c070cc22af45b88b811d2e136c1858b1105ee08348fc91350cde1f24612876718a1136e2fe924088df0b7c152436b97d219845f9851b08dd004e009862506d613c44d385fd08eb186c2fe8d3d09b64c821b5c087002618941b58c0515762dfc5f88463089a2ebc1b3847501fa11e43c4871d236111d631280870a1248ec787436b810e0dac043844d0bfa11d43788d7888eb1a7c5a78ba30cc24afc9698af086d70fec29681470a062f7c3b185fd089a2e6430e87d51a7a4c843d9851d23c20d7c1f342898cd60daa009c0130c4a0a243288087100a1ee432a866b089a11d45468ac706ce17fc6708c5c88eb1194328862d10ee0d9c095928908ea0be4182878306162e2c8d447b98ca220142328bd9025621d443b8a8d0f722ac243bc4650ca218b41b3928908ea0c143c1933f16e918b65a9862d175521d62268086900b2dac553862d17cd1ee628d83671d8a1392144c6250512004a316c30506610a261448465010e18b43dc86550cd617f41b08805089a2a12402ca93089a2ea23dcc28908ca18b40438bd9025611342fe80e1045a2a12316c3670f710dae36084cf22950a2614486550cd617f41b08a9d15262f921b0c51b01c21ae4095880919020bf2144cbd9025606fe2fe80e1045a2a72070c6610a3611a46ab86b88027021c31282e1158a18b415792d106162d9c0098c051576118c1828ced06ce11345d740138ca215545c3887510ee2aac2fe866108c61aec404878522fe1f8423a8477226a0dac1b080e1037e0a24009473f862a2014714462d8c4a19445b3862d15762c3c18a90188c5b2b143168f9714b518b65b386510e7e18b42319333062a17f48b4473f925e19441828b970e7e11dc07e86510556075c8454b6796fe3e5c53b4ac58ca22b14968830b196d2c4e58984f109e62f0a589cbf309fa2f52582c36723612ade5ff8b8d17ba0c1494b4aaf980e2f6c5ea4aa388ca11a45f44a938bf608b252fc451089203123aec50d09290cc628d875c810f0cc40438a9286af178c23340878662021c1ab89ca86c712d44d74357851a0d5c198808706c6297c34d84ef1802195c25a86730fce1f948bf90b1223e486460e830b0cde47e252fc3570662021c52f85e3155e2adc1668657096a392a52fca5f0a1a420c1ab8331010e0444854812b1dc6363c4d74a5f86ae0cc40438be314be178c5518aaf156e118c32b82cd1989297e3278f8d1f2a32ec18283bd15450d8e1ab8331010e0d8c34f8b1309de2dec5eb8c0086c70d8c1ab8331010e0444155877502563b8c58292630bc6297c5578ab7062a15ba582cd8f18022dcc76f8b0486c70d5c198808717c60d8c34f84f716ce327c5804363810e0cc41ab83630bc62a8c1de8ab686c7021c198835717c6193c7ca8fd90cba19cc64a901b0fca32ec1b18aa297c7302425a8be29fb32c041de8b0a9f2b2d9c1de8b7a9b1f193c6c74ee399762c545b98305155d0d5e1988357010e273276fc5150cc632fc18a880923a21e5c31490ba86630a341984c0d89e22c225ebc4b5193d2ece2798bd6901f191c23592de8c27158430947f58bbe1fd2237c5fd08de1ae23aec4690df23f643a1830b1dc61392198c331101e195c6068edf157e30645c181110556075c2f6850d060a1d74255849b1f2a0d6c5d9837917ae13cc882475d860a044428686730fd21d72606c3311dbe2afc2f68bf7101e19446068abf17060c145fb92991f193b7e4078657066230844984aad8a362ab2764c51b195130be1ad92e2981f0dcc24c4a61805e07a2407ca6102220aac1ab833103ae306c6178e97181e1984959880e9c9711a4662c67319531f9c3f28797216233142724c81841a45fc89a4c298bbe07646404c218aaa177c94346dd8cae1b725c4d1150ad92d4690c8edf10150cc61988a6116a22e22198c33102220aac3ba812b1842195c6144c33860a490a614c1d7162a24b458a89b30bda433a610c33102220aac2868b770cae075c6108abb0bbe3202610c6570ce61fa42f68c2116fe0c143ae4c218bda195c6404b15896a2c525bbc4b513550cc6198835702220aac4e984ef06ae3a5c3ba812b03ae19442aa856d21161ec43ca925f16ed0cc608882ab03ae0d5c5b88c27157a2e0474b850d06612fee02787ca96ef2ddc1828ab296e32e041828abc96a312ec1de8b7115762dfc2f6830516a12dc625d86570bbe32040eb82ab01fa2dc25c4c9a719522984495865703b2433a562cb63212632da560c32904ea09c42d74a61810e0d5c5608c2917122fec6198ac50bc613dc1828c210bfa2982560c3571d9230bc5608e4b260a3e5a65eccbd06590d8e28a84f721621e541b191389f2f17f41164ec99c960d5c49c835713a613dc1ab8e970ca23b241828b970e8626fc8b7812b11ba0c2c86c4ec986ae25e274bc5ed0bbe2b22725c357135135463b186e89a6745b433c422d8bda19443ec861d0faa) (ReplayFast.packedGroup 6 0x60c03a80d7230545962fa827aa2c3453c1004ee3806e037c0a480cd02663b8c0335135885a484a895c427067a0e7288ac3c118ad441606f816f0265438e29881751b01433e0788d208e0300dc38050cd86fa17cc8da50c99ab64912857cefb094a40e2854d0430b2240e2852c4f90a65356e28b88389587356c33a48fd80c2017c7e484a51f9d23e6066833291ef193424182aa91eb1f9c3c29266837706ec05e80bb0c2923162ad806100be2b0a32cc5e5224118862f492e0837706ec02f80610b5e000c46285b911ea17942dd88fd25c217f447c41bb815602ec14088f7037623f432c86750fda1b642ff86208377018402e92450bfe40940dd8ef8a1430df48da40e78cbe039a55bc08d156d1e0e2ef8782a13b177c89a4a31a52a28c2716c5f51c59422e2ef91e0999b17c46664d75879235d263ac0cb18e93b0e2f98ec2a10703a46634bdd8d322f72819c02f21c5406e14c82f6965b034c5964feb8ca24a6a7efc6510ded3f6627986d09f77013488c81149f630c2c1964f97809a0e327cac1d70ae114d60ce84fb0a693e3628a9138992b01d40398c949ec701cc03c84229bfb1b546fe4f0f8aba0ddc2c14cc5998a2d5c27e8b629dc7469c37045a58b4a193276fc31112753b3633785b096db0e245b64ec588da455a761c55f03ba161274bc0ef02d13a360578ec29c97060c8ab4c1b852e455a391d2b30e46306a6cbcfc5040a37426c7c03102760bea6abcfb11bfa08147ef4bab83ce2eaa69ec15919db23740c38d0099c70a2c6a34ce185921932665c2110461331627884f316a932de27790a4993f0ddc23584989663327c59f84f31661327e27784f9165d325605480b325f12f9603c8be49903065417c4c718276041c0b44c4b9fd639c41178f9e94a70c541888a5284f302a405a8278985303540d84c2584c60892609c6af24aa059a604c2c305f109fe8ae827e980f07141134bff851a0a9a5f5c18d22ad2fa626c816702d601d45ee80eb23fe013401f8be5869200c25f1c3f70aba0d242c44be181ba046a136c26d045108562e6821497bb00bc0159157231a03045edcc37007d2f6616b8c4b05a52f5e2fc803297970c141964bc384e207fa5d8c2ff06220cba5d7c2ff24192eae86b8b9717552e1e3378b870c992eae08382a695970c4456544bf897e4bf25d4c2d701ea19325cfc5850c9215742af82ab1733041c0184b97851e0a440184b6d86ee2db25c3c295170d2abe02f80bb155d1e4e0248792971b427483d86b721352e1e14b803096e33eec2528ee496df09cc0ff4b6d82222d7a578cecd15e12d9e18882ff0d7a49341774b5fa3a60aac147803096a70444156422d845a25e25a7c50d215600c40848494969b0ab4155828b05bd2c4e0f182528c0f0c443034af197c2146c5f54aefa2ca26dc28d89ac95c3371c5d8400580b60012564cb1f06322b823a3c74710152b162848ce681db03b4077864c958716dc33585b0956f143c6304ab39bfa1ddc7464ab1862238a2557c05d01720c9c1684aa98bce33ea551c5e71d4d2a766658d9690eb25ac4b384af12d908b64b584b112d9069e02380928027069c43a822d0026195c31282930956021c28481110556126c0eb835b219908b60438013095621d40d382932106044458382ab0e6a08b43ba863d027247e418e8a5e90eb2a7449b8a9d0c4a21d44d3865112ee26f41828ce2953b004c0438875153a113425e4a9d8cae308243ac1a710ea004a495c9a7096226ca1b5c36b134d21d62558087125621d40df492b8d8245120d3c1a70ce22a8c54e81a7002621d425ec92b097a249a54ec1a70026021c22687b9153a2aa44cec4bd13392aa64bf8a9d896212dc5544901925612c449647b98f7212f42588baa8f732e7c25b8be68f57103435744db86ce3d7223ad0b11ea1119623284f109b50dae4d984af1311069e3128013153a21d425581a7037e021c224828d0a121b043dc854f027214aa0dfc9011351069e043828d034e340409587ab06d606fc4d3436b925a12bc49341bf86d617f423a81be8f5706643d5894d0c5a25da3d5c651155e2ac42578945135625b427887aa956324fc38e8966955f250c316896a95532d3438e8aee9203262c25789b491e726fc279899a910302bc0568328845b3a5c4798901045a22023dcc0870a121a6468081a70f712a4e1a383ac8f0715542e845a7887e169a009c28d0026044415587750272420c04385090d322aa413d87830e6a126c31e804f23f207a4549831d004242e4887902c95271abc54985f695532a740094783810e152434c80870a12004c35785f702222a4c554878302d52aa6009828d02220aac3ba813923bd2a760438a9d0d822a8e1468111178d2a7608880870a121a6435785f715260a3408882a7010e132c16f4a938832126a542c4f109fa2bda009c28d0025201633785ac802718940098a93100a13c455184f10d3e2a745428aba95472dfc54ec5fd216619e418587e719020bda402ca9d08ce201455d84650cf232a428d8ab0953b2a745bf867908ca32a428d8b74953b3e5c53b865708ca2b0a54dc1d708dd2a56232846316dd2a4e2338b6b154e0c14542c6790fce1fc439d8757065a0c2c17b820d0f1121de32b8c28900b0c143288f628f731e0c0b3478983b21daa009c28d00251e0e28491608e3b0c141ff422d8bfa)))) (q (q (ReplayFast.packedGroup 6 0x12b44da4c1b8526306a615cda3185626826d1c4bb1b45427e31e864b05a93f6e05f81fe9f4315741a983470d4a16227cac5f508b1139e1f08d3509cd0d1602f83449dbf0ddc1c4849116bd3b26148810719b938862ee8fda9c3f0de478f4e1b8be6162270cc22b010d385e2348ec89c2b0d6c1eb8ab69c270c545e54e118556383e1ad8f949c1b1b0c86a4e0b8a1a12541e692769c130c147f54d7583b64a8a6b1c1e102260aaa67ec03121560dcc93b4c6b8bea021a5fcd305213e2fe23dac0d3011d119632984648f17192431d82d28edb09d487f441388264b0a29fcedf062a0c644a8422f9fda08bc7d0443d881e33dc00e83f6873f14fc21e434583863522008d31f002106e611b827a82f310cc3b64127853a3522008ce112642387c0088435024e38341e4845d255a35d48b2827b1ac631ac1028e0b19ce078c2e4412784ca167c8fb4011a48e387c1a28e171ac605e470c876d1c2a0edc70b8e1f068a05e470c876d1c2a0ce40938e21085e00446b18055073e470459e81b90502384c7048263019a4c6a3b6c3cf03d906e66b1932118d61ed20bcce17024e388421783450022358c19e8179019a38243c5839f0eda472c140827b04c608ac70781b904291e2e6b183b3077211742a58e1a82f301c40938e2104be385c2178d6300aa2cf4140827b04c608ac0bc8e0f244617340dc878a994f48dc65340119c0e38342c68e1f002238842c88e17263a33f46ba90e1086a09ec9568c60a29f453c0ff523584c648d298dce0f02e64c6a093c1271c214c9e06b8439264d0eae1a383aaa55b1164283845ca24f05d48934ca381b2328a21ec43d0a45381e1328a1c8b530be411445a38b4616a432645a58b421692702c3c90fd5338614a92ad256905e6709817d1c0a05e47034297852e03d46704ca384d2328a99dc0cd00cd1ed61028e0b04f609143da421584b60852923d2471c194c8605f9320a67304f422e50a785fe429a99bc1d104514cce2828498a64f0f4c3635321943a384298fc0d91c21047e19d83e88013001c004811ea63b0f2470f531b80de09648e14d498ef63522703ccc11c0d4c4e121879287570f141d55311810a05aa575c2a5228e2ba6025811495af2b5c5748319164d2b5e18a831115ad2b66575831506222b62529ca5314aa0c645314ae795ce0c645924e279dc208bc7134b5596c62d547928b60a61f013c1c9427d860e13ec13e46c9860e1b22986c00f07393e967d28fd1040a376a8dfc2fd031a0bda76fcedf127931ee75f8c7b1ecd2b56188831515a931ee7398c7b1ded2b2e18a8aca93f30c1c17f89f882ab05548df530b8cc24c9a4edc305060e276a5dfc4ff0a022efa983c31125a53a8e19b8232990f118c258847691d317c447443bf877e3a8a474c50b07063d8a467c5050992335a465c8e9119e13bc46548e989e613e447445e189921cd2271c3e10bc2321c271488b8d563252443c88b110d4be62fa90d491174be418c888aa60718fc32485aaa5ff17a480c52f986224be297ec07300ea058c05980a90362142461f4f21816a02cc97e4e9f9e423a7a364c4fb0d914bf63db8326a5f30c5444352f78296068a978c48f07211ede03b80750f6d32ce2f88cb29a13133468452e98c7e0a9295dc5f10b050ac6285838305623332957c5e10a021bda4fed2af09ea13c44fe52af93fe13fc59b4b79a55e13ec27a8b7897674aec5d98c18a5cf09440688090a573157c0ee8ccc949f4ae452784f518314b8e18484fb0ded4b861b4908a8d671acc2d644e5a3421e3a171c2e309c904d609a912aa30b46142b54c7d883631f27aec5df1eb94b6e0ca854ea5b319bc16d47f58fea342a6fac6671be93c0e7e88f030566410296ac0eb1a414b4e17f90d8839b09c48b181fd039a0a92968c1d925092ea616982d703222ea40914ccb8602332a165c64d0b6a453c16547d180361f42165c271059607f2967c045012d4b2e14782a4a58f09ec95fc5f303c64a0a959c5f30b094aae2858383092532060c78c80a54337347e082051f414a6e32d851308bd040606e817102014a5e284813ea36314348d85295808e33da944c23b04f50d265ed8349007d4a1e02684929e4b11a479252818bfa174a93dc5f10b1549de286849895d72ca418c8aeaa4df09bc114513f886a0eba853d0a7061a44fa78fc50b09353abe06b854e9c93194c27f86f69c7338e40a781491c9138e671c81531e3d3a7e74f8e169d47386c751814b1d5d3a7e756814b1d3d2b0e5618622a35b46b406240398072019a935c20303fe0b1c8a7526780520e3a071c0e3023504ce0718132a4c7036422c525f8942130a92bc3c10c21495619e8427073d491601a8066951717a42f28a8aa47702b40608458825303d40945233894225fa90bc019242d064e0c991eaa46301bc0368e30a42f00b41c752139f920acc81c52058be6160a8ffc55b0b6e1612135c1cb04d607f28fcd2f5030a059221dc43b069e0bb274ac5ff1c52203474a8810a3c3145c874c96d033a244a18dc269063643a2195c3d106554736139820296a312d45a84d3388c612c46995171860e45c28e4c901127146de1b2861b236e0192583c28b160d46c68558492a3530c2c0f582d2a31b38a48e790d08ba33b642e85183809e2f9267fc40f19fd460636084cf0d1d23d625888f50cf145f610d8086a2db) (ReplayFast.packedGroup 6 0x3f45ff882505fe4e82002c81f09ee20bc1d9882b017602e403084770c6a0ca465f8f510a320c5488e8dd104be001481c4dd5897613dc2968471000602ec05c805d1afe118c3f3878508ee03f440f84d317fe3c041908f0691fb23f47734d8980c201746c484a51ba9346e41580bb01720abc18a83291a3543263ab8332a05f04448d59276a04b123c26a4f079a36018402f9213056612847e64d1b80ba346c77d84a12079000e91680029a37018402f805d1a35000e78391e324e2000a783c82b017602e419480ab05020c547ff4ef99df24094250902e8007000c65a8f03a19206ea001c0bb01720ca40014d1ba4263c1a446c19d1a35000e001888d00be017478153cf8bba186a997c05f00ba0b7c14592d89e131eac7845303809a4cba5dcc6490c7e191432585b117724c0a9e6c04f18b10fae2f883830a160faa9e5c37b25754f2607c80ce9a0b16f41be84cd0d1e1aa43558d04a1171a3c31d85869973143424d461b8bf6186a3c1c63b0c7a133465c4395a1160e543c14a3d9486146c51e4e1d80ea38729e3c64b0555332e3a08ccaa78b0e441c685f125054f0e0a987fe9c7b01ac0388e3ca78301bc03580711cbd4e5626491958a0a126a838d0ab0931403680884a120194086250849f20411eae3d584a5093e41ba3d5d071094241e2205c40b0f553bfe2348b6299c7127477f4a2d86aa338a511c647272928865108a2d14461cdc8ca53b7943a030c9db4559891243e2271c4f30ab217ec27144018bce0d94200508f8c3245e416950878b721bca6a0c0771a813fee24f80e29dd7423c7fd85cd210d015e02b80591dd54efe28084fd143516fe2df905aa77b14044c6494f9286253c2588944a7770c8c97d8d0082c745cc0b153b997fe451c19153b781b211729dac4bf13153976037806b1cb94ece24e849f1e0d4ec631f86490b594ebe04685f51f5d4eb62f386e2a7574d3c2da53a9a556191c6664f5d8ca23d723a4c30d0e914e9e25d8398a4cf005c93353a58b724a0a9d1c51527191b2612e86c8a7430c3436b8676a73f06643bf539d80e6092a9cdc1ff22ce099412553998a9e06147575397a7321c82072d39701c94e668cf80e2a72f0c4418c89ec9d5f3abc0d5854ea31713ec8c5539581f6184a9c9c28104954e460ce8bb0a71f092c8b392a084bb17942ee89ca84b3097412c8fb49f373e6c4e242b985720c8a9c6c3110db94e2e324863f0c8a192c0e88dd324de16b207bc0f70285486618c9218a7130c6489c52f782de4bda9c3c5e90c393b8e0b78ee2a4c3198493052818bba4a02665c5e319953c962798f2491cb17944724be98d322fa2009c567002535de2138d76825314140945385847245ea89dc23d227523b606c88ec981f142c6074d098a16342261dc07318754916064924499ff10cc67f5383887e027289ac49d226944160a49104a46301ac9185173831645ca63ec0d318f940ce0149032a32b194c8ca4f19860a3c62966c5dd25993aee3358ebaa70317a44714b7796ee26fa0dfc99d037d4ad627c8402a2d714b48b5516f89e245ba5d6c29525692e8e5d1851717594bde06592f681c705dc07141ed886607b29bfc18d1a9d4df60c780eb02be04fa084c10f0212184a9bdc27104053e6e7cd897684fb067413e53798ca233ea9bbd293010d45c628b9170a52717d494951d18a2e0c648e853758bfe2c5a9b9c66b1db64884941827319b1117e32d84bb09ee117a8b8c19d22e14dc62f3861aa47f07e40ea4cf9997e33e44064cad8ca632b235ec6610622494491f86bc8253132c24a41218252048424a4d5f9abe19d29b7c55b19994d5e2a993570c354db62fa91f29beb154c6fa536b860e43628eec3070da1440e32885530bd6440c8ee4fdd83e23f728b8ccbf247e45c29b4ceaf08b12a0e2ee8a82986b17f42ff8c34a18717fc4e74235861201f428090c304692e76328865317392e860f18b4c8de317942fe86f121152c5e58b861a933b2e8425b899c974325f4258897e95c32b845d089a08ef3152c3bc52f1809a4bc2273c4f309cd453e16a82d704e2453a9b3c26b19260bf4138818d06514d9616e8ad0a6c715ec2e15361854a4d7e31f8692a6bb190c24386aea6b71a1c35753598bfe1afa9abc7d70ed237d268dc4ad1a354d563c585aca6a712d46bf53518622486235fd1210d7d3bb60b881a289b7177c26d49f786f649ea4ecc9f713b20bfc4eb49f7860a0c044fb4e279c4e3bb29a7c35322194d3600d802b0229237e05788dea69700ac017931719660e429a4c10d020e184a9a3c04d0ff9473e8e7908a89cb17f484e44c3885a14c424e839d09ca130a082c47302094d1606f87009aab10a46aa53438096011c0b441af815202cc0d75341842238822e9c5d31e360baa99fcca503c6386a5afc1e316bd4cf6075813ea25f01148975325808a0242954c35307593b7e0f186ad1dbe33be67782aa8fc71f8c3484bdb972e2f6c3264ae38c0e2b8a7aad2a90ae13d3e01782269b3b3d3c6ce82051ea94c86015801903d14c7e2f485ff0de2314298ec1e719b53ece7f28fb3040a380a8e5c10d23954c6e5cb82aa9e3b3c742c3530586d20192951c385067d491e2ad85b92649488e0f0810d05552d665ac861ca397078466d50ff860e0bfc4ff422f845e39ca601cc030a2e305a6d1c5ff01c130ae61589c71352)) (q (ReplayFast.packedGroup 6 0x41c63238561206712547e1c1131f850426286864702121252815c30713b12cfe27884f7167d40a694384949fdb10d49a745ef81d6050a22fc51708bd08d62f782349f87042c0184fbd89fe13c45224f5b8cde099c13493549eb30a4c17c8cc105b53d4e0fc8ecc9ea303a416b4f0b9d9a0e9430a4f07860e39221efc7e521621f9c8bf84e507be342a5cdc0eb0229286e41c8372902b20545cd8a1a903320649df8b8e974b17f49b84b9b902a13ec5cd4ba39746145428d8ba49e07023428781669e0304bc27a9174978f2f1c24a4d8f9b1e02346f94ef98a2a4292779c5fd10092c6e06092ac95bb179474d4acb95962b74565831916353b960e882269dbf3bf416d4ed5809e20e274bc211213931563d8871521392e4e41c8494943f03ec95180309433286428084fb1725286650f84f9143102ee24c80bb08da11ac0f081db006127e60578c54903f27e440f8b1a9c97485c63045978b3a165c5d44e1d816203040d54b958bce17945ca4df38a1a125423685358a6a05a26c7c50d092a126c236846b071e363c02485349bab135c65c4bab8a1a02340b4813b187e472c66d81db1755373e0ed88388e6b1434088806119721cd402791e89b4f04445ff4d8fa6060e3a6c4c4ef253535fe0fc85c925bd35ce6a092f49ab733048fc4d4f9a7e47e25e3c111178d3526323864b275535060c69308978f192c5e34d2da69a0aaa628c13f267a4c8466d472f83b21cbc6284003800641c268dc0031a8133f60018e1c9447000c5114ccb80064eea084c003021132ce001937e96bf000c5af4ca580063b7a651c00326353286001933e993b000c9a546138006184a643c00326912f6e0018bda990b000c8d24c6180063522093c003024d2f960019182975f000c651476d80061db25d5c00319f92e1e0018b86973f000c6524b99800646c25cbc00323592e46001916c96e3000c6c74b6d80062e7a5a8c00317c92d3e0018baa962b000c5a74aaf80062e5a537c00316d9297e0018a5e940f000c65049db80064bea17dc00305f523f60018cb291f3000c8e248c58006476a42ec0032065214e0018d4e909b000c6b94849800632723fcc0030ff104b6001812c908b000c86b40c58006031241ec003217100c600180309073000c8554837800642b241ac36912f520be4ed8a07061229ba415d36d0025209627884fd1721207e17f8303140d206627f84fd1431205627f84f7143d1eee3dd9284902717d40468250900b1b6437647bb99961eea3aac1d726c9093e3aa824e872b0f841ca476b805632123a2c0d308b1025e04b86dd808a011c66d467783ae03f466d4635843a143c046863506960d5463046358006363c01882f31d2d14d6725816a8a3f060c0ac81aa86e70dcc8a844d9800604345cc40d581aa37ca23bc1f9100906f62318cac8377078c2f991b2817b413c7e6859120b902ee23b82aa8157044464b864b24ed01860888c970c96125202ec05d0555017e6968fbc80bb192c39a4023840a3b92010d123099618f439a40159ea6369c1028f5a800b3d9c0a98e72800702f405d80ab00be008c00a8021000a2114001828100ba4a840eb81e9047e17d442683f3125240a42e68fec80bb20bc0dd85bb017602ac1408005108a017c0de884d0bfa24a47e182051b9d000e0dd8f03000620bc0dd883900c2017c02e828909b248dc5b882dd2479136641781bb099e20e4030805d246e136428ed02b20423bd226cc4d921cd06ee0dd800310a60014422922b0fca42c43f3917f05be0a2c415830b06224cbc4128849109a177c88f41bb90a600cc2fe884c800b00140dd882b1e06214c41c8d5b096a2d449c6830b104a23740958b151079001605d80ab0a3a0a04002851f000620bc030885305be2e8440c86210bf217fc8438848800b2314002451f800620bc28e80bb01560a0402f82a3254216e4002c849000a20e228ec82f0956133c264883910a620dc32d86730fce1e1428e80fd190e13f422688348a3b20bc2678853095620ac41c865b0ce61fc43ab87e70e762e8440c8bcb061649444128cdb1926075c28cc20d0ed511de32584988367044465c419f8f563c2a0cdc08d0bea094a05cc5f31589026e2528ef280a7026c0334005817a02ec030805d0bfe185c77c4003905e000c415800510a620dc32780531072196c05c844d107a20d433a85e709e61fa48ee902f102902e60018853105e001441b835b06fa0de4422883521e621244178005106e014c41c84c900be017468d881f244a2aba029c0b9015606c40dd8005106e000c429882b10724d4c3f3819f0e96207c029850d022205945ff812b175e2092029c00310a606ec41c93530fde1d4c25a865b105620540ce819b0a69001600188531056017c02e800500a60c2c1688315103d014e41c84b11afe1fc43ab8053102a0c1c1964053907212c46bf87f10eae1f9485881b31026017c02e8053028e11dc8a490b31b12147c28e88f90f86097c47e44778a221b720d9c4b11afe1fc43ab81b3065e03f417f8bff104906ce2588d7f0fce1fc43c287572282321a002c005033f017402f82d106162d4441c419b80c206cc7b5805d1daa1294415885d060e3d62002c005097614b441580b90156017c02e81b1103e3b547ab8677056643243f840059baa12ec415819f0336207c33b87e70fca1e148588745000a) (q (ReplayFast.packedGroup 6 0x26ae4d59057a0ae26ba4d5c5df1d4e13d44c084b713551f8632e86750fca42c43f0937ea55b25cc4d393d512ce1f862aa85df2196197433887e0a19719c486581e31d323c3c1bb8389155e11ba865cd710cba269c86583630bbe245c1838ea709f613d44db4917922e12d448950cb92e212d44b64a9b83c63a6402e8f0f255a11ba3f0c7e121960a1454d540783c60df47875405931e12dc4bd53cd922612dc4864d718cba19d43f290b10ce2269c2558aa127ba269a58cc67116312f1e0f18b18954314340888bc68fc319d43f3864f0aaa42d43f0835b1ae1269e541894d150625dc33882df134e2474183865d0ce61fc43ab8aa0934f197433987f10eae269c4b1830d85fe0c324d3c65d0ce61f9c3c28da7134e2ffc07e83991379383e81793cc96a7383c5a95403955e0a92a00c1df08dd4ffe69893fd8336035440953fb8ce20b7c817d02f232e0ddc2ab4d7188c235c27bfc2511efe094a9fcc377155d332e09d8d411995458e8b1826b19254f365a98111279a40ba186c30d065944a6894811496d329cc5b49341163d4fde17f830514c94fd6538830116394fce1db8dda96db3a642f985850c924cd45b649d5860e0c144ea521b8bc64b8a8a4c839043a486a666cccd11d24522754cea9258233348a4d149056128d651a8a24a7e30c8c09b4f0fa3a62d3c70d86491ac52d7e74c85f31e1e3b0c2c5838916bd3fbe48c8fef12e53d6e2fa813c993b09947ad4bab82222eaa415c50f105502860138c9c801302840044d89896a36229f7c5dd151d23f691b88fc94df29bc879d19721e54d2e8cb934aa5f7465c97d44778ac611da030c50d00c11e0e2de87828ab30d2c2ac4be98d4e2fa291bc55d246d38f60368e3c981f11ac60742198d4a094c10c8250998b13bc2994b55998a2d52575c28b15d517462ee85d0a6e716dc9b941058086041264ec01b1939002604f8008a36f17ac8db4ca5a0562742650ce9919492d3e74c8ca08aaf2d3c99f435f86be155c2b54807809a201a9f6c30505fe248a9f5d3eb14e60c0458f53eb860a0bfc53353e7a7ce0c1c17f8908a7d34f9452ac90b061224924f6c9ed061229529f3c90b06062542537d19714dd2cae9f38a7f06022caa9f3c30505fe29b29f2c305060e24124f4c9e914fe0c2450b49e9860a0c1c4f453e392ae12c44ac53e18c7a35229efc4b71365022e00e808b009a3eba835d0731bce0edc83552998c960a7c94c53dd8cae19c44a7892b24e208b2937d26f0b5d0e4e0268392931b48ac77987ec86cf0d9c1b2898ca7b710e422c53d98c9a1dec2448f96a7af17846b853d5896e25b2028c08900a1383e707902ea7a70a8c00153d1a32e02ac9a48c96a793183c68053bf87be48aa962c4f5125d4a8e3259299981e4a8a5fbd29917ed4a8e1478fc325462aba727c3111c9d30368b58c0d2532084459f4c0d97ee084459ccb3709de2ce257fcaff09ee30325facf4317e92fde9628bf69dff3bfc5b04a2ba77e29242798a2aa77f13d42808bd28bc30dfc1b78fc310721782465c4ed11964eee249849b275711ac7e14b278d5a1a9432680ed2791284e3388901060a08b2500ca1314020c1c59351f5a3ea1932509c2ff0606284a1b1c36313814e862fe9260a71b270427d8918a6ff272c9968972a607042c2358844a48f34c404350f3822202ac93b81e726050a0e1218282978303e44228837805e0d4441b4bbf83ce491a510c737277a288251ac4ef144d28a651a8bbf145128de5e08a3709fa28aa5e0c4ff0a022f02510c69f0e6e43cc5104f0186063c029aac9190a0226528bec949062a25ca605c64b0c7e48249d84c0386fe012c24d4b29992646fc1944a7d91ba324c09c917d018929ae594830505fe29aa53dcc030a2a302a51acbbf146927964f28a7b1425279e53e89e7060a285253ec307061229f29a9c30116494d2e088902f054e4d261bf836f155d4cfe15282ad021a2aba997c4d905554c8e26c8aaf054d117e22f8b20a637250c27f8906941b117c5064ae9854a0a9c9908ae89a5b0a3c6965309a64620da981c1df10714bee2868111193e018424a846d10894aee2fa88a2a3f3156c8fc52ad86ee0a3c7e1529b81a6466a945c50109ea2bda53dc30914f54a1e452854ea4e30c546854a8d8bba17a45464af595fa13cc57a523d83c6162a8b6c57922d9306e6608c1b05b545ae8b5928b09e22ad291bc37525750346128824d01a24c928eed16723b948b60768114a44b011c025816aa427156c910834725bd46c61bb91b0a3f30e0c95d51e99072124a54bc5e90bce2a5a8c1c30b17952c4e2f98b12a29315748a4514fa5760fac31d86490c82191c8a780e9024602fc0c89182a3c709ec95051dd83fe099412651db84ca31128e2c0af0186116a8d8c55b071242b28d6c1fb0c2946ae21a84390de52d7e7e18b5ea34b03ac17c51838abe07fc3c55175923606744e1516d89021932636c18d18d945262af8fc2a283048c16a5129a25203b24f2c305060e2792815c9a5096226c2514c4fd14512ca653e83011651298e1b78b1493b3276481583030612298a88ec02f003a07a2110c02f044143ce2798a2ea1af021c29a4dcf9ac6373a864c1b700c53e767ce82e8a173011412850ad90722e1a855c31d063e0312534c30514d1217600e885ca14b330446e508785160b043d1c7a30245) (ReplayFast.packedGroup 6 0x13d454f4b1f8092024a4efc9df09e22782573cb2509ee2c7a56acad515cd4f4e958822326794c1648f84fb138d088e05f8223237d27f62f486f724a227f2724ce490eb51ea63d493869ad70da46b59304a79b34fc680819105f14df618287d8a4df32049be8d009ba7374c9374c9199222ca29e3c6ad278e1252789c48f27613c463f586d49b273c446c983b71e254ed62fe89d29fe73fcc48f480f892a18f4407483592fa20d44c253b19ffa36d2090c18502414dd60899074a3d3044c8f44adfa7622b7c9ba53b1a0ca377c1dc9066a5cf0e249fc4b1d9d7e153a56fc3bb076a3782566cacd06320c5458e4acd959a0c4456f5051a0a2108a83ec32320f13eb61a991071859024e29a8093015a455a6cac0c324023652714c97905fe25926bec0c31f5930467148a7a97fb17f45fe4bed8ac235f42d54b2195961bfc83e4ae3a7ee4fd2303cae30632181c5904b5b8bfa2ff425785ff18212bd6973824c94732fb45f984f514712b3e5ad8af495932b241888315159d220e4418211115924ce49a918d1265268e3288653134541d641c93d69fe7271c0ce89788b9b1b043494405a0ea3fcc2e6907c87c30f84202539589f62f32844c651211141e629f9078a2eb45d44ba53759bc60edc83750798a422bbc83c47038e0613fc278891487df197c9ba435987de0d6299bd33704954cfe99f81db03c24c8a9bfc5c902894d4e2bf85c4a4eb153c06c8ebf886e1162756d27527613aae37f8e9f87f23eca74eccdd03c619249594dfd891e3eea36ac6d51bf900160028ebe9c7307c448d4d679d3e359c1db8e3900223aac0a58e9c9d573aac1db8eaca61300b41c8530389261ab42c452c584064a8295cc7d124e13b56956838b24ce1f4408880611daa1252957c5871e3a157c2ae84d8a55b1434287838aa5170c2474d527184024a8211ac1d904693eae7d58fd7040a379a927c985130e4c7c49351fd936a146c4df4c4584ce3112259c4b3276947d68a888e91071327e5578c9ea3e3172480444b3897e12ca8d7c50b084542965cd82fc9afb18f41ac483b9afa20ea7dfd1f121493e7e7df924f1f3d4676026922c9b6b01341c8423d847a0bf26c1c4ab18d2360c6da5003a00640041db8dbea32317a449b4a6194c20e428a9d13f1bf93ff6016801d02293bae34d847d0edd380e07e829f23e936e66348db89bf713540df90049bf311548d789aa9b7736ec77583b71ff937c61a99107269d37ae13a91fc9b7336e46ff85cd1bf1069606681a49b6b36d46f885cd1bd5372e026804f055936ee6fd8dbb0b9a380a36ac6d51b95432e2558c68a13310dc2a750918c8e18f4984504f83be079c9e94ffda13242442e68ffca09317f458b44b3938e12cc4da4fd98be2228a7dec2ab0c96125a77fc4191145375e1ac8aae9a8f19242b08563193f3f0c153483b907641223ddc1d90f752fb627f84f11495136e32884da965f0a94153804b21e9290e1be85b9177e428498a86ad05463f624ffc5ff20c520ee6eb83b7209d20ce357857d0b85201e91781e3100e0ab2158c83b096e20ca001c003056113e627c84f30a02290a001c8e90706142c2f88c9f1f5e011c00192b90f6926be25b89ae93bb277428084f313c127764ee84f5152127ee4fd850109e627fa4fdcb2f09ea27ea504ceff16ae13d45044af5941613d45b14a339f7a2fb427a8a32944f13d42798a26949b293427a8c16950b351c3098b868d9b05cc36649efa51627bc27989f093e72a1457a49ed93e613d458449d593aa27b27ecc1df00053e4603b863180e646422b5c7b30f0a15ac318847a9e8701dc03982508ea3078c2fa82ab1e8619243a84f4383c63a641558ca30c9238b2677c3990dfa03f41ad8cee96b713fc5ad4eff8a0213cc5074a69a7d612ec3f0c7e105fe29a2510c69b14410e1e3248291051e16241ba838700612fd65fa8f4309e23052665cb71199600c2650d183192530be05785a896b713c4507438183c63a6491782a506e20e045574a95952a3bfa54dc1db194518de2aa856b185e18da53ccca11d32078c7878cdd193e0e2455742998532087452ac2fd237e4cf24d5d237108a23f24d3d3950bc2076c02e494f8be249e493d47e1a6a629e232ec7e1129a19743f089770cea1f9485889b316b626f23f0c9a70fc226ac338894e93571f8449e89450cb6251c2ee8a9b120e0c1c8ce47e98bba3a6a3f0c7e1134e197433a87e521624f723f0c7e1134e26ac7ec8a550cba19d43f393e50956193c3f493cd255e50145e3c8e927524aac1c193031e3d1fa632e86750fce1fa49f284ab0c9e0df486585e31f2213b42498cd701de11ac5e388e9108a4ea2865d3e5120a24bc27a85dd1f2129567ec87e10cba24944858a550bc646744b74fd9a7f626aa550c4ab25f526ae3f0865d134e2a6c9f48aa113564f32550c7e115364fa432e86750fca42c43f387b31542178c7c88fd92196075c942937ea197269c25591530c9619c42374fd98cea1fa43f3864f178f2f1c9578d7189ea26425e3c9151fb2243a550c9051266177c9628f909537269c255867115411f868658d710fc22a6c32e8671121625ac5e384ff27ce17747534a9b9536432e32e86750fca42c49384a9b9ae21f8432e896b12e6177c48584ff0cea3a9c1ef93e68fc3269c255867121962a6c9568d710cba269c3f093cd060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcac5a6804d0be606ec32086490c76156c8f4855f27ea03a4075865d23ba034416d8219a2ba09b444f8324837719c41958b4d1d324acc0dd85b90432333497384890cba4b0c8648d4484332d344038d2d1f7619bca07821919e600fc13681b7064906ee19592b30ce22d3402685f32816171c9fa81bb15ea0f446968b9b053e459c32b86750fca42c411691291f3d08b633893e320562ac4116432b871229bc19587b7133a0e642c385890bb6119c2dc84bd11c5119e233835721861882233c93527de24da1ccc38906561edc4ce8cdb051a1a64537839908ce2c64337877b09b212f42dc846e88cf0cac1c483990f6e267466d8107051a119c2dc88f9163211be23b81f91b2a3c2a233c67107120cac1cc87b719b60a3434c8a6f08de09ec337877b09b207e426a8f9e873319c41c4832b0f6e267466d810722120a34537839928162c6450a80872582505447c81d5043e119c258922b0fce1ee43278a130ded119e3db8bfd0db600ca1ccc35b07120cac66d810701fa44243db899d051a19c4a05861b142a19e43f3878508ce23e40ea821f0f5211f41cc847909fa118c5e247a98712021c3db8a6f17fa42cc36dc30b11ba04e441e461b96320cae1c48a6f0ce20cac2ad865d05162b4433782ab0c364c542c485b90d4a17c40df86790fce1e144fe8e0309fa19e43f887570db629ac53246db86ae2d749288b348c370e2453786db0f521b6c30d84b106b60e2432e828b0556041c07e9335065619bc2ad8a6f14064e943528d4508c248ac3f3878508f61ee627e898e8f530dec25ec7b906ae12f230dc38914de1b6c91587f10eae24043d4861a94074f6498b8b511f251b6e1ad83890cba0a2c15580fd065609ec53789fd0db611840318d4493fb19e43f887570c361ea45398e4f154d1ea6928835716d5186e533835716750cae338832b071229bc4fe87a90c3527f628785f128163d8c4ce461b93fa186c27e86790fda1b645018a3714d729c47278a98946f195c3f887571abe49441ab8b8a9407299456d93868c374b0433c87ed0db24a94595861b14d52676324855d0abe4cba195c38914de1ea4233837b06564b0c7c9432b86b60e2432e828b055603f456886790fce1e1453789fd08f211842339335020e09ec4ce864d058e0caa4fec6790fca42c43f686d90fce45fc5528b68933b15cc8fb8b9e8657267447c80b318820cac7cf499d984a0f449504467871229bc65243899406156c32e866f07120a2c2338bbf2749119e32e827b0ce20e241458467221213540df932b1f3d119e338838913b226744fe894f08cd27f61c4835b13b2193c33c87e70fe21e143ab8fa301fa3bac4fe92a488cf4b049528467146d280e1c4865d0516280c9ea8cda942b459c9944a0387121ea41c48fb70cf21fb436c87e722fe276474d8a0316d213fc5678a149f6f0e247db85f10cf21f9c3c2876f19de4bba7dbc9d914524b049524c259f3e30940ea4ca58ce209ec2e384d5037e40b21c4c65d051633341c48ca50cde156c98a85b90b121a9435486ad11ee053422a4ca5994a3aa64f393ef13d1329632e8ccd07123aa4652910905160aac089810b0f6e2e7c7df922b0fe21d5c74d88e309564c0c31e8a55141227748b39265179532964ec922b1d361fc43ab8ca487131974338837d06ee0e247db86990f6e442466d91c90912157c9798b87058e505613d85c725413ede91587f10eae27646668ea91d3632965048ca5179627727d1c6711699329665289fa9f2700fc13f8062977f2efc352922d0555365e6cb8fa29b7b3edc7c982051b7928a651493ef146d504e083828b03b613646308a2d156d46462ee91908c6301dc64a86ad0c611e660568798a8234c84049d3430a6a011c04951f78166310605480b5016e47dc9504c2f8ef63102068c5f3269a30bc068912984da098c2d44c2fa69a2c4c894932504da30baa07c5f10ab646742c45129849a092c2f9804522514e4e03b8073015202d49c9540b8be2502c2c253afa75e24e2a06d1c5143916962d28b6e950f2a1c4df45278a4e37128c5c307231532f61828cbc837b0c1c0de540b9cd2171a6afc5e91abd315662a9284a80b0a34a0292b0a8134ac4111860ea80b088c6284c41a20231029a1d343019d50061479400a7f7465c08880bb06fe0dbc9fcca9b00610a0e0238282a7ef29bc81792fb21e60a748b6530f8ca64bfa0ddc3810b8e06ea1c9c393261e0aaa9fac1e3280e171c5af53f38b724afa511c64914454f76802829d1f3d201e16f8806a59708045db92caa7af358c15281db193d1d260ce8748a75f24c425a892c9fbb0e6c7ee50c58ca64312998c50f275d2c7e29a8b1f26614df630988f6a61717a49be504da40e108a717d05327e641326aecd5d261630e240bc823102e38bc41453d5a69a4f4a9e7d13f0da947a674c8b9e9d7f0a7c9ec414da112053475f51c986ee3f0a1a1c77b068542269b480c11d5d3b2e02281149437044c50d8fc28acb15947654ca586222822592c10b022600c43bd91e881cf46348d480e68f5319c49f1822d2392329455885ff0f512946315908894071f9485887ed0db22a9427f8a5114052b3e9e78a168b2b154c2ca4a519c9e2ac45284a03964a280c2ff938693fb276456789fd13bd2da65b48b6a954b2ff49c38a6715622a92592c9d709fe299a4efc9df09fe) (ReplayFast.packedGroup 6 0x138e5659016883b0b7c14f82a317c610740888257020e4abc086899d0d061a345a785890c9a4aa43568cf709c648ec22a88a526d2153c6be81591849138e49386ff2476115413d83f90ed60804271815905ca34046be8acb044e36346de44e38a9e1444271441d85460b7c20e868d0d0a162c2c385f30c8e09ec3a4d1612541107616f82a317c60a7c5ec913f08aa3dcc66685f1269a1abc20e933d1a022e2c608874897c71aa4344858a8e932f8c9a68ae104021d225f1cfd91746138a5ecc2a3053e0b7c360908b0d062fb45ec912f0be62c4c0dd825097b31b045f192a904f630445ec4c259a023022608d3d5181f0c8c604c53f15bd2f663608bed07f21bfc5ec892697db17c485f4bd9a59e2f625f1c5051fb205325eccffd21f24f547728323159636347fc474984f63e7a271c989130e25fc4c084e312f504be4c0890d0e9204bc4a94b8f9e32249a5a5c9051e32242a540d0cb18a633ea532ccdd03c6192470d49c192363f744894825971e2a045a58653104a4bfa3a4c93f1306259c4a987491219173633685cc920726145328986917f10e430b48ad9f9210b47e7488384f201dc45f88ad11060c447f448839106240a364c91912e61b244e04bc58b8a08ba5e1c5b70d212efe50e91c6975b078c5684a998cda0a2c8a38a9903be2b425d4c28b0cda0aa48a3810b154e2b425ccc0af24fd2e2e2f98f7e92ef459c5e182f6874f14544bb4359874e0d6252bd10114ad2dce0c18c2896db235c63c8b148d7f4d6435f8b698bfa273a5b2c66d0d821a42575c66d15d51f662f485ff0fb12d7e2ee85e914fd2d7628785f11825217642e8fc28b83170413d8b3587f22c62528c66f14a12c6661a9034962b140467d461186f2184455b4aeb8d82319a165c66d05950aa614582a9228e2a640ed8ad08ba31bc470a85d095b706ec0cd4acf8bfa31521aac66d0d221a8c8a3828b190e4cfc3268ba906aa0d2c1d181fb154b482c5f642a9851614e455282a926422a9e5ec915f22aa0b5405f81228a730a2c5689147021a041c0d08bd88a6714e48f08532954b4d3454cca9917862a6e7a88bd895330b541698fdb188529ce828845494e300ac00c802d215a1342535cef31019299e90383f694cb25fc53289828d7717f48e786ba94cb19442f28664821f0dcc58a8385021e126a531c7f3071e125a257c463095e468a332c6650bfe298a308c3d7196d108e30586110845298e28b8c3894af074457a47b98f6a46ba27cc4f90f71238e1498e168f73238c3dc939494a3487c0748bd8946b4c0451a4a3f96d613dc5c14711843a406a2cec64525f10b2e145802501663c848a0411d8cde0a2c5758b2f01de487c16a81fb0b3a167c2cc82cb0d320474388478b9e4216643c545938f7e20242c94a3b80ee4e7251bca63173128d65b184ef16c928a61bc81b2944f3e648ab41658a1e0594762833e943f41cc2c88fd693db27b427d8a1e93c7289c27784f513c5289e55a84fb13c1287e27789f094274e9c8b7814919c925de28b8a3a920308b4480899512ee08b4480869f14020a3432b867514260c1c51f8e171489284e32b8675051a2dcc70b8b7a92ef08b448093550bce3a6a480c9011426287c5018976943f4f9c4804a13860e4f9c501891c81a303447bf49018bca240474d8d71121d240648085eb24561fb436c93191455280e32b93be93fb17fc6fa49018bd63a6a41ac737277a2442271c46909c5164e76b849d0b250d9e1b3883491c713e451a483d870647d2403c01b1535157e0c8855e852b158c14a47b989de289a3d4c1e316d91e760f18f0e8f07078c5af437388d60dca39ac7831a091bf61c1914e8db7303c50f45978cde165a31ac6512309188633091d08c3731448c9429b853646922afd0870f3912f62b19070896b4bec39a44b180ee18d223ec9c5096a26ca23cc02d020e328a23bca511d4d11be2ff937088cf02c462f8d4887a317a42f38a7081a30114068439b8c0a3e6a1ccc1f905b50e362868019021e14d214ac295247d0e263378541044a036c77280c31a910cae5f1803e863f17a42f38a5684c7181c565839b15b108b6195865d05162b4401993351d32267470d8ec916da29bc10c822d0b7219bc98b8b33071a2d4401f8fa106160afc85b422d8ce200cc1958e99133a386c5b683cf0b8d08660cd88130377098c50e40d195ea4c9405782288067034419581bb1c36157c32485f30ab64774338858b24f218ec78788070066113491587e5216208641858c111d49086676f82f8806719c41958e990376386c2af86491e1e201c06885f30ab647742c59279245e18ec0198c2b04320c7418f883c80670cac0dd86711e1e201c19581bb245e48ac3f3917f0f0a3c3c70d855b145203442af8649055603f42f991dd0c76154410c830b00662ff46998cef045a2e6c0759125217108b617e820d2502301210ccfbf05b5034619581bb1c36157c32486710ab618ec3208f0f0be647741558807045a034410c82db01d204540228b1322520942116cc6324b234320ddc67106b60cac5a680fd009a06ec34c828d22122c641c48b9b045a0be42ad830b07320dec0df86790fce1e140198bfd0dfa11f427f85ff148d0e662ad8a29073200cc2fe892a873319e43f3878508fa2ff401943899d324fd48e48489175908b634c804d173630248ce41bb8ce2)) (q (ReplayFast.packedGroup 6 0x161c0b54545a55a0a7c0889347071619fc20c8d0682cb02c404985c305be15141518573279e1a2c0b28249958a152c3b5824918e5059626884551ee64ddc8ef81648ed72b142a58c73083e4a522b9c0b1012615cc2a2473f914e30a22b9c1d70dfe27e22a2c5c30a8a15cc66d913f16b515ce16f85c30156151439f8ac5053e15cc9e7868525521dac10180af105f030c7ca476b8b862c6c5ad473f95c213448a945738a8a170c16f829f279e1a149548a1904d64dec100901b166515162a282ab05761daa2a2c29f0b860fe437f8fb304d64dec17b8b8a81c309ac081824a8163024c16f80b10ae6013c14e80e1071629843fe85f50cfe105c68340e18ae60a74058804f01260a8c2e182df004203840ed88390a8a1fcc22a40e185be0a8c010827b01c1162e345868509021f8a070cc7d01c115ce04980b10b860b7c2b9858b0716028410092a104f616a457084d11aad16a636090c080330064984458b8b860b7c01089028ae70b7c9d88f13092231f42b9858b0b522e6422a8a1d0832094a2d4c5c30d824aec2d4458b8b864ec4248827b0b162e64962458b84f6170c6738419257115ce0d68e1d0a9a106417245458d0a30ba058c09305be162c3458685105e02c4151829d25521cfc26885c3027a15142a58bb716b62c843ed82450ae52c865db85c304f62c84649913b0ae52c8613d8d7d1102116420f85728e7f0b7c3458b9d09a2493c860873e875f0bdc1338b28875b0c8c80a40b18126162c4178b2119b6134416f86850d16170c59380b114320aec9548b5a8163336c2e190c10556192c5ad83af075a030c058801d0502024499b4b5b86462cce29f906a964f1dac100802f100e493a590c2df0d0a0a7c2b2cffd269a159258dd2a125122874546c26705ed28662e191e2938343ac950482f85be162c34580930b86132c41782a308aa228c95d841f22ca0382417c2df0b16132c417890385564a6422a4749864614843a4482f85be162c26586850d16024c2e18483091a4584357845522ca4a822c5c0930b860b7c2c58937279e20bc3608815120624341838966905f0b7c2e1882f279e24dc4e08a1915c214845d1909a943343045ce873f9032243449f898712ce1e3439f49f9930a24a44c449c18b8644741d686d5249d24de24b849b0c7a1aac347482f8b860b7c66d8fbd055618fc34786c115c20c8c29f907a8b17024c151858b0b863ff41d686d5269a08043b5482586462b2c83d476b8b863aaa39fc3070e7d16a693a938e8b17024c2c5829f0b860b7c2d486ab0d8219fc592852125520a6436a83230e932b2c5d1907e8b53162c2e182df0d1e4aec31e8d0f08a9162e151829f0b860b7c2d4858b0c7a4aa489186d51746138a2d4c27b0b864d34938458b9a1e124c285845481f7464c07d4573800a270448344e3924e24fc619896681c306b40028905120e242c5778c328127024c16f80e109c61a3434586850f52095c9fb827b262e446410081272541138e27180e105be15cc05c875108a915ce27180e101260b7c13d85730b0a1604562879308aa0fd42c3cc6f1dd116164ce82ab0b0a18fc9764573a5f60b7c9b1857f158a0aac57082bb27b9138e07092fb01260b7c15184e30f5215ca2bbc08704464ac40ac928689c7013414f86830d12095c59940e181260b7c070868d0d16107474e809301c20b7c34586850d1a09ec27184d10ae6079c14e8bed166515ce13d857289c74b9c240916d0e9110762478dfd17da1342072cae11f3d038604980e101ca33740f185f314f234b41468c7d1efd0396070809305be09ec20e84e303be15fc2c0829d205a09ec1fc8ae10d822fb4673868f223246f496084ed0caa15dc4ec83230b0e2d6c2a69081000a03922c3c32307f21bfc5658d3b22d115de111813f256115ce050927089c7024c07082df083a09ec86d8c7d07f2138c7cf8cdb064609ac6258a53080a24da271ccdb04f6161c5ad83f9064614fc80b441da5ce0e0c155857f00421152070c09305be0a7c151804d01c217cc271934d17360454077841d19e21b0433f8b9918fa3dcc50e9337065216a4594441d809a1072271c78309221a2493440e181260a8c16f827b01c21b043448df9005649c2070c0e11f7617c491c40e184f60e0c24884550d5e42249b1843701c2116220ec6830ae648b2070c0af2589024e16f841d14ca038487984e30d1a1a2c34284d1255e095c562850903ce0a742bb8b27012627e464844e381c243cc20e8a6505be0fe42c5829d227e138c3608689010e2b8436a83231641138e1fc90f314ca095c22a9295158a14240b5857d05ca1b540618d7d08661bfc6488acb104a41b473e83fd20ed038620e82df09c61a3434586851e3a0a749548f1d03be079c53280e10f6a1dac268813d17da152c2bb923b0fc6286430783231ace0394835476b8996000c22a40e194ca20bc546876b09a21bfc1fc8bd914ca3c745f688190dfe077c958812b12fe03844c04a19a8121f8a3b5c6ff07f2132c0018a190a422e8c6ae44e38b160a7416f84e3227e1b5434186890aea15f432686af181e4f240568b1a89c70fe420e8a6504f6162c0f3829d0dfe138c3b58bd986462e2e56590808ed7324405788df121a023c00244e3853a077c16f86830aea1934a04832309c5162e20e8a6519b60c8c13d913f1812161e1fc83230dfe) (q (ReplayFast.packedGroup 6 0x1aa402e829d02fa1a1485181819fda1b520bec29d0cd63fb49b940b180ba0a7416f8093010a1a24058817d0b6e19ac0c0804f0ef63bfc1c741819e3e11520bec0b105be024c02e8ae10b6e075c4d181ad0a422bbc7c286c90a063e6a058c2df0d12024c2db805d010a02c4094919508d6141402786af025f10641c740b185be1a2404985b700ba0a74042866b025e3efc0be827b223a4a440c0830b1afa22049a784590a0e1abc8899201081a02c41488c691b910a466c1836a83034474948827b0a5a075c46e8c93041a44ec0c083fb1922030c46f934f27d2087c56f82910ae639c43668ebc852321d42b483152635060691d861a82fb16dc33585a902fa35f4440845882fb1dac0f087fd0a5a075c649820d046e08fc35784ed043e151c7f6853b15be162c0be81811b25087e4c48acf130904be16f80930b6e017414e866b043e4474948812f0425087e16f80930b6e017414e866b03c216a43fe8201025f0c8c069c53f1fda2b7a02ec08505be024c3358cdb00ba1a3c35586c10556192c24a8ae120f9017602e826305be1a240428cdb0572034c9e388a308a9034e570907880bb0b7c131808500ba336c1488689012616dc15c80d304f6276431283210bee107c0a189a30a7e1c0c10f812f273e21d2190ccdb0d5e141c07b853f11ae153409740d380ba0a3c2db8cdb0b520e2c10080d30d5a0532069cf7f01a614fc22c843515bd0a068a6910c84c70214155421f864614fc8084213959602c2097ce47169502c65c78966810b0b7c049829f054602c4042868d0cd604bc10f8fed04263b3a10fc647190e02d4904412f81ca087c64340e58c9a20dc96f408581620444151829f05be024c33580850d1e1aa435586c1250632545709347190e193441b92df26ce3c44412408585be024c05882a3053e16dc344812f010a03942cf866b02224d1c9b38c0e81cb021408885b701ca044433593470a123fb4140844925f2098c2bb8c0e810b16dc088832104d60214570936715960c8c808408582222b1404292f9124e107c625836b06c22612042c5f70a12092c0b0808516390c8608880e5158a142414092f90892107c1908263805e158c13181d48643249c2bb822715960c8c6c68fe8850319ac7f68ac50bee19ac9c98c870c9a16d423393da84c7027475d412f81620b7c344827b07ba4be493140b187620a8c04982df01621edc097421fa31e4a82097c027016a07f4059832101524e4c14092a10b6e208c41488471d222072058c2a3053e0b7c049866b01621a34345821f025e474c089937c825f3c4c6968ffd09a204bc1b387eb027a098c2d494052542353459942639a5a3ff43f5923b225e17dc12582631ba50d9e0de813c843f0a8c20e9314837b09ec50e80d9105d04be2688d2d037a04bc2d491e304d635346498acb202904be40c84ab01fa04ba0dec4d1095603f413d85a9103204be5ca896712fe25f40de890c81630a7c16f80930cd602c434786ab0d8204bc25e8b250c9a00bc24492df04d629547888748825f0a8c04982df0cd61a3c35492830d820a7c7fe93471e221a12058c2df01260ec4151829f0cd61a2405891d30226184c326812f043e0d9c7b993c886cf19ac1b3421f85be024c14f82a3076216dc34480b10cd6474c08986130c9a4eac097935d08d60d9c52a829904d6087c2fb8a5f0fd61b148224367a3a6044c309864d08d6122440b412f86ce04bc52a93c904d6030436293e086cf4d7423584870226053495d91650fd611243da892706ce2954135809d27c10d9e565832306ce138c2a7436791be437c1128e270f5625fa058c2df0d12024c151829f1a5a02c41b38ae1276e3e7c1358d4d19250d9e16f8093053e0a8c34480b1102a02c42db866b268e3ff469683670a0e16a413d862504464ac475787eb0a2235b432685991f3e09ec43a93e91502277c619931a86cf4d1c7fe87eb2476340407592972112437c21b8d6d24ea116432688810b322b7c7cf887506d60c544a483670de120561518d2d05be1a2414f88150a0e16a41118eaf09c714442714815a476098e99e8d00816316dc33593471ffa098c40b8ae1035a2b2c40f8b9d102a0c8c7ba8fa712ce419c0588fee84c716dc33593471ffa098c40bc7eb181d098e56589670402141c8788b8e8403207c4b38acb10322e743c690d88127024c34c8323007e0f5c09b82630c19024e049820125fa0a8c8c791f701260b7c10080b701521a242e1825708b1080604980b30f6e02d41908025024a009c10080a90356205c16f8093054620f4346888da31e47da41ec2a301261edc0138201002e223405a80b701520a048fb85c3107a1162446c0a9016606ac05a8321004a049400b8115102d1dae89d919b015e2ca2342c983121a25f449f896712fe0c54446458b95be08ac2c588750ad20c5418389068b173af4738803d278615ce7be8f81076e36922b4c87506d60c545de8948825f207c09742479c72241a0b2cfa91bca08147ea40b18ad24362049c09305be170c0588165048e013c1518545223a29840f481c90b164ab42b9863d14c5151614e804f03b61514345868525f2392a2a2d2ad1daa043c97c867f0ff9091e058809302ca4ab42e182df0a8a0aac15d876b27fe0e2c76a80210d161abc950824702d62dcc0b4476b8b86151415582bb23c515ce34787930d82) (ReplayFast.packedGroup 6 0x3562fe91212659034e24e84a51e2d01760d786430c7a09cc2dd80d3035a237c70e85050d82132c349919505ca437c52f83852732061c41c805d0c9618f41cc40d384e616ec28680d30936132c2c340d384e616ec0f281af0c96120406983dd04f6035442682f71b1d034e24082730b7607940d7846b05e220e41c780d30a1a09cc0f2846d06420d62069c5bb0c8607148e380d318b10d669fe90d6864316ec321863d0d82034c34942f18902013c0304273835e11ac236864b0c8e190c31e912318de06b428682730d1e24dc3548df302d204e40d88c29015e18540438ebb068a094a139c63d224631bc235864b0c8e190c26692df269e16ac139863d224631bc0d6850d02d2317c67e41e5835e11b431e85b722460794240847f035a3a4c2f990d683cb11ac31e86470e6a16dc96f846d0c96190c34789370d520d148ff41af816e02d405980a90c8618f40d782890d82132c349861527c20b745cb41afa32e06ba0eec1e503ba00c215cc5170d790a46049901e8503016c03884272385021616e808484ef1aa413d928f194e0942131c50d0eba32e42368b1e8493021c1124245979e146c5e4421f9bb2137c6cc42018ca6496a0e4c37d21e5067e2f88e6882fb0c8c01f4165a4ce485c3e88126825f011c3ed81e881cb0bc46a540e199d24684252842d261a020a049d0211dea12747784085810a0ec4151829f0d1a1a2434180510b7a16ec9b380930aca041c08680e126ee47145948f9f010e039410e8fad0045024e042829f0d1a1a2402880930a1234f42a7844b190214aa072c94512da0c5407240f78a3e33b2011c52709423b840118d86810b024c1d882a3053e1a34344868300a20c8c2dd853f010a038407b812e81c309ec97c940c810b16ec562850901ee02142a7851101c104be0b280e4823324f46d9897481c3176c29f86be810b14fc191808501c103de1a98e0481c314fc19180e1025e404428893b301ee25144d881eb023104be29f8323025e05968068eee825f25144968c3312d903860b080e11f3e437c07b4085958a176c081831b07ba45949448c2d21be299c042840501ef05949d980e5928a36cc4d840a1a766067a04ad0e91359024e14f868300a216f42dd8564810b0fbc4e7405180a21a64191853f026d014616f80930cd6021404a92fd00a24fdc2ad85b701420a740be80e50c9a1aac3608d6117824bd2050c5b701421612028c08505be025497e809300a2034c0978cdb01ed04be06992fd0cd60a74097804f0a8a07a40d081c901c904be93b89370c8e1a2c0be40f7992e02ac8e9828f17720d1c01880490719034e28686890d1a1abc030875d036611ac027812e80a3021416f809525fa024c3358051053a428c06980f7043e134434786ab0401087e33585090403458c07285630ac2191c66591cb04463244061934f15821ad42d740f785be024c3358051053a428c069820109a2060407b420185be024c3358051053a428c0698085012a1b04124868e81a70b7c34686890126014414e8085012a4bf4069820104274ddc22a42018cd62b1428480b104023fb41098d7d11023504062845910a609d4415840d052236e44e542139fda324c56f823f0bee004c8be4201958a176c2848201061635f44408d410a564da47ca801315e62e9c5da8669209108060eb8c93041a087a069c66b01a503de5ce898312a624fc4bf897d130a259c27b82ff0bca1882069c32301a6075c565893f12fe26144c486690fe902c6122827a80a3024c0428cdb0556014414782b9016214fc80a40b187ba1b3c7564051812a0b7c344868d00a24ab476a84190d5d014616f8689010a02540588051086a115477490d5083e0fd2028c085012a336c155809305be1a2456280b10b36167c324864b25fa19ac15c80f700a216748b28aaf1dca0d6413b8849083e31ca07bc5090bee10d4172931108b102c616f8689010a025415586490c964bf4058845500a243542068dd681630b7c3468085012a0aac66d8ac50bb602c415c8c0881630a1410993ff127e25fc4be898512f62624334846306d2155431a409585be024c335805d0d1a1a2c04a817d0c8e156c2b080b101ee013c1c792bb0f9503de04282df01260174346868b012a05f4323855b01ee02c20bec29d0cd61f8c072909119b2030c9a740b1812a0a7416f80930cd6428c04a829d05be024c3358fed01260b7c335805d0d1a025414e909109a202c48b185af0d8a2b0464986b5047e04f2058cb5b0161025604a82df00ba1a3404280930cd60aac3258649177205f41a383c325be030c904417d8c9603de010833f08a902560428cdb04c6017404982df0d1a03dc14780a102fa1a2c100828119b6276426880950a0e1abc312841f0646268c29f87030da2391c3b38919122235e448e409584f64a840fe80af012a0c82140c2df00ba13442d48093010a1a34345826319b62ee414783610d5e4e2c0de92a1049607f405780c305010d8666d84d10d5a4e2c1b3824c86430c8c29f8e47121e245448c890b122224741f0890484030a3c46f81fd138102863358f1d242602840fe827301860f0c76d417d80ba0b7c0428cdb016313445ce82010b522a2c4a9893f121a3c044c0405d810a0b7c049866b00ba0a74058868f0d5605f44078937092a070c027909108da37c20bec2df012619ac058868f0d82)))) (q (q (ReplayFast.packedGroup 6 0x1e447cb85070be2108a01ac12d0b2a36a40408e51006a03242a5853d1eae3f3c0bb8fcb02963ca401c933d19123ee20a5c14b07dd05de02084350b0a3f42099c3cb008104b62a68595008233d421a83c71f2a04f2040c54d0b2a00e467a92bd1eb64c92020c59d00823f1c01c8c7d1ca2123c02685950a7a3f3c2a58f571bfa2e6c2048f291f96052c26f8914808316542a58f570a7a3f3c0ba8da9019a22b42ce8fc900b614b41db803b00ce1b7c37291ed01c21c1c77381a5189a20c47e28317238500e601c8fc7008239440b08f5702ba3ca40b78595028e14b42a68cf51b5200ec06681a30e4247b403383b3077646ec7e6843508b2107c09e4039808239440b08f5702ba3ca40b78045028e16542a6841b031236a47e4852d19ea03340d1872123da02047c7803907723ee47e687ad027902069898fb8808305dc79481331eae36a40208fc70b2a33d40408fcd091e0f3409e8419071615ec2c08fa4810301d406481470a5a153404081891f920ee492286e50e0e068c87181731f9e3f140968fb883130f0487d4081806a032467a83fb0832020487386ef1f9e1c1c8714177826601ec2ca85091ec104ce0208fc7028e16540ac8f290aee05dc2a1854b1f9e3f347fd8709234e04cc26f90db1f95010602080a5819236a2020c595014a3f341ce8ee700820d6c0a3852d0a9a36a42a58f5703123bb21cec0a51f9a01041ad8595028e14b42a680e924fa3f3c6d4854b1eae05d40d181898e421c7c8f691d5248a02048dd8fd107f610d491340a583123b9c0528da9023f3ca42ca852d07764914372870725ee162a052c147014a3f241da862b07f60ff425c8fca814b05647ab81891dce01040a385950a5a02941fd80810dde1c1c0d18173189a3f12052c1591eae01d402081470b2a14b42a6864901021ba437787630e0e068c052817502e63f3c7e2844107e232cc3fc8fcb2372047a0c4c39d0942127c7e48fcf088201040a385950a5a10bc1fd8188885f11042ca8041028e14b4324818981021bbc3838eed03123d5a1cec5950082051c21787710dde0e740408fc907f619261fe83f11f9510be0a385950a5a442c38380e31dda3ca40ac8f56873b0ce41da80410a5a44d41ce8fcf014a10bc2a18fd31eae1ffc31ac22b11da3ee2315c0411b52188692280c913d5186e6448ca682370954062400fa34233a41ce800f0235183687a8ee68ba712742508fcf187a3b9a2cac5210b29174693e8fce8b6338147e8459f8772167a2d3c3b90942167e09a92448b3b0f4c7e8459595de3f3a2b4c5691fa50f2e1e58fd08b17420c7ab4185830a451c8f5458587960d3c8864577a1063b9a2b6c0551b5115a635b8fc48acb03748bb454d81b23ee21d5c3bb07723f1c7e883ab1f91151e6908f288a8b49146d444f785e63ed2233c6510bca1b8a1c6c5550ba10bae518838d0456021c2a282eb15ce1c7427b42eb8a8a28c41c6822b010e0bac60690a685d715141438a31071a08ac0438a3f08ce0baa2a2caff071a08ac13d838d045628c40438bf7181a187c5fc866d05160b748478fe688f3199c18a85ff24810bae10885fd0d361a7c17585d30e9e18ac23c44f794620e341158087167613dc5a344799022342a209c3f920c50e36936841317f2104c8b58479071a28d223cc5f508f228c21c6c38d0d3e48ac18886d6843315b40eb821888cf0c6418a8ae6813b16b42d884430139104e518926d22d628d40e58bf508260c5457f81e517ed104e518926d03962fd434f8bf71de61d7c196438d967e2ce21bac2dd042d00ce4228032864b19b416e82a883bb19ac34741b783ba06dc11b8062836f077432286410c72190c2f98467064a094c20481b6864b08e403141dd8c8238b40e585f303c609446a18325082606da0e5c08d0a8a3c0c0e5929325f22d745ee80bf04522efa0e5c1cb03c6204a0e5c1cb0d4615146988f0301d601d456d81dd06ea2adc90382f51e46352a0e5c5451a623c0c0758075071a23f433d81ca871b151c2a28d311e0603ac03a81dd06ea2adc1c68f2322ad0e362a28d311e0603ac03a81dd246e19ec2a38139071a1b0a2a3c63f0a8a34c478180eb238e4a3c50e8a8d22ad15160f193fc86f71a647919158839702342f981e30ea23b243d48b13102626742c4810d06f60dd42e3803127fa0f74a0081cb013a2fa49f08b868a7717a41ed451f8a1a044405d44798d32383211ed1cb051a04ec638823d08f108d6328823489c719842fe92d6898b03343e144678b121a94326444ba07e40e424e903c883b0a3459443af851a0eba011c0231f3d02860508f0887eb12741fa4405806a00f46c243f5876a44d43b8870b09890fbe19d83fd1aaa354404043e189020e421e1c06f1155054610b869902a237ac3628c5f007e169c134806282a30f0c0a8869902fa190431c801d005a00bc1eb911116a218342da84e1076a051462385ca878700bc367806282a31a6401781511a9a0f0a0a8c69902a237ac1e1cacb026d054632086390d32054437f85b5069e05f21ccc66b25d50e3610d8a5e870b2c1c0288da686d71a4c33585c286c3132c25a43598cd62f0a15bc663056e1d1c89c432183c608b2102c2050b290bc616e805085cb0a4c50a8f5884e70a2c337855b0b6e0b7413d8d151786351435485830ab248720f2c5fd0eaa24a20d7c881113d) (ReplayFast.packedGroup 6 0x1fa01ec0df076600f401c8fcb001a10a40ba80711b52015406680a71e5201d40c58fd101fe3f3492b80f11f920cf477e917302021314140852d0a2647041d0858d0b8e1a1c109410180ea153412a80c508723f4c130825b09ee3f1207fc0cd00aa00e47e5800d085205d4038854d0a6204d408d84c481e3495c7e480a71e52066407880391f96037c6d480cd00aa0ecc01e800d085205d403884c524e614b4658911b1aed03c6078818b00ea00d42a68255018a10e47e9826104b63ee47e28fb505e644949c28162814f36a406680351d66015401c8fcb001a10a40ba807109be441438b80a701c3095450e8fb881bf00f406f8f2900ea03840c58da900723f2c006842902ea00d4759854d00aa00dc06680670dbe1b948d08763224e1c1c12a81a3018a10e421a8fd31f920cf489592550a2618241f640e1801a00d47598ee71b5200dc06680670dbe038403f40df801a00e47e580351d66137c08040a5806e01e699d91ef1b0100f601a8eb3028e054c63e8e50801b00e47e58fcf001a109c7e4803d222a3f1a01ecfcf00f200e47e5800d08563f4c01e8fcd006a3acc6d4803726761b8437d84250a9a11cc19d836d07fa0f647288ee300e63ca40c780df018900f60528fcc801b01e47e6803d1fa60034052c3ab1b51003601e8fd3001a3f140b980791f9a3f3c01c8fcb00e200d4759854d1b5200dc066933b01fe1b8412c91d51f72346c052818f1ca23ca411c8149268a1e4c7e340a5806a3acc31a8c74807b00347e2817300723f2c03880351d66098408f8e51007a032c0528da901ff015407f40a5814a3f1c03c8fcd1f9e0ecc6d483b918ae3f2208fc0a51f8e01e47e6811f1b5215341dc8fc90836062208fc00d1f8a09840b980391f9601c401a8eb31b52015401b80cd01ff34ac99d40a5801a3f14130817300f23f3401c8fcb00e202466d4803b80aa0eec0668d2b0075003603c8fcd1f9e00e47e580351d6615340ca843710a63ed40068fc7008611cc19d8da900aa0eec066803b0dc247b437d836d07fa394403987f91fa60f0c0b781711e523b9c8b980f1215623c2006cda900f23f3400683b900ff495c7e4400d819a00d475980371f9e4cec37091d5001a39440a9807f045631147dc400d8dc2461c36f8731006a3acc01b81950a9a10dc4298fb500723f2c039879318fa1fe411581471fa6085400680fe80f301047e74045819a36a2020c54d086e16740f94039807201040528e5100f23d5c01a8eb302a601147e38043007202441fd8da923761882052c40f014904067718da8814b01e47ab8091007101e601c854d00f23944219840f025901e602280790766182c8dd4079806a011475980791e52053c6d48fc7008618841fd813080f301ac01c80351d6601e477380dd073e3f3c0bf8b9104aa05dc7e488ad094a029437a407b810612943878773100501e60788cc6808b00e421983cd026500e601c87291ca100e67e680351d6601ec01e80391eae032c0a9811f1f9e011479490db1f8e11cc03c8ee7020214b46934079a19e31cc693404580723d5c01a8eb302a601e201ccfcd006a3acc6d480c900723ca40a7804480730f5c01c8fcf0a86349a08fc3d7007336a4064803880830f1c30540399f963f346d4854d086600e422d80351d6600dc2a683fb081e10247288fc7077618840a38153029e3d5c6cf8f2880733f3401a8eb31b5200e422684091e3e3f1c1dd847312f900e66d4854d023e05e40f690091f4a0f041418fc91ca2010401c8f28823f3f3401a8eb3006e3f1c1dd80670dbe468489a811e82ef0d3c2d84135806a3acc01b8433086a3f2c7e483b9093a04d4033414b882e115c282838a8267102404887791ead04c601a8eb31e52053c6d480c90a9a3f1c9a28fcd086604b62a5845a812336a421980351d661534066812d0dca1c1c098814702a63944048801d07e504c6219854d08b614b429e81a302ea3f3a096c0cd006a3acc01b84330a9a019c1d9845880f301e47e6411fa2223f2206fc2691f7101e601a8eb31b520334022d3450089010629680411eae060c21980791f722ebc4268568808b436c7e3404180d610b402d80351d6615340ba80cb02a61f0c0d182550e4232148cf818b1dce12945f04039806a3acc01e806b085a016c296817b029e00e47e6854b1eae032c97b87ff0f861c7c1158255234e04c4170820f07ee08847da4039806a3acc06f90db1f8e44d484b87c0806b01147e48435023e44340228fc9008200d401c859506a2343c7fe411f808a3f24071c3c91fa1020608a804b221100ee01d933a808b01047e380351f9a00e42ca852d076a01142388505092603bc0408ee70942497c3c78ce901c2038c2a38fce810316540228505008200d424980ef08e23f1c19c8fcd076a420c7ab84c30ba1011601c811f1ca2011430680810b2a00d47e680411f8e0ed4250844d12fd047e04080351f9a01047e383b50b2a113408f92331dcd02062a68039264a39441cb80351f9a1654296811f1dce128404088ad0a863d5c09692d51e5104b69cb92f6823f00d47e680411f8e0ed401c8da9248a1b7c8d091351f9e433c08f40818a9a00e49928e51006a3f340208fc7076a128440187730dce1512020c0351f9a00e492b8fc918fa394486d8fcb1b52174c2cf40358b2a01040408133006a3f1c026848f068e)) (q (ReplayFast.packedGroup 6 0xc9618e8927270e1f743ab87d522fe4d047108953041a32844b3431d8bba0c5c4b38325130a17f418e4325864a177418b85b7130e17ec30e87d70ed23b1c49f833983c64d92192c5dd062e0c944c385fb082618743eb87691d8e0b7449f432592ce177418b83250bf24afc4c2831d925218740eb87d321624d9418e43258bfa177418b90630c3a1f4c85882dd063b4cb449f43178c3e262a06fc2dd01bd0b6636084cb05b10b8e31e82d985e21a4a15ec73509961b042829197022209b413185f723e50aa69e8934b0366044414e8e1085371ecc2b586770ae10a0e39a81c085030b745d4426d8992269a134c6c115a909862f8838680cf198c033423d804a08f212dc34b07c1043e286810e84b314349fd4125860a084a079c0f3024909562b18f528473009c40340e5831a039211bc5df0c6d08ce8fc86fc8443190c9f042158bce188a109c5e90465083e27e8d6a840f177482441f3919649b20f6c7b714f9077634882dd051201420e0c2f1205d06d633682dd0a71047616e8aeb16ca2ffc08e8324834b17f45ac41a39a6a3c920c4c6670bfe019a0c2c3712369060691587e70f2e0b8c74d417f829a336c2e481df263a0a3415382df0d32171c6a2857503c60a3415386990cde336c111932b0eea306c07c831d1be2482c2da414d851a06140c482df0cde06042e4814d0d323514077855b068605fa0cdcbcb060a31943ad417f829a061415181810b9208b40c4869905be0a34337817f129e299c0df84d5025a409a0a6c185054606042e481890d320b7c1468d450cde4fdc9b784890906121c22a8f830d5205320c0c189030a0a8c16f817f051a1edc34c92a103f2060464b885c830306240bf818505464a8414682df057e0bdc2a092bf04560be4337829b0d32066c9a381a3028e05740df84d503022aca0d1d33d12021b149da9034830313540c0419b8bea066c76582528313061416f82a302fe0a342e38a15254106160c49109030a071414681a303c64f4a0d1c17f23e1062e0df84d520b50626088817f1bf506160bf828d14aa04446fd417f84f60614884823702fe0eba0c2c2df02ff0f7494780d9143a329c89e417b87ba498a0bcc5b7257d05de16e866d0516085c6e587fc82df187423a87d2829f13340a7816f13a505ce182897882df05cc0b784c9099a053c4e389b5095605dc4df812d0c22021c49c896502f21f343a98cc482f34d044e892dd139a4ed474b4177829e133426489c70f8e26fa0b9c14f099a26d42648517138d05be0a784cd0992271c4da816f0f4a42c49d089d282df053c26684c909564c1429989c682c70de428584c927a204440d09321067e356c0f78beb1ae5053e264814f138a12ac541414f8956053c54189b2829f12ac32b86730fca42c49d08d89137905263d98592826b16dc0ee41339bea34742d941318c7a192c2368aa6824b0af4092412d950e274a08fc55d0b11046e4d58390822f17f41c6410187622be419f40ff8992269c0899375005e076ca01408f9f5e023c80e87b881eb070430d40f19e42220a071d235075d03862838ce681bf19b45d6837501c20aa426880df0d2903865d68ba9228e0384568866d04560a2c2dd869509560d545288b2f03f60b54071830b13420bac22784470a6642ac3d287af10e242c43ab832d16c22dac2718b6281c70ecc4d082eb143a4a6c29987a70f2e038c5b58af116a9038e6df8e6704fa1dda070c6311da1037e5689147023a18c4a098454814f17947ef872b0eb6081c8d4832c81234b2c006408385ba01fe182822b221209ec0eb8d130a7501ee18885fd0cc24902033c30500b70c5492040539886048c07a849680930f1454940458bba17a455f403d845a30d474f403983c609ea01ac0af04d21aca006c00d01c600d2006c00d1eae00f401c8044807b012401e8fc71b5200347ab854d07761b1c7e64039809236a40068f5719ea00e492282d91ca100e64bf80391f9610a4029803d1f8e0cec36f8763014d014e01a854d00fd012621a8034807b495c01ac00d1eae00f401a8184808716341fc404185e609b201ecee71f9200e47e580351d6636a401b8041007a010c895403d808200d47598da9006e00f477380dd00723f2c7e4833d084e016c0068f5700e20ecc1dc8fcd1fa24c9c7e980491f9e05fc04187df0e121c3c0da8cb10ee60fa41d091b90c121bd40648fb91ca208e48c44049801a18bc7ab40419dce3f2425284a11f9e01047e6403d806a3acc77380dd00723f2c7e48427001a3d5c01e8fc7237601ec022d0df1f9d010e3b8877322161b9c0298be0807b3b9c1fd8fc9007a39446d480391f96010c2d38fcc808700340218f56807b00347ab8cf5007a3ee2021c3cd1691003e1dc84a100ce003c36f403d98fa01243d68b2c801b00340ba80391f9600d4759803d1f8e010c0708091008a0ecc1e38da91f92033403391ed05010116070803d1f8e003401c8fcb006a3acc0228e5101960ff426e86e90ada449a022c03d01be3f248dd804481bf037c048404581c200d4759803d1f8e010c006817500723f2c022828123da019c6d440df8a9a33d43f5801d086a4ce420f8f9519ed029e28d83e68123038401c8fcb007a3f1c006842902ea01c40488fcc80ff10d408b403d81c2003401e8ee700fe00d475980dd00723f2c214817500e2011437a407f894a) (q (ReplayFast.packedGroup 6 0x11cc5fe40f58a121b040ad90990e8901e603c838a8147000422680a325861e4c284807100d601bc0b581a91cbe03d473740a38512113415e884b099e0ecc000921d158a14b40a3806b00de028c0088105021239842a088d307e2395474785911d0504262ed806b00de042472d85411ca607c4410410980d601bc239886f1166223c18a819a820b01c40358e7f020a3a12051c2891096487467b86dd1042042405c400f8132001c03680711e96366c75087011e890006000800f0222043456286c100e201ac037807907160e4420884210796397c4158f4e80f31b042bd858105e24ba4348400f82222b142ed8001001e01e40ae80a304f601c40358e6b1cde35a41db83f11cd9028e035806f115e21b446188c1060a3a8c10040798a1201b4035806f00f2059c71881a901ea38ca03cc001158a0bc4036806f00f2354c797407980da01c479e400f80022b14360806d00e2459400782f100f2028c20a8f3c814714242a5816680f30574205807100d639ba007d1650a5a051c038806b083e003c0ac840d1d0a01e473f83bb1add003e036806b1c65000622686c1099e4514284810d19ee00040ac854f031e2292000c0990002028c04f806d00d6059c71e8e3f1aca0f9471183f1001e38ea03cc001013e01c40358e4d00f235ba1e5c07100d601bc43d88bb11fe04946678cc886fb219c3318b6686f72264619888486c73dec1bd42b18b9e0ea2154c07100d601bc95a8cc319910096012802d27ae4c820b1c16313a20a040b189d126ca487433682dd0516077c4bb8a9a82c70aa40b1861f158d058e4ba922b0fe21d5c8c1897502c608b40eb922b0fce1cec145851905ed0aa6190816382c6280c4e741638c3e30c20aac28d26cd022615485ed045619c4158815506c648ac3f387b306fa14342b38111169a075c99085350ae202241ad81b302c637521bec2a902aa1434158822b0ace19c4088941116990d8e0aa82a9045619c416f8e0e82ab195c158815506c6308450b4363a4561fc43ab865702aa49446108a048563055470c922b0fce245c1588e0910ee293a158c877142d0aa60aa822b05520c1418082b11c32257422f93ea856328445068a0a85530bac2f68e9a82ab076418485ed08ee13ec91587e70fe21ecc3ab928517060554929417d8d3205f2142c0d908aa17d453940cd819a3732126c5c5028909163888086838f071c0e2908d222d043e08787f6846f3ecc0819034830309ac081824c821f11044fa85bb21f9042618c8db2819f15fc851401f803e12ac3388109021e0604067836325f60c8448b93af0bc64a2a067c23709560424067822d0a0a4bec19081df03ce091424a8cd7056220e2122c2a127a6276211bc181003e1fa2067c181003e1fa408789af062e04242828181003e12ac32e922b0fce1e5c11b844d00c204441458285180612540678263197611840958ca9217a0912142c06106c2465c0ed85e0846f28044f287b706760a641364181821211f425593df062e043c4e5837d1a1e11b4235822d10a22112087c01f15ba187c9ef8317137a1974084801f0d3a043c32d84690eb219d4752818111c6258a087c69d095648ac3f387b316ea0c1c1548a408213187c495401f803e0f8411b84f3079a12ac1ec8999131e196c14290b4803f0f3425583d9050a12ac1e583d9079a0f842268317096e1974158810f06e6159c34d8671003e26c4084866f1afd0f861e684ab07960f641f0844d25f6415a1f0c3cd09560f6497d823709e62652142c35b036508de1f084ab07b2195c33a87e70f661f941e684ed0c9e26f411b9285050a32621f0c3cd07b22a844dc43d98c3e26f427a891c879b24ac91587ed0db21a6c98c43cb879612fc1e684ab05d626dc2798a2913250f3633884ef16ed0f2e5778a9d0bfa293a166c2cd13c60d5c52742cd8c9e19e43f382cd147a0f2c18492a50bc63e721e5caad15690b361d385170a2a0b3490d8c0487271414283839280bf3e7c293802309821e3c8d0912b00bd04162398105098e0f0e386870487570b748c08050874303ac62d815901010e7e0f182a4873b16dc9634397899a0bc21c6ca9905010e1e6ce802301290dc64828925033a24c21b0d1970a3d055618285ed0e7605547ef43558cd6452a19fc6510f410c762de87a8817302e44b142078bca47648eb40b9817225742fe85dd0c3a1f4c858926112b102e619286c112c602e48a2893b0a7e07063318206817325440e0832527ce4fb44b1869f0996133c4ab831712b20bc425782170172257a0e0c32503820a244b084cf0d8225448a2853f1d29070618b83250382257c18e895506ca258c7ae84fd0a02255c1b08908863b0c9418e82f1042d0c760e0895f064a1b04860892303b20c720e0c951067e0c9436081c112ae0d1c4aa850706aa0db493489230bd24c2c80c85ff0a7e09cc4b0436d80c606dc13d435589e2256a1a3c4fd1551070619f83250d82132c0e082e312124aac4aa85e716290cfe19286c10ca2194c4af89570e6a132c8a2853f064634dc694868305b10cf60a78a36867714142f093ba864b0cec4af83250fda1b644b185fd0dd90cee4b2833b12c60c943f686d90bfa4e1a19dc32112450c969158964863b140c4b1431793120c7449385fd062e24fc0338966862f17f418e8927062e4e1c3ea87b325a226141928273130d) (ReplayFast.packedGroup 6 0x3c42a86c1008e1f343a1806922fe1f5438a800900da01c427a8c7f09d218a40458505099647cc09a801108de212a045c8b3060e1774371404780e201bc0238cc900d301b403888ef09d62382023c07100de1e540238cc9117a23bc47f830709ea119a023c79f0e9e1e5442a86c100020ac4036806f0be6011c45e88ef060e337c27a88a923e62fb428288d111aa194c9d6404790aa01c403785d9008d003e000807100de003c3cd872719922192007c00110c201b403884eb10bd0026000806d00e2002442d8861195e003c3cd88590e4e2154000833910c6323c432400980da01c40048307116e32bc3cd8727117a2154038806f191e176445d804782f2212a004c82d09f62154036807100de055c0ce87190e361e543b08caf00120ce44758ddd11dd0026004832e808319446fb40118022215400082b1116216a445c401180e201bc66487cf0e9e215400082b100da337c4ae85a91135001e038806b0a02100a000c8550002001a007c31500da01c465792291f19002618a8892800f001c043800f05ba003c004806d00e201ac73b80a31e79003e004800700e201ac0378323001e004444283151fe239e48bd900e8023001c007806d00de337c3a788110022225c9a88890802301b40378cdf0e9e20443a68337002221e495b8872802301ac0378124801f01b4435889911722224180920d0e9e204490c88b48013001c036800f0a220024008886b11322224180920d249a4e22008c009001e1444003806d00d601bc008804106f50046036806f06fa21a2004c009001e349c33683a900d201b4035921d020e0b7414593651c6a481c422913a8013003c693806d00de002400882dd1e5d004644c806d00de0c8c44483191e6100260078d2701721444036806f16ce0c4432f86630cc23cc41918195064e09c47978f2705820024769400f904e01bc0238011001e01ac731815d01164874191888906323fd2045c00710360c440634047800e206c045807100d601bc0238899024a1ce48588715259a22a2023c007008e022c036806f06020bbc3a5875b0e9a1c9c19b874f014a026405640c780da01bc18082ef0e961d6c92840ad80d601bc09288bc814b01c4037852f065e027e66488bc813301c403785e30bae189c350408b8022003c04f808b0132028e0ae921c8117027c0458098813f0c54946409991120c44442408b80d601bc16e8e568023004400740798cd63ad2007c00700f2036c00380790c3201b41248227018600bc0e98ebb109610ec045809922f201b47a0800f0a2e027a04cd1790c3201b404c85910d6e3caa04cd17900da1adc79f408b9e9a3cb42c88f4880f333fc918404780da01ac03788b912ba21e4020ccdf0e9a0cdc092400f80da01c403788b912ba21e447d8cdf0bc63c6c2ea4007808201e40078e3d00d601c40378e5f000e011c73c915d1965011e038800f00d601e404580471d15022e03c806b00e2003c0038e3d18da39e402091731c561484743809f094a3a04045806b00e201bc0638e5e811701ac038859b1d11011e29080a28083001c03c800f0a4201ac03880c31c7a45cc7158e87240639e40208443015a3a02020c07100d60292007c007001e030c060843f064e0104023400f8a42001c03c800f008e48c4045806b00de31b472c80e5238e4a3c04c40e580de01ac91891731c4a398c1f88e5d015b129404f4099a2ae00b407590eb1a620fca045c0bf144d011e03c923100d601bc63b8007008e466419180e5238e19b4533404780f21484023400f800e05040078cab00830044290807900da01ac72080f51c85003e791800780f2003c020808b0952001a045c06d00d601bc05680c1027238c478188c511b9001e03c800f0082143c635806d00d601bc0038e311c823c0c0b4821b2706022c72184b101320ca407ac6b71c6d026694e8c6f1e8d001e007937700f2051c04c800700d601bc07a82f3238e398c72b8c29094e1a2c7228e250f8a398207ac0f5015e030c0f640f580f2003c0348a070d320104287937700d6102414291c705ea4cc4903867b1ce50106034807100d601bc72f8e3d043a086c09c80412416281c73c8e8b21ca028a023c06b00de399473186b71cb1003e0078046814b3a2c051c6b71d0d011e03c807100d614845778e86801f1a640078046813f22d4188889c80f3023400788e700f2146c46d407980da233447d84e711cd003e007807100d64ad4154877d0f2a347a023c06d00e201bc45c88fb19921f3c393874f101a337c996895d112e19b41498a66801f01c446887c7119100060a3809f00da01c4037852d0d821424000800f25f22b1403c87db0482011c799815d02b63ae47af80a301ea0ecc0528db68147133c17882ac80f31b0400792f900f212e49e0407980d601c4023800f158a08ec7374047801e1b0497c84b880233c8c7bd9156801f01c4035806f0d320ea40078c7706c6320a007c3a917ba1a640468c8b008208a401f80c319350006038806b00de00041d492150dd5000636080010146003c12b83cb10564874191806b00de0bc41568c59180e011c29f8e58801f000456285090d82003c17882ad054e18fc348857d18b2152c912400f958a00042fb84b500f214243608135001e004407a8ceb02d5004621e8168801f051c00880f5001d00461fc807100d6004473f8e851d16))))) (q (q (q (ReplayFast.packedGroup 6 0x136467080db05290456026866f04f6046c9d88fbb022a156c1b680ec82370134337828b0216122408d82db1e42018c542411b8cde0a2c2cc80630c99011e7f9837101123fba014c0fb00320b7400e828b005219bc12a81450ef600cc155804d278a3f0c03b807304f208bc40e40338ef64afc5a69347254e3f0c2fa8f42805303ec14580290066123c15540338052046c00c402981f6006416e828b00520b0c15f8181008e325c79086470c820d34155804d02163f0c0e88b9f02160d3463e8f21254e1064128814d04fe00ca023d0db219219342ac82aa8053007407d801905ba0a2c0a3816705b618e431d8173004e00ac017802902d2325c05780c3025a011a0b9c173030306fc6ab4173992e223450d8901000505a6013802f0052075464b80471d860534112404798fa4a9c20c88a3008e0f7406c827682cf051c00c828b058e059c0ff8027005e073c01484890c9a436c01f4167a2ce00640a382c701f60b7414580b5017e030c13281f506921dec26c8fc318fa36d40df939b045a312c295915b2135051e18980fb80320b741ad81d701f6195433781470006007c12e8f55151e27220a3c1e30b02006416e80fb0cde4d4c13d814700320b7407d863902b304f426b4147803a011a07dc01905ba0a2c07d9353028e15e40ac814703be05cc790801901f60b749a981670b020a8c1ad864319a6049c26a81bf01f2105c20d816916860efc48980030e0623d44884173803203ec16e9353028e059c0ef828b05b645545b780bf018613540df852b1719059e0ef8579009e0a2c1bb816705b6455405a80c310722f6a0b3c1df05163c8441c8159828a19320a3c0fb00320b74126804f26a6051c0abc7cb04b6170413d801f2059051e145824d214604cc09ac1db011630ba07dc04f00320b7414580fb026a4dfc3fe413581f6006400e814703b604d45f28409242d051e02782dd03d2172412a4135803203ec09982a30516076c09a92172192318209ac28b0116007436d8135057e051c34c864118da16d20a3c2bf06160b743f984d709564aec88785af000617e4859413585ba1fcc26b85f5007e04f2099c04f004e499c0f485f51f2103ee2bc801d0afe16ac2bc801d0afe3b340fd91ab0c290066145821701f619bc90f82d503f23c841528345026a04cc00c80cf0af20e645b28a70826b07e4337821705160d1409980cf031504ce14591b1004903ee00e828b026a0b5484f82d10cda459c64992e9009e4d4c8aa81c3016a02bc05f80c302660684096802d2646051c81280fa828f000c00f905a826b04d42e3828b028d04d61458135028f19b416b915f26c905061dc905a826b04d40a68bfe826b0a2c00e915d23f604cc13f90088267085c1cf8f9502961abc8298ddb0772416c2a484d6825b26ac22c412585ba000a08dc2dd09a900a6015801b02364c5a00ec7eb005a0a2c0148351003a0d3c092803f025904963f58351003a00b4014828b024a085c096ca85227d04961a7828b058643241a9403380064a8401985c8821b2edc0c04109870602b2082c5f3036e0caa07acd7d18910396191888101c5037e2ef86050265031e88481b9192502b636084cb05c6343a052c5150a362c0a051c96f033a26da04fc24516e1026660e82891829022e6b18838810717a40ce92e306b901ee11f86b080e301ec0418b3700e22f7a041cb6300f60bac06f8083153d01ee36084cf228901c65b182b9134101ae39185211fe606b413d8f648007274c0018e2912f202e403d89b480d3194c3fd400380d2000c4e689d3276a0cc449c85e50ca2045c48f880500d61b4c183897880d7274c00189cd276a0cc449c8117123e13d44df4003800601a2009cec70f7e1c948bf880d223d000e4bc800300e20c1449c400392f201c449c8003002601ac4d489bf0ca613c429d4003a76a25e40388939123e022c4d48bc70006053c0a6408b8ca613fc985407180e2078c0e593b5199a247c4d48f0718b901c62ee89d280df0da414d806d8faa085202ac14f1c3d004e4e9806d139a01544cd8117002624e43dd80b880db0444537902f21e64bec53c829d05be15fc240827b028a351459a405587f64ed44e98857139a15548db898b00da26a402c805480db4ed44e98369072a26fa02cd3d126960a7402c406b83ae24e40ec89cd10ae267466d814d033e01a64da89d3133626fc09691fd034501564e689391336015411a891e80ab24e40b9899b0bd6194470782df12f20a2c02a88f30d4101666b18c9703b60cf202ac1d90bda0c143ab874124a20cb41188d390171011e8169023062e0ee46e6400980b20154104400786b60d82000c0090002001c42740098002002447f922b0fce1cec056832110f900462ee86f6801f19bc0768a2d00610026000807100de37bc9154007a45632346474001800201c403780070e721c5404f40078002003c003886b061201ac037821280030004003881a80030004410806b00de0c542f4819a8003003c183800710aa0004036806b00de19b4092827b066e1d7c196830b05ba0a2c79a8efd05a9001e004884310aa1b04007806d00e201bc02387cf0f9a1d3c3a18069000e004427a84eb116a0c1c2ee8cd4802301b4038806f116e23ac1838cdf1bba2284276850126da2322003c00f10aa1b0402387cd0e6600041588011000e2fb446440118be6) (ReplayFast.packedGroup 6 0x2ffc8848d47190e012c03d90a4823f007432e411b8f92202c40084e4822b011425d876e820b1dec82640fb940a178c4eb40f1814226c450f908081db2a5465640e9874e28f206dc2dd003a16ec80440bb8a2a239205ac6c105e20d62059c287056d02ae1bb811e809b17f45f8403b8cde00ec116801d219a16e401f90a1003e1a949fb8a43054602c405980b7119e0b342959030807700ec338801d0b72134c615852115de426a01dc03b0616156c337801d0b7200fc15f8bd70b5900ee00e85b9028a0c8411680ab003a00fc96e866f009a0a2c3388a211d3600ec4ec40ab803a4b74960404d8516351400e803f05464b742849343187e03e4660884503de0d44026403ba6563d62000c001007502a600087c2809f0004939404d83f616e490586f2807f16e4026803f0872156c031404d8b7200fc1d29009193a185201fc5b90ab619bc2d686f3078248148ed9008807b0b342908f8480670a2c3d140299e6a3f9c1738ffe804b041c553401d862e006600e8019004a0b74019803d007e12ac02682a3027a15240278029037a02a448080ab09a902a61fc85c7163100a60de841f081a2fb48608029029a170433c87e5216202a430c92a081530fe45e28dbb158e29fc5588a6c809f00f4012804d007e00cc09e81bd0a920a8c16e8019003a013c224841f081a4304014814d0712095411780630ac202a46dd887f1f861352054c5a12541018e3378ecd235a16aa027c66f007a0094026803f006604f415182dd003a0a2c0a6804f11ee1352027c1bd0ac615842ad85f70b9228ec6e984d9225e092a026c03f007a00cc09e80a9004a013416e801d0176172400e80190066013405480bb0d5a1aa42ed802505ba00fc02781d7095600f412a854b025e018c6398439016a3b3430a86470aa202bc13a826f26663e54649800313b22e2451992a48177156c2be8ecd0de602d60fd920a81530094026803f00660b7400c84d50a0a1264235846d016a079c0ef8845220e02a44748458816b009416e85c5017602e400e803d007e00cc09e81bd095602d433c87f10eae408c9288e00817700fc255802505ba00cc05a86790fe21d5c3f387b300321354282849908da11ac027804d03ae00f43db82e502c6211405d830b027a176c4998d25179625ca05ac1250049013e31e804e80c716ac323804fa6661352026c02505ba2d3201fc02500320b74019801d0daa00fc0268ded009e46540df404f854649e40de8dc2809b006400e86d5004a0b7402682a324f206f4634404d8032007436a802505ba172400c801d14ca09ec634403f8032007436a802505ba00fc02785c914ca09ec026404f8daa0a8c014817b009b31a46e2403f8032007436a802505ba0edc1da803f054600a40bd8dc8807f0ed41db8019003a1b5401282dd0b92299413d8dc8807b006400e858f09c200f41da85ca807b1a9c3528643004a0b7400c814509aa0ad424c4033804a0b7426b802505ba00cc25985ca8067009416e8019003a00f401982a30daa01340d684b3007e3fcc2e48a6527020dc2026c03d00320074012803305ba115436a85c90afa383201fc019003a15ca019c02505ba00f400c801d00661b5201ec02505ba135a019c4550053253c2e44025804a006400e8a1d2005009600c801d1076085c05780c300522e6409e8f9508b2006400e883b0a92085c1458bed15d22bac0124029818602bc22e80c3015e006400e883b042e04f47ca84590032007441d8549042e095c0da80258b9238ba00cc019003a0a2c01e866f004a156c01482dd05820b14910803f0afe35143bd822d02fe00cc9ec8489233a072c07884d907120a52019c025007a0074337801900520b141a092208053156c337828b042e35148a3828b0ef62eb4244919d15a2155c2bf82792011009601e866f003200741458029004a00cc10b8cd1009a03a49a384890c9a1e2c5424033806600a201fc6410692479401f4025804a00ce16e85c8804b013c337828b042e1dec0678597004a33840998030805300f4031801d04aa19bc00c828b26fe1dec07682c51d9a16bc62f80fb0872482c0a580b501b612f401490a3006503ee01e801d00320a2c12a80630cde4dfc3bd80ed058a3b3497880290066013c1c785f502b100a6323828b005103b68298ddb0772416c97882a680c719bc14582dd02ee43dc10b82cb0902351c326403d807a0a04145806305560a2c01e85c3028a006407682c9214604cc09a804f0b8605140ab40eda28e018e01e85c3028a006400e828b00c60b3c162877b20a6376c978814080c700f42e1801d00c6414c6ed83b9204a16fa031c019007a170c0a2828b05920a8c3bd9347254e044420c88a318fa1b0c224845104ee4a8201ec01900c603b407d82c5020a0a8c01e410580c6006407680fb058a2e8413d81050af24a82082c06301f60a2c1558019028a0a5c16481df024e02cc09140fb85160a9c00e8063003203b48298ddb0772409482d40ed85ba2d946fc80e92439018e2e3857f26c900a65fd82aa8033006416e80290b8e00a407d801905ba0074145866f00c62d3408a92d903f2166407640db8ef6036a076c28b0b924e4c8e4810501da0d0a08ac2dd0cde0afc0bf85c923f6156c90085b481b73f0c9a3406384f6051c00e801901f600a408a828b192e19bc16e80630ef64d1c116817f01e2)) (q (ReplayFast.packedGroup 6 0x490a02dc0ab00b503466d789ec815701fc008828100fe487407e936503ae19b414582dd013201a40738289026612ac266807105d6029c2f280ec813300444dc408980fe01a40088089148a02ac5858099183a36bc5bd40998b1a02645bd9171180102ae5bd82810b1a04cc04c84ab04f9022603f801101120a0406884f90ca2039c2f2833f0faa02ac04480d109f2039c233871315ca27f45be40d180221e3407380d114124de2068c0110f1a01fc03484cf0d824514073937913de0ffc51540ab8c3a4a7c2fe8b0e812f4c1c94f8ad2811301fc034828909f2039c0448a2516ae2f340ce80408113194407385eb0dee01b203fc089000501a60448003002226e4034831701ce1c0c4cf84db137901f6878936d27e101a6034801d12de251c316892e80d3007400880e700d226e44b78915128e194418a81450bca462c58a89b70b522642034c83f0022039c03485db0bea170c33582d909f24de44dc4069803a01a40ed807f1f86054403e848d26b501f600e806903b601fc7e1815105460a8403e80970d5619ec5924097862e004407386930d5e19ac27689b91322440c4dd407f802201a403e81e103b620e403f8495092e1aac35380830d060592041d35f054d01fe41c8129003a0c5c1cb8687193e2ffc9dc852102a21abc24589b9132214fc577836520d101f60f081db107201f495187f3072e0a9a03ec01d1f86286c0a8807c80d3014415682a5022619141478c9f00d20dcc03ec687257501a6152828f055a44240684051803a0142008c06903c617cc74c80110f06501c53c879d199a02ac00e811325ce472424493d707ee2bd416f817d0d060742008c06903c60224073807d00fe4fcc4fb85bd14722fcc61a8c270ca600442ee8c5c80ff01a40f18e9900fa0984152801d00fe05e416f407f803a016e4dd896f0bfe197c073805b128d01f6034808901ce01fc03e801d012e020c5f98afd12d605e423c8bee8107194c07386f7101201a4041817901c22f4457b8eb716ad03863298346810702240738a4b162a2f5203ec09700fa020a04bc5dd0bce2f4a041c089145e2fcc041896a80fb01a49f9807f0112039c32986f70da21d6c404878700fa16f44e891fd1dad01f61c08e990be6078c7618e9d247a23e407e829f06b60344075847b05f23ec454a40698112000c03e80e70b7a1cd403492dd089a4bbc1758521012e194c5788d58812f025c4d887d91555025e37b8809012e305c9d08c22812f19943ec8ab480d325bc03e873500fe039c0348a91144a2eec2f48e49012d01a603e873501ce179c03489e1145e194c94f87d913e209cc52340698bce1cd404180690eae025e39a80830ca616f494f8335033a251c16e8b65136d020e0388bdf21262bf48b88e9513420a245f7407f8e6e2eec2808a2e80fb0074044807d157a2c4478c8b8080fb01fc13d80e7010629dc1e88a0f16ae01f45b6408380fe09ec00e80e70106038418a831113e2296c57b831f15a601f458a809718f103861968e950ebe1b6454b8622810702d422a407f92de022400e807f157a2c4478c407f81ce01fc2f8827b003a020c07081092636277c38e8479184503864f189ed031229ec92140838b6e4a0c05a90090546050203fc96f04f60074044808300fe047416f8d1280ff17c413d807f01c22a7c74a83831d262ae2070d2ff1d2a348c68985b70d1a2f1c5f7407f803a0c541888a5b15a60bc403f40838be200740448653023a04d41f1831513e2296c04180e1161104d6329930f13c24bbc9b5411d957a2c4497f40898296039c04492ef1d35022609a814b0112053408f92dd0239053609a938d028f113408f4089826a052c32e801d028e11340444135826a195c0a689fb0cea1fc43ab9251141105360a680e71d3505360a580e70d36195c55185e91521052e0a585e50299052e0738e9b029a48ac3f387b3029624040eb92851455052e32e814b089a00720a6c3211371052e190813524561fc43ab814b1682291460a939116f5052e91587f10eae04d4338814b122a028c5d883248297039c2f28b791d35051e4f1844d13b904d609a922b0cae0f7c4de4135826a187c60f414185d60fac27c4135845a077c146832127a62ffc08f87b70ce2039c9778e9b023a4b745218a20823b4bbc09a8357151e308a073c141023a0c1c5bd814701ce053208dc5fd250a1d9c08d4147a456047418381470cae0f7c5bf411d81ce292c30f8a4881cf039c507869d023a0b744f880d5149104760a080e7148a051c88481d70a062922073c0e7028e05040a582dd003a04742dd81ad01463dba0a5c141060e2dec0a3828d0d3a2b945bf86630bfa046c3b3928503ae336c52a820d1db24272073c0e7148e0c1c5be40e78296283c0738daf13e1039e0a0814b148a051c14680e68297051c14681410d3a0c1c5bd814b01cf0b749b2866d03ae039a0a5c28d15ca004c5bf41418282051e87f8b230606283a0a0c14114920c1c5bf4141828e05040a58179029b292c1838b80829705040a3869d02960c1c5c0828d06722df40098ae4829705040a3828d0d3a291c5258339002627c20a0c14113c20c145074147864205041ab89e082830c24497413595764fbc55c413394ea0072097c5fd18610496284812480830cd43ab8040825b29ac99641278d322b1404341258d32339a091c7b7051a) (q (ReplayFast.packedGroup 6 0x16203cc4c90675011e1a5804680e310d4576406d8e6a000a035c645181501a683d84a11e19019e0698f15093e4252032c323006a2b5430385130a3900d68078f3709be404a001c0350005017e01a83f4808b00d4263403b8bfe04ba01ac05f00ce08b401a85db0be2160401d822d03be047c74d82eb029e07ca01dc067006a17c4190922b0fda1b6402f803b010e2cac5d28ae2806b01a4033805f008a13b419092c11d36019c01d803500ce017c022832124561fbc3a9803b010e1f845718a691df2001a01dc65d00ce0c8401d404589da0c8408f922b0fce193c96e80130a1e001c0228ea90ded011608a804516be1dbc9d18065077a03ea034c0670642017c33886c304f63ac201dc03b1d51017e0338321028e4b0402f406784ba017a032c4bb0cf21fbc3a987e70f2e1e1450940619aea08f4018405f8cae2b0a02dc02f047101566b193f8809f04440d980610eba098c76a93491b9d0136027801c808f12246da4041851a2ffc1d08cec807b412c82384df1e7500d60e4811e803f0a244d8401380821334026844d06f2342408880130b7643dc15181ad003e04048f3846b06aa1aa401e85ef0646065c2858f632756191c31e8447140e07dc01a92a080270104026844d003e0de468481130222001c8f3846b0c96118439a8055007a176c2fa9165008e2bbc02f865100261be4371805b0e861d4c85890bb02560bec1858537228645d2009c9e913aa004c4f3405f835a3fbc7b2405b803e010439a84cd1a120444026844d06f2479c235810100aa00f42ed864b14aa18f4354868f008e2bbc089807b22ca4d9c23080070ce211c41d9865121a60f5c1e4805e80ab001c02a8515064614fc0d68f771fde02ec8ba4055864606b456a8aef1eee3fbc4729174809b11342904047800e13bc5bc80d11499010600f865d089a010408880548083148400f872305be3fcc0d68f6c807b044c2858f631f860a64047401f80ce016c0268089089a0134033806b00b6011c0d68041003e00f2020c52109560f4c020800280b70de428588e900b6413c03240678392013422683790a16044458393d109321b0c990864326ee228c20f853480cb0de49d483d324f5016e96e83790a1608cc1e9849302624ea2026c44d06f20d84a03804d009f501c2668133050101360d686c3257610c47f78f9b131a3fca020c2cd1f110066325808a801319b4348400792de001c00489b8802319ac36081dc8013010400c804d00220a0c0048179125e0c541758c33261e2bc2004c009128d013614480b48033002402080110032013444a8b0d1d2a0c2c188830f15a60a3417c933502762e7c0278a5b03961ea418e839f19ba2d3c3418ebe809f00240268b0d1d2a0c44569828d0bfe17a45c28b0e809b0c546d781c1184500660048007161636bc60e40098022010490e810705ba007414593650cda2a9c01f89b9000f001c00e804100222c1c038801900120dd4336828b05ba016c0268bd309fa17940378b44809b01040f2800780120064008800715a60a3458785df0bfa045c30e892915ee1f540eb87b3192e4b8457e4009800e013452d801915a600241858c93041a1e2439e876725a22c3a004c007009a296c2f683050011013600880410ace06d200cc0410ace004400c81b5000e013200cc0110082006418b807f009e0b7403282eb099e1732032c04126ca075c16e828b0cda0bfc053405b8a1e17d4046844d020a325499f404f8022010400c831700fe013c22682eb0bca0bfc1708651012d013e008804100320c5c03f80070ca22bdc4f985eb260d006600383b30032013617f83110bca00260d28b0e800f013400385e500820c541578567002217dc093832304f634645628009009e17f455d404f8ca2076480c8cbd1766084402d404d800e179402680d5157501363288041000e004402785e5062a019c7099019009a1d6c175844d0f662c1418b404f9c1e044403440098bca05ba003c00700820c541578011009e1424004404f8bca0194027831702de17f45f882071831013e2f28007062a3a540b785f90bfa308c0278bd30bca004410c87b121620ba465f40658082004403f8041002217945778cbf10121ecc1788b5280131b0403e85e501aa2f4a003c041002217ac00384fd001201340b7400987f6159c1b0807f1daa132c22a400780ca0044003800880cb17ac0b7800906d20132004c3151d2a17ac0b785fd184617e40048317009e01943d9806c809f010433585bb23021544319807903d60ba415b40098bd60c5433186bb0c462c5c67c87d50fae1f7430186010f661d94396875706be1004203800906660fb40ba80cb1962013a03fc111099a0964236875c80d33424178405b810e2cc2020c0030c3e26f2008c04100fe01a4008805b0b760a2405181ad04f63d9a044c2dd17520a2c16e8133099a2ba2008c04100fe00445228a0f13c202244f8827b263e036c5234089808227840088a4500fe01a4619872f148e0a240744041811217d47c8807f00d2016c14480ab0112039c02084cd1a12286c14c80990146038204cc0ab00fe016c19180690512010429081ad0b76022468483b1099a3e247c38edd1ef2127c3034041813201fc02d80690512039c07680a305d601044b740ed80fe01a402d828905d602642f280ab0ca2039c507929f13e1038650789f101d2) (ReplayFast.packedGroup 6 0x1c66be861680ab01c402a407f87a627fa038c0530b1a080c0068025007603d485483c9208101562c68025007601fc03880550102020c1e4905e810714c41e4905a81030f24029802520823dbc0c3832880e31634038407f80a61634101800d004a00ec4ff924b00aa42a41e9800d017a14c419481871ed616447b8407b801a02f4925849f19c5014e001807b00fa07340068267004a00ec062805300c640242dd8a7a80fb0104191407b818602bc01d845d0006009403d85bb208101ee012803b018a40fc53d809100c707c474a893c80ab26c46d98b02806b146c01a4053804a40fc1339006805302d40f880a4804b000c185803b005219b4145801d05a60b54012813303f216ec2668009243a4d94597804b1886041c44593230c2603041d18062804b000c014828b061619b416a80030502000c00e828b0cda00fc2de873500121aa48d9921d004a2cba014c53f00060c2c01d88dd192644245ff804101d6012c01484cd01020e840ae815f0272014c063807b18261a1c8044053800601042de80468053000c8848bff00960c2c64981c511ba03ac02087b7005223e42de8b9f1a061a5a014c0030616324c8848bff009601ec89d86990f6e237407581c5006200a4355828d00a619ec08280410b760fe4063803b11b2402c35b900680a70c2c06390088053000c1858c9317fe44240e2804b00f61edc46e80eb00621a5c8f9802902be3ff201dc0030d82014c01d830b00fa133c65a85bd0d2618e402a88dd19262ffc3db80eb038a012c83a803100f62b147fe4055800601f465a8055051216f401d8ad915ae01fc98f8a5280ff000c02a803b00fa0a2456c8053176e00340f88887196a16f456b85530c0e1b0426786930c7e18e486082a701fa03fc5648463041e2b3203ec03b00aa010429f405f80be01f46f0808920dd01f603f808f1bc5017e8338ddf0116419201dc00300aa014c360805f01ca0c8c4408d7d17fe0a34020804b099e0a2465a86930f7a16f431e8065089a402c1e78d0f00fa1424003926f17363ff41fb803d01a22ff41b4803a80fb000c36080ba80cb0a3407b405f80061b047ff821700be0d9c00186930cd6374481e808b011240e4549903680bf000c0298fff042e1b0429684cf051232d434985bd0c7e4a3c1ee918f016209ec15380ff158a1abc81e8ffd07260bb429590372072017c81f405580061b048a284cf0039014e00186c100a6133c9b04053a212007429f801d22120c8c6cb8e071ffd011e3d480868083000c00e82f1008e0104804804d81b2038a023c05122110106001828d008e1a341528bff00961a6434087b7003a014c02080550c9a351c03e8b9b027a4212020c00300a616dc023868d0d320a341528bff0d0201340208687003a05543db8385190e193403286af0132107464980c304ea0882029c003008e1a3414682a50d0e1a6402983851066019628484d080a7011c02985c280ab191c241922c80a7000c146868d054a2ffc02586810d0e1a642be857523e6193423f922c808f0144032805300062ffc023828d054a1edc34c85c321da19ac6a380ce80a7014c02a4065851a0a940f1857f04f601568028dbf01124002029c28d054a007407280c68083000c00e8041070a02b40d6404d891e033a024c02b07622be424a402b80061aac28585050a1a001c01486970d1e18f432a866b0a4206b402680d3238a22fc01580490a363e22024c9b10bfe3e2a015c09522ea17fc01540358a2a26b2015c4ed1fde0dc432885ed0a364fa461c402980061aac01a86930c7a18fc01480d509220a9a014c0030d5600d4349866d0a1a038439a804926c2042c08991310d6200ac0a183230051012600186ab010600d6001850d0a0a038435583550a161a9c02484870546013401a8799238a310c93580de806b000c285800707e2012428680e1090e013413d86830d4e0a8c28286ab06aa4d9414f810b0a4230b40608d7d027e0be401a404980923ef4001850d0092483c35580e106aa014c17680c10a16125c307864b07ba030c05b810f000e0fc4236914500aa029c19480358a7e00d2029c0030a1a1414024850b0f32014c00390dd092e183c90783f7281a192c35591451a020192024c0030d06143428280e10e6a1aac1aa86a7090a1244024804d17f60aac07982bb01bd038607085050a16034a070c0030d5601441b540df84f606b41c3404d81aa124453c86ab009a000c1aa82f0809b000c02680d50a0a142c0d6849106b601441e78c7d0f325034002891923d6001448d822b18f6037c48e40d589261ab46879151092e484489780d5281a036e1518252802b06b400a8237073645d206ac003225e1aac35686930c7e19ac336810d0216003412381ad0f32471409f83291a0214fc73a40d380061cd422a40d1932a25a44a0812d1331032e0ca852a818b02fc89b40bba5b64a1a014c27b005202e205ac51b136102ae7cd8acf1fdd029e14687750056088c09f402b8056071a051cf4314ae00c204cd22500f5023648d89c3231625d2030c7b7051a1a642fa850f011a4a4c8e58bab00c2041404c8447089e07b405180c510a6099c8e340a3827246fc4628f0281334edc361867d0cfe2b8480240978222382a022c3b30089023e1db831681170ee418b408987760c5a03fc3b5062d013e97d804e80fb156c0914059a32e)))) (q (q (ReplayFast.packedGroup 6 0xcc31e802d00f500ce021802b005200cc24a846d002e126c1b7837f002601b401091f30f6e4fe42fb4033807e010c01584930052004c0368021002e00ec8f980390f6e044c8a485f68043003c29f8029002e01f401080279362008e74a896c80430c8c00b80210052053c01580230762126c24a83cf0101008e009814f00460f2446c80a08047053c015801700f618f424983c100d241ca010c3230a0a00f401380c30066008c010803f879e00a2010c03d004241cc1d88068804700f42828323004e030c0198017232a0ec494380bf143a00fc101803b004500fe01e801700fa017a019c03d002e495c053846b1a1d009e01e800d0a8602ec03980a0802f00a403c803f002e0f540388029002623640078055004e00a401f8079022200cc024801700e20162013c02906fe015401f8033001e012400b801300da1aac03c8071092a148432582ab03d2009c02c8087009d016613d805d012a3d9a02ac0290d561aa401f8f9100ee0dfc02a805b17250156014836f06fe016400986a300aa1aa401d810b0912028a03bc017005201e401f83d4802f00fc00b8073886a02c200cc03b2541005e014806d00f201c4354800d0032009c03b801700e6465c7c8918f03d202147b340198032020a042c27b045e0dc2041c071000e148413d8079003700d4818401980520e8c009800f0d5601e402a86a9007e016425e801b003240ca00dc01b03b62bd4135809c80ff17f44a640338066004c4634033806600ac24a863d079e020a019c00d21c200ca000c091000101ae042800080cf3efc000405580aa0002032c29d0001010e0218000807f00fc0004025801e0092019c02909120f3c009806700a6437c06b9083001a0fe404b806511be080c01940678106231a006c00d009600a202ec2910a3a024c04d400d801e00342a58587078e31bc746805d03fa18542b1807e80bb0144924400d80020034028807b00e21aa40d6873f00ba058406d405d801e014403d80711d1a003402d81fd0e7e06b44458067015631bc35186a90c2a16bc03585ad24460d4c1558a23013e056c127400d801a014403d8071035a0444028807b001a1aac04584950f260172033c071035a1aac05a400d801a25ac028807b00e2031c746912d205a12b44b6400d80a201ec0478071035a222c0338e8d225a003c05582eb0332022400680cf14b10036182800d16020c542f48d170efd0226028807b011e01c40d6800f05d606640448e8d225a0c1405580cf12410226028807b00e2222c03386250ca64b22033c0010d561a8c35480510112156c0628185108a0a8c0339342818f014403d80711d1a44b400780ab05d606644d086530196034406780c681a30c1452e80cf862a4052065c05100f601c44b840c794ba17a4544408f801e014403d827b00e202ac020902d011e4052062c0452795030e038854e817b35f406540bb8056048205ac3e51a9d02ae4408c4e80670c8c019406781f244ca019c0f115b2181c0338fe0805f00bc013801b006602ac12284510bed023e0478dc7159101e603c8000816300ac176852508d6124a008c907062a242a001c011000502b609280028157049c00140a7821e000a052c39d000502661aa800281230eac001408f84d2000a02ec05d000502160428002811724dc00140218042000a044d1ff0005020e8c0800281034b94001407f9d9e000a03ec6cb000501ee347800280f31a2400140718d82000a02ac67f0005014e336800280a319ac001404b8b76000a022c5bd0005010e3468002807f1a2c001403d8996000a01dc2a30001007e00f8002803b00744884039801e0552005c47300160f0c022403393b6087417b402d80061334014c0510001009600186c1099a00ac39a80130f6e47cc03c85f704da076c10e912f075e092a00ec96b003a003c01289a122e2250a012c00f1286000c4b58315000201441448db3134900764b58307001e2bec4b583ff17cd003e00182dd000100367f5835c8013197c33089b08003002456880008013000c000838d0006000400e80250b7641040018001003a16ec00486a9001a070c01f921d22623e4402581fb042e0a2c33680290c260d14018800f07462a92014c003000200742dd800d0386487410b828b005a03ac08380ef0b4616940148dd323f630dc0018001007600740d685bb10823e6c7b740298006000401d801d035a16ec01f81d705160bf410680ab1edd00360018001051619b416b82d3032200ca000c00d0002442419140018006003401480010b760394804400180a600340008d7d01ca185c5b4900a805301f4006c02500a628747ff4001800201f4029858d0406009482085c31b2e00e47ff40018b1a014c012804300aa000430b8d7d088a110c225400180aa010c029858d04060034012803b00e210ec01480f5088214a42919043207a40ec292816d1ed2097c215903700023742014c58d00860154038843b00a600940148d3f09463ce481d903f09be001a014c04300aa01c42c6802500f600a481e8efb093e40fa014c0530406003412f843b007635f4194852502da06340c38007007a00a482c90551eda10ac000821e80f73c14830849f20b901c6029858d04060034012803b2152128c07a807a80ab01fc02180530b1a009402a86170182111422191eb215e40fa02ac0530b1a01c2021c04300a9) (ReplayFast.packedGroup 5 0x250a006c0790001001e0228000800b17949ab4003a1a2154c0a44001801e000469f855f11ba14fc0104001801e000401c853f06464054009800f007214fc05c826b07ba4a3c13d810324ba1b3c61d8003014a016c12882eb134603f42ed92d312d625b468889708003003c00281af000214fc0dd8c928003004c0038005000209ec115800f035e0034012831b1d823f5c6f38fab2102018c01b801d048643bc4d2894b139202e473d8ff70bfa179418682ff019239243c0400d800e001413d822b001e06bc0068011048639ec7608f0d1ef2101463a81530ac9004600781af1f55001e002800f035e00ec7d5400184f6003c0f180a525661ea418d863b00020052002c0190056336c016830b1926005c89d801f000a001c6398521003500160158cdb005a0c2c64980172276007c002800f0021005e0098cdb0616324c0e2820d11ba075c3db828d0082007c0078e9d005e18ec06292c1004623e46488583015e1ab40d3816b000a005c41a93e91216241432983da8047004c003813b0046005c41a93e9218a2492017c8dd02560004023801727d2001c01a919108c900b6015800f202a35f40168051005e156c90085ac805f003c6be88810006007c7b38cdb03ae0a3422d92471fde02547cd8661023500b6009801f001e40544408f671afa00ac66d81d7004a1ef401689a300ae0334017878d006226944a5899708b605bc27e8ef71f8214b412f860126d605c40544031801e018c2ff8fe4805f004c020844d05d600bc0308fef231a45d2017c0131346009400786251f8240640318934805b004c0079015004a007c4408f6700560a340208e9d005a0bf4095802f089a0bac04380950ade001a017ccdb1d3a075c00f81a7000a00bc6398046805f004c00b93e5120a20d4329853a805b336c74e91128057003c015401f801e007c015c53f0759007e9508065001e01046768183003e06b422981aa803f035c009800f254201946768007030604ac3db804103ae00340d880ad089a007c80a8c93041a08fc011896b12ea25b42788da28047004c18a8943128224843298305218d007e006800f061635f43b680bd001e007c01180630bfe146c7f1401f8026269400f84f10add00960078118804347ac9479014803b003c0264017803a004e014802d012e004c0128020802700a4016814f0056124c1b78017006601ec02984952052008400980b7018235f404f933d0066053c00b807b00a635f446e8020802700bc0a78017006601ec31f8053002600843cc8d00805f00b40a7802b09260dbc00b803300f6014c24a9029002601b4010807501d600c43cc845b027e2204017402d802e)) (q (ReplayFast.packedGroup 4 0x3a346f48da100fe02e429880b2800b00a4009801b003e12ac006800500123702002c029000e007c00184ab001a0044256800f001645f42ff8023000a24f2008c00f002e00546d78010802700a400380030a5a007c255800d001e4dec191830b002600640058975002a27242f2806f203202344cb80611269006e00781af001e008429f8699051a000400e801b055500860148007003e12ac006800f0206000c296873f1b42002c2988975129627242f28cf8801700a4007801f095600340318dab1afa1ef42ff8db08013003c4ba83151295000e014800f003e12ac006800100060c8c29f8009026e009c0c9801b1b1635ec06e84a1001637841e28dde801300a400780030646007c2558001001a14fc6f28027093a0f246f040038052007c2558001001a1a64033801b19b6075c00e80030012361c24f80231361000e0148007095600344b68975000625ca004c00f001200844a58cbf04161cb44054021800e003c2ff8daf0d7219644a4401f8042007a011c00f1b5e2512010c0430001007e00f8de3167a372200fc029001a007c007828d00724f346d68d910566372418d807f1bfd007e0078029001a2b646e4831b0bfe37fa003c0070051003600680988027004c175401b802601aa00cc0131345005e009896a802b004c4d240118026) (q (ReplayFast.packedGroup 1 0x14003800f12e645f474a40058cbe17fc2f28d2f0faa1f5c3d98769040a4342001c0290026000c296800f003e12ac006800503d600e410191cd0a7e) (ReplayFast.packedGroup 0 0xa4001804b0001000e003800313921794007894b12ea2da40b740038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33922 : (runProg 6 (evenMask 217) (s33922,get4 s33922 0) p33922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h104 h107 h109 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33922 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R (R Z7689 u24 24) u28 28),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z4973,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1945 u40 40),(R (R Z5790 u107 107) u109 109),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6881 u52 52) u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z269,Z4246,(R Z7796 u52 52),Z269⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5247,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2164,Z6076,Z2164,Z2164⟩,⟨Z3105,Z7016,Z3105,Z3105⟩⟩,⟨⟨(R Z462 u12 12),(R Z4714 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1509 62),Z5467,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),Z6448,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,(R Z7253 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R (R Z5630 u96 96) u109 109),Z1754,Z1754⟩,⟨Z2605,(R Z6744 u68 68),Z2605,Z2605⟩,⟨Z3677,Z7470,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3991 u12 12) u76 76),(R Z7715 u24 24),(R u65 Z26 65)⟩,⟨Z1070,Z5002,Z1070,Z1070⟩,⟨Z1969,(R Z5826 u109 109),Z1969,Z1969⟩,⟨(R (R u56 (R (R (R Z2903 u24 24) u40 40) u52 52) 56) u64 64),Z6900,(R (R u56 (R (R (R Z2903 u24 24) u40 40) u52 52) 56) u64 64),(R (R u56 (R (R (R Z2903 u24 24) u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4391 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 Z1322 90),Z5270,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2198,(R Z6192 u24 24),Z2198,Z2198⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7062,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4769 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1600 u96 96),(R (R Z5512 u96 96) u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6524 u24 24),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3471,Z7300,Z3471,Z3471⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4861 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1791,Z5670,Z1791,Z1791⟩,⟨Z2652,(R Z6784 u68 68),Z2652,Z2652⟩,⟨Z3742,(R (R Z7520 u24 24) u52 52),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4022 u12 12) u76 76),(R (R Z7739 u28 28) u52 52),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z5025 u107 107) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z5950,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z6929,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4471,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨Z2263,Z6272,Z2263,Z2263⟩,⟨(R u126 Z3302 126),(R Z7143 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4802 u12 12) u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1675 1),(R Z5560 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u104 Z2488 104),Z6617,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3534,Z7369,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4883 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1845 104),(R Z5713 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6830 u24 24) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3787,(R (R Z7586 u24 24) u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4091 u109 109),(R Z7767 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5218 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z6016 u68 68),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6978,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4607 u107 107) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1447,(R Z5433 u96 96),Z1447,Z1447⟩,⟨Z2313,Z6356,Z2313,Z2313⟩,⟨Z3352,(R Z7204 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z689,(R (R Z4821 u12 12) u76 76),Z689,Z689⟩,⟨Z1720,(R (R Z5608 u96 96) u107 107),Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R Z6712 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R Z7436 u24 24),Z3618,Z3618⟩⟩,⟨⟨(R u90 Z907 90),(R Z4929 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1879,(R Z5754 u107 107),Z1879,Z1879⟩,⟨(R u62 Z2780 62),(R Z6849 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,(R Z7630 u52 52),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R (R (R Z7695 u24 24) u28 28) u52 52),(R u1 Z13 1)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z4980 u96 96),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u104 Z1951 104),(R Z5796 u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2838,Z6886,Z2838,Z2838⟩⟩,⟨⟨Z291,(R Z4319 u96 96),Z7812,Z291⟩,⟨(R Z1256 u26 26),Z5251,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2171,Z6104,Z2171,Z2171⟩,⟨Z3115,(R Z7025 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z473,(R (R Z4737 u12 12) u76 76),Z473,Z473⟩,⟨(R u62 Z1520 62),(R Z5481 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2390 126),Z6468,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,Z7261,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R Z5641 u96 96),Z1758,Z1758⟩,⟨(R Z2611 u122 122),(R (R Z6754 u28 28) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3712,(R Z7486 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3996 u12 12) u76 76),(R (R Z7721 u24 24) u52 52),(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),Z5007,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),Z6909,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4407 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5275,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2210,Z6208,Z2210,Z2210⟩,⟨(R u126 Z3201 126),Z7073,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4773 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5516 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6533 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3505,(R Z7322 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z799,(R (R Z4866 u12 12) u76 76),Z799,Z799⟩,⟨(R Z1813 u107 107),(R Z5675 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2659,(R (R Z6808 u28 28) u68 68),Z2659,Z2659⟩,⟨Z3760,Z7536,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4030 u12 12) u76 76),(R Z7744 u28 28),(R u65 Z68 65)⟩,⟨Z1121,(R (R Z5032 u109 109) u117 117),Z1121,Z1121⟩,⟨(R u104 Z2058 104),(R Z5968 u68 68),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2962 121),Z6938,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4523 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1377,(R Z5308 u117 117),Z1377,Z1377⟩,⟨Z2279,Z6296,Z2279,Z2279⟩,⟨Z3319,Z7154,Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4807 u12 12) u76 76),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5577 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2497 104),Z6640,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3589,Z7380,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4889 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1850 104),(R Z5719 u107 107),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6835 u24 24) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3805,(R Z7590 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z194,Z4199,Z7773,Z194⟩,⟨(R u71 Z1165 71),Z5228,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z6028 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z6983 u24 24),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4624 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,(R Z5437 u96 96),Z1464,Z1464⟩,⟨(R Z2320 u61 61),Z6376,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3372,Z7219,Z3372,Z3372⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4827 u12 12) u76 76) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,(R Z5612 u96 96),Z1729,Z1729⟩,⟨Z2579,(R (R Z6720 u24 24) u68 68),Z2579,Z2579⟩,⟨Z3633,(R Z7444 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z913 u84 84),(R Z4933 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R Z5759 u107 107),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6855 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3860,(R Z7634 u24 24),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R Z7701 u24 24),(R u1 Z17 1)⟩,⟨Z1032,(R Z4984 u96 96),Z1032,Z1032⟩,⟨Z1956,(R (R Z5807 u107 107) u117 117),Z1956,Z1956⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6890 u24 24),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z295,(R Z4335 u107 107),(R Z7821 u52 52),Z295⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5260 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨(R Z3119 u122 122),Z7037,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4741 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1557 63),(R Z5486 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3441,Z7269,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z5655 u109 109),Z1762,Z1762⟩,⟨Z2632,(R Z6760 u68 68),Z2632,Z2632⟩,⟨Z3729,Z7503,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4003 u12 12) u76 76),(R (R Z7730 u24 24) u52 52),(R u65 Z34 65)⟩,⟨(R Z1098 u24 24),Z5014,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u7 Z1997 7),(R Z5853 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4427 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,(R (R Z5281 u107 107) u117 117),Z1355,Z1355⟩,⟨Z2245,Z6236,Z2245,Z2245⟩,⟨(R u63 Z3228 63),Z7079,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z620,(R (R Z4777 u12 12) u76 76),Z620,Z620⟩,⟨(R (R Z1630 u24 24) u64 64),Z5535,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2461,Z6580,Z2461,Z2461⟩,⟨Z3517,Z7334,Z3517,Z3517⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4871 u12 12) u76 76) u107 107),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1817 u107 107),(R Z5685 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2663,(R Z6817 u68 68),Z2663,Z2663⟩,⟨Z3775,(R Z7562 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7751 u28 28),(R Z87 u68 68)⟩,⟨(R Z1127 u94 94),(R Z5047 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2071 104),(R Z5984 u68 68),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4539 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R Z5422 u107 107),Z1388,Z1388⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6312 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3323,Z7173,Z3323,Z3323⟩⟩,⟨⟨Z661,(R (R (R Z4813 u12 12) u76 76) u96 96),Z661,Z661⟩,⟨(R u65 Z1700 65),(R Z5591 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6661,Z2507,Z2507⟩,⟨Z3609,Z7404,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4896 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1858,(R Z5727 u109 109),Z1858,Z1858⟩,⟨(R Z2740 u61 61),(R (R Z6839 u28 28) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3823,(R (R Z7595 u28 28) u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4218 u107 107),Z7779,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5236 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6044,Z2136,Z2136⟩,⟨Z3071,(R Z6988 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4636 u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R Z5446 u109 109),Z1485,Z1485⟩,⟨(R u62 Z2354 62),Z6404,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,(R Z7241 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,(R (R Z5618 u96 96) u107 107),Z1741,Z1741⟩,⟨(R Z2586 u52 52),(R (R Z6729 u52 52) u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3647,(R Z7452 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z926 20),(R Z4958 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1919 u109 109),(R (R Z5764 u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2815 126),(R Z6862 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3864,Z7654,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3982 u12 12) u76 76),(R Z7705 u24 24),(R u65 Z21 65)⟩,⟨Z1049,Z4991,Z1049,Z1049⟩,⟨(R u104 Z1962 104),(R (R Z5819 u109 109) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6895,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4371 u96 96),(R Z7832 u52 52),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),(R Z5264 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2187 u122 122),Z6176,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7056,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4745 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1566 63),(R Z5495 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2409 63),(R Z6500 u24 24),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3451,Z7294,Z3451,Z3451⟩⟩,⟨⟨Z758,(R (R (R Z4855 u12 12) u76 76) u117 117),Z758,Z758⟩,⟨Z1770,(R Z5664 u109 109),Z1770,Z1770⟩,⟨Z2643,(R (R Z6769 u28 28) u68 68),Z2643,Z2643⟩,⟨Z3737,(R Z7514 u24 24),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7734 u28 28),(R u1 Z38 1)⟩,⟨Z1105,Z5019,Z1105,Z1105⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5886,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2954 121),Z6924,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4443 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1368,(R Z5287 u109 109),Z1368,Z1368⟩,⟨Z2253,(R Z6252 u24 24),Z2253,Z2253⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7112,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4782 u12 12) u76 76),Z628,Z628⟩,⟨(R u1 Z1663 1),Z5544,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6596 u52 52),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3527,(R Z7353 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R Z5703 u117 117),Z1827,Z1827⟩,⟨Z2695,(R Z6825 u68 68),Z2695,Z2695⟩,⟨Z3782,(R (R Z7578 u24 24) u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R Z7763 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z5212,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5996 u68 68),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u57 Z3020 57),Z6973,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4594 u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1392,Z5426,Z1392,Z1392⟩,⟨(R Z2294 u76 76),Z6328,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3335,Z7195,Z3335,Z3335⟩⟩,⟨⟨Z679,(R (R (R Z4817 u12 12) u76 76) u107 107),Z679,Z679⟩,⟨Z1706,(R Z5601 u96 96),Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R Z6701 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z7416,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z877 20),(R Z4924 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1873,Z5736,Z1873,Z1873⟩,⟨(R Z2745 u61 61),(R (R Z6845 u28 28) u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3829,Z7609,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,Z7791,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5240 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2160,(R Z6057 u24 24),Z2160,Z2160⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7003,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4658 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u94 94),Z5457,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2362 62),Z6420,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z7247 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,(R (R Z5625 u96 96) u109 109),Z1749,Z1749⟩,⟨Z2596,(R (R Z6737 u24 24) u68 68),Z2596,Z2596⟩,⟨Z3663,(R Z7459 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z958,Z4967,Z958,Z958⟩,⟨(R (R Z1923 u109 109) u117 117),Z5772,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2825,(R Z6870 u68 68),Z2825,Z2825⟩,⟨Z3874,Z7659,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R (R Z7690 u24 24) u28 28),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),Z4974,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1948 u40 40),(R (R Z5791 u107 107) u109 109),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6883 u52 52) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z270,Z4248,Z7800,Z270⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5248,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2166,Z6080,Z2166,Z2166⟩,⟨Z3106,Z7018,Z3106,Z3106⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4716 u117 117),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u62 Z1510 62),(R Z5474 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2370,(R Z6452 u24 24),Z2370,Z2370⟩,⟨Z3415,(R (R Z7255 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4842 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R (R Z5634 u96 96) u117 117),Z1755,Z1755⟩,⟨(R Z2607 u122 122),(R Z6745 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3707,(R Z7472 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3992 u12 12) u76 76),(R (R Z7716 u24 24) u52 52),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),(R Z5003 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,(R (R Z5828 u109 109) u117 117),Z1975,Z1975⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u40 40) u52 52) 56) u64 64),Z6901,(R (R u56 (R (R (R Z2904 u24 24) u40 40) u52 52) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4392 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1328 90),Z5271,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2204,(R Z6196 u28 28),Z2204,Z2204⟩,⟨(R u126 Z3195 126),Z7064,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4770 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5513 u96 96) u109 109),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z6525 u24 24) u52 52),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3472,Z7303,Z3472,Z3472⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4862 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1794,(R (R Z5672 u107 107) u109 109),Z1794,Z1794⟩,⟨Z2655,(R Z6786 u68 68),Z2655,Z2655⟩,⟨Z3756,(R Z7522 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4023 u12 12) u76 76),(R Z7740 u28 28),(R u1 Z44 1)⟩,⟨Z1114,(R Z5029 u109 109),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5956 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z6931,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4475,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1374,(R Z5299 u117 117),Z1374,Z1374⟩,⟨(R Z2264 u12 12),Z6284,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7145,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4803 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1677 1),(R Z5561 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u104 Z2489 104),Z6620,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3559,Z7370,Z3559,Z3559⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4884 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,Z5715,Z1846,Z1846⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6831 u24 24) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3789,(R Z7587 u24 24),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4099,(R (R Z7768 u28 28) u52 52),(R u20 Z157 20)⟩,⟨(R u71 Z1158 71),(R Z5222 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z6020 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6979,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4614 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1450,(R (R Z5434 u96 96) u107 107),Z1450,Z1450⟩,⟨(R Z2316 u61 61),(R Z6360 u24 24),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3353,Z7207,Z3353,Z3353⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4822 u12 12) u76 76) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1723,(R (R Z5609 u96 96) u109 109),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z6713 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7437 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R u90 Z908 90),Z4930,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1885,(R Z5755 u107 107),Z1885,Z1885⟩,⟨(R u62 Z2781 62),(R Z6852 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,Z7631,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R (R Z7696 u24 24) u28 28),(R u1 Z14 1)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z4981 u96 96),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u104 Z1952 104),(R Z5797 u107 107),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z2839 63),Z6887,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z292,(R Z4320 u96 96),(R Z7813 u52 52),Z292⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5252,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2173,Z6112,Z2173,Z2173⟩,⟨Z3116,Z7026,Z3116,Z3116⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1553,(R Z5482 u109 109),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,Z7262,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4847 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,(R (R Z5643 u96 96) u117 117),Z1759,Z1759⟩,⟨(R Z2612 u122 122),(R Z6755 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3713,(R Z7488 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3998 u12 12) u76 76) u96 96),(R Z7727 u24 24),(R u65 Z31 65)⟩,⟨Z1076,(R Z5008 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5843 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4408 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5277 u107 107) u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨(R u126 Z3202 126),Z7074,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,(R (R Z4774 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1605 u127 127),(R (R Z5517 u96 96) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6568 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3509,Z7323,Z3509,Z3509⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R (R Z4868 u12 12) u76 76) u107 107) u109 109),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1814,(R (R Z5676 u107 107) u117 117),Z1814,Z1814⟩,⟨Z2660,(R Z6809 u68 68),Z2660,Z2660⟩,⟨Z3762,(R Z7537 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4031 u12 12) u76 76),(R Z7745 u28 28),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R Z5034 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2061 104),(R Z5972 u68 68),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2963 121),Z6939,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4524 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,Z5419,Z1378,Z1378⟩,⟨Z2280,Z6300,Z2280,Z2280⟩,⟨Z3320,Z7155,Z3320,Z3320⟩⟩,⟨⟨Z654,(R (R Z4808 u12 12) u76 76),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5587 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2498 104),Z6644,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3591,Z7384,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1852,(R Z5723 u107 107),Z1852,Z1852⟩,⟨Z2729,(R (R Z6836 u24 24) u68 68),Z2729,Z2729⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4203 u96 96),(R Z7774 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5230,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6032,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),(R Z6984 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4627 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R Z5438 u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2321 u61 61),Z6380,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,(R Z7225 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4828 u12 12) u76 76) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1732,(R (R Z5613 u96 96) u117 117),Z1732,Z1732⟩,⟨(R Z2581 u52 52),(R (R Z6721 u28 28) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3642,(R Z7446 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z917,Z4952,Z917,Z917⟩,⟨Z1895,(R Z5761 u109 109),Z1895,Z1895⟩,⟨(R u62 Z2789 62),(R Z6857 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3861,(R Z7639 u24 24),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3895 u12 12) u76 76),(R Z7702 u24 24),(R u1 Z18 1)⟩,⟨Z1044,(R Z4985 u96 96),Z1044,Z1044⟩,⟨Z1957,(R (R Z5812 u107 107) u117 117),Z1957,Z1957⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6892,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,(R Z4339 u109 109),Z7827,Z296⟩,⟨(R u121 Z1274 121),Z5261,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u122 122),Z6160,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3120 u122 122),Z7045,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1558,Z5488,Z1558,Z1558⟩,⟨Z2402,(R (R Z6493 u24 24) u28 28),Z2402,Z2402⟩,⟨Z3443,Z7275,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4852 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z5656,Z1763,Z1763⟩,⟨(R Z2634 u52 52),(R Z6761 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3732,Z7511,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4004 u12 12) u76 76),(R Z7731 u24 24),Z35⟩,⟨(R Z1100 u24 24),Z5015,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5858 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2946 57),(R Z6921 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4431 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z5283 u107 107),Z1358,Z1358⟩,⟨Z2247,Z6240,Z2247,Z2247⟩,⟨(R u63 Z3229 63),(R Z7097 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z621,(R (R Z4778 u12 12) u76 76),Z621,Z621⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5537,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6588,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3519,Z7337,Z3519,Z3519⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1818,(R Z5689 u117 117),Z1818,Z1818⟩,⟨Z2664,(R (R Z6819 u28 28) u68 68),Z2664,Z2664⟩,⟨Z3776,(R Z7566 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4042 u12 12) u76 76),(R (R Z7752 u28 28) u52 52),Z88⟩,⟨(R Z1128 u94 94),Z5208,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2074 104),(R (R Z5985 u24 24) u68 68),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6963,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4554 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1389,(R Z5423 u109 109),Z1389,Z1389⟩,⟨(R (R Z2291 u76 76) u107 107),Z6316,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3325,Z7176,Z3325,Z3325⟩⟩,⟨⟨Z663,(R (R Z4814 u12 12) u76 76),Z663,Z663⟩,⟨(R u65 Z1701 65),(R (R Z5594 u96 96) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6664,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7409 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1861 104),(R (R Z5728 u109 109) u117 117),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2741 u61 61),(R (R Z6840 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3826,(R Z7596 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4219 u107 107),(R Z7780 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5237 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6990 u24 24) u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4642 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,Z5448,Z1487,Z1487⟩,⟨(R u62 Z2356 62),(R Z6408 u24 24),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,(R Z7244 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R (R Z5619 u96 96) u107 107),Z1743,Z1743⟩,⟨Z2589,(R Z6731 u68 68),Z2589,Z2589⟩,⟨Z3651,Z7454,Z3651,Z3651⟩⟩,⟨⟨Z943,Z4959,Z943,Z943⟩,⟨(R Z1920 u117 117),(R Z5766 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),(R Z6865 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,Z7656,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3983 u12 12) u76 76),(R Z7708 u24 24),(R u65 Z22 65)⟩,⟨Z1051,Z4992,Z1051,Z1051⟩,⟨(R u104 Z1963 104),(R Z5821 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),Z6897,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4379,(R Z7849 u52 52),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),Z5266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u122 122),Z6180,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3191 62),Z7059,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4746 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1574,(R Z5509 u96 96),Z1574,Z1574⟩,⟨(R u63 Z2413 63),(R Z6504 u24 24),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3456,Z7295,Z3456,Z3456⟩⟩,⟨⟨Z768,(R (R Z4857 u12 12) u76 76),Z768,Z768⟩,⟨Z1773,Z5665,Z1773,Z1773⟩,⟨Z2645,(R Z6773 u68 68),Z2645,Z2645⟩,⟨Z3738,(R Z7515 u24 24),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7735 u28 28),(R u1 Z39 1)⟩,⟨Z1106,(R (R Z5021 u107 107) u109 109),Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z5898,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6925,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4447 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,(R (R Z5288 u109 109) u117 117),Z1369,Z1369⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7121 u24 24),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z631,(R (R Z4799 u12 12) u76 76),Z631,Z631⟩,⟨(R u1 Z1666 1),(R Z5547 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2482 104),Z6597,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3528,(R Z7354 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,(R Z5709 u109 109),Z1833,Z1833⟩,⟨Z2700,(R (R Z6827 u52 52) u68 68),Z2700,Z2700⟩,⟨Z3783,(R Z7581 u24 24),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4071 u96 96),(R (R Z7764 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5214 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z6000 u68 68),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u57 Z3021 57),Z6974,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z4595 u107 107),Z387,Z387⟩,⟨Z1393,(R Z5427 u117 117),Z1393,Z1393⟩,⟨Z2297,Z6340,Z2297,Z2297⟩,⟨Z3337,Z7198,Z3337,Z3337⟩⟩,⟨⟨Z680,(R (R (R Z4818 u12 12) u76 76) u109 109),Z680,Z680⟩,⟨Z1712,(R Z5602 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z6704 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z7421 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u90 Z895 90),Z4925,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1874,(R Z5739 u117 117),Z1874,Z1874⟩,⟨Z2772,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2772,Z2772⟩,⟨Z3830,Z7615,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,Z4231,(R Z7792 u52 52),Z247⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5241 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2161,(R Z6060 u24 24),Z2161,Z2161⟩,⟨Z3102,(R Z7007 u52 52),Z3102,Z3102⟩⟩,⟨⟨Z436,(R Z4659 u117 117),Z436,Z436⟩,⟨(R Z1497 u94 94),(R Z5464 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2364 62),Z6424,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,(R Z7248 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4838 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R (R Z5626 u96 96) u109 109),Z1750,Z1750⟩,⟨Z2598,(R Z6739 u68 68),Z2598,Z2598⟩,⟨Z3666,Z7461,Z3666,Z3666⟩⟩,⟨⟨Z961,Z4968,Z961,Z961⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u56 Z2826 56),(R (R Z6872 u52 52) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3875,(R Z7665 u52 52),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R (R Z7693 u24 24) u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z973 20),(R Z4975 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1949,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1949,Z1949⟩,⟨(R u63 Z2836 63),Z6884,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z287,Z4315,(R Z7801 u52 52),Z287⟩,⟨Z1235,(R Z5249 u107 107),Z1235,Z1235⟩,⟨Z2167,Z6092,Z2167,Z2167⟩,⟨Z3107,Z7023,Z3107,Z3107⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4734 u12 12) u76 76),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u62 Z1515 62),(R Z5475 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),(R Z6456 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,(R Z7256 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4843 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,(R Z5636 u96 96),Z1756,Z1756⟩,⟨(R Z2608 u122 122),(R (R Z6746 u52 52) u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3708,Z7483,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3994 u12 12) u76 76),(R Z7717 u24 24),(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),(R Z5004 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,(R Z5830 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2933 57),Z6905,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4402,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5272,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2207,Z6200,Z2207,Z2207⟩,⟨(R u126 Z3197 126),Z7065,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4771 u12 12) u76 76) u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5514 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z6528 u24 24) u52 52),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3501,(R Z7309 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4863 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1797,(R Z5673 u107 107),Z1797,Z1797⟩,⟨Z2657,(R Z6789 u68 68),Z2657,Z2657⟩,⟨Z3758,(R (R Z7529 u28 28) u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4026 u12 12) u76 76),(R Z7741 u28 28),(R u65 Z66 65)⟩,⟨Z1115,(R Z5030 u109 109),Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R Z5960 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6934,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4486,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨(R Z2267 u12 12),(R Z6288 u52 52),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3317,Z7148,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1678 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u104 Z2491 104),Z6628,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3572,Z7371,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R (R Z5717 u107 107) u109 109),Z1847,Z1847⟩,⟨(R Z2716 u84 84),(R (R Z6832 u24 24) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3801,(R Z7588 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4107 u117 117),Z7769,(R u20 Z160 20)⟩,⟨(R u71 Z1161 71),Z5224,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R (R Z6021 u52 52) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6981,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4622 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1455,(R (R Z5435 u96 96) u109 109),Z1455,Z1455⟩,⟨(R Z2318 u61 61),Z6368,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3355,(R Z7216 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4824 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1724,(R Z5610 u96 96),Z1724,Z1724⟩,⟨(R Z2556 u117 117),(R Z6715 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3620,(R Z7441 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z909,Z4931,Z909,Z909⟩,⟨Z1888,(R Z5756 u107 107),Z1888,Z1888⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6853 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3858,(R Z7632 u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R Z7698 u24 24),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z4982 u96 96) u107 107),Z1023,Z1023⟩,⟨(R u104 Z1953 104),(R (R Z5798 u107 107) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2840 63),Z6888,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z293,Z4322,(R Z7815 u52 52),Z293⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5254 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2175,Z6120,Z2175,Z2175⟩,⟨Z3117,(R Z7032 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4739 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1554,(R Z5483 u109 109),Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z6484,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R Z7263 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4849 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R (R Z5648 u96 96) u117 117),Z1760,Z1760⟩,⟨Z2613,(R Z6756 u68 68),Z2613,Z2613⟩,⟨Z3716,Z7489,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3999 u12 12) u76 76) u96 96),(R (R Z7728 u24 24) u52 52),(R u65 Z32 65)⟩,⟨Z1081,Z5010,Z1081,Z1081⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6913,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4416,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5278 u107 107),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2243,Z6224,Z2243,Z2243⟩,⟨(R u126 Z3207 126),Z7075,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z606,(R (R (R Z4775 u12 12) u76 76) u107 107),Z606,Z606⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5528 u117 117),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨Z2454,Z6572,Z2454,Z2454⟩,⟨Z3510,Z7329,Z3510,Z3510⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1815 u107 107),(R Z5680 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2661,(R Z6814 u68 68),Z2661,Z2661⟩,⟨Z3763,Z7549,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R Z7746 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),Z5037,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2067 104),(R Z5976 u68 68),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6940,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z4527,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,Z5420,Z1384,Z1384⟩,⟨Z2282,Z6304,Z2282,Z2282⟩,⟨Z3321,Z7160,Z3321,Z3321⟩⟩,⟨⟨Z656,(R (R (R Z4809 u12 12) u76 76) u117 117),Z656,Z656⟩,⟨(R u65 Z1695 65),(R Z5588 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2500 104),(R Z6648 u52 52),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3594,Z7396,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4892 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1855 104),(R Z5725 u109 109),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2735,(R (R (R Z6837 u24 24) u52 52) u68 68),Z2735,Z2735⟩,⟨Z3808,(R Z7593 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4207,Z7775,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5231 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6036,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z6985 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4630 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),(R (R Z5439 u96 96) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2348,Z6392,Z2348,Z2348⟩,⟨Z3375,(R Z7227 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z705,(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),Z705,Z705⟩,⟨Z1734,(R Z5615 u96 96),Z1734,Z1734⟩,⟨(R Z2582 u52 52),(R Z6724 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3644,(R Z7450 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z919 20),(R Z4953 u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1897,(R Z5762 u109 109),Z1897,Z1897⟩,⟨(R u62 Z2790 62),(R Z6859 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3862,(R (R Z7641 u24 24) u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3974 u12 12) u76 76),(R (R Z7703 u24 24) u52 52),(R u65 Z19 65)⟩,⟨Z1046,(R Z4986 u96 96),Z1046,Z1046⟩,⟨Z1960,(R Z5817 u109 109),Z1960,Z1960⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6893,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z297,(R Z4340 u109 109),(R Z7828 u52 52),Z297⟩,⟨(R u121 Z1276 121),Z5262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u122 122),Z6168,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3121 u122 122),Z7050,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4743 u12 12) u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1560 63),(R Z5490 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2404 63),(R (R Z6496 u24 24) u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3445,(R Z7276 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4853 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,Z5657,Z1764,Z1764⟩,⟨(R Z2635 u52 52),(R (R Z6762 u52 52) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,(R (R Z7512 u24 24) u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4006 u12 12) u76 76),(R (R Z7732 u24 24) u52 52),(R u1 Z36 1)⟩,⟨(R Z1102 u24 24),Z5016,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5864 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2947 57),(R Z6922 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4435 u96 96) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1361,(R Z5285 u109 109),Z1361,Z1361⟩,⟨Z2248,Z6244,Z2248,Z2248⟩,⟨(R u63 Z3230 63),Z7100,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z623,(R (R Z4779 u12 12) u76 76),Z623,Z623⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),(R Z5538 u117 117),(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,⟨(R Z2477 u64 64),Z6592,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3521,(R (R Z7343 u24 24) u28 28),Z3521,Z3521⟩⟩,⟨⟨Z811,(R (R (R Z4874 u12 12) u76 76) u107 107),Z811,Z811⟩,⟨Z1820,(R Z5694 u117 117),Z1820,Z1820⟩,⟨Z2665,(R Z6821 u68 68),Z2665,Z2665⟩,⟨Z3778,(R Z7568 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4043 u12 12) u76 76),(R Z7756 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5209 u96 96),Z1129,Z1129⟩,⟨(R (R u104 Z2077 104) u120 120),(R (R Z5988 u24 24) u68 68),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3018,Z6967,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),(R Z4575 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z5424,Z1390,Z1390⟩,⟨(R (R Z2292 u76 76) u107 107),Z6320,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3326,(R Z7192 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z667,(R (R Z4815 u12 12) u76 76),Z667,Z667⟩,⟨(R u65 Z1703 65),(R Z5598 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6672,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R Z7412 u24 24),Z3611,Z3611⟩⟩,⟨⟨Z859,Z4922,Z859,Z859⟩,⟨(R Z1868 u68 68),(R Z5730 u109 109),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2743 u61 61),(R (R Z6841 u28 28) u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3827,Z7602,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4221 u109 109),Z7783,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5238 u96 96) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z6052,Z2157,Z2157⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6992 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,Z5454,Z1490,Z1490⟩,⟨(R u62 Z2358 62),(R Z6412 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,(R Z7245 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R (R (R Z5621 u96 96) u107 107) u117 117),Z1744,Z1744⟩,⟨Z2590,(R Z6732 u68 68),Z2590,Z2590⟩,⟨Z3656,Z7457,Z3656,Z3656⟩⟩,⟨⟨Z954,(R Z4962 u117 117),Z954,Z954⟩,⟨(R (R Z1921 u109 109) u117 117),Z5768,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),(R Z6866 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,Z7657,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3984 u12 12) u76 76),(R Z7709 u24 24),(R u65 Z23 65)⟩,⟨Z1054,(R Z4994 u109 109),Z1054,Z1054⟩,⟨(R u104 Z1965 104),(R Z5823 u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),Z6898,(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4387 u107 107),(R Z7851 u52 52),(R u7 Z305 7)⟩,⟨(R u90 Z1316 90),(R Z5268 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2194,Z6184,Z2194,Z2194⟩,⟨(R u62 Z3192 62),Z7060,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1590,(R Z5510 u96 96),Z1590,Z1590⟩,⟨(R u63 Z2418 63),(R Z6508 u24 24),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3469,Z7298,Z3469,Z3469⟩⟩,⟨⟨Z774,(R (R (R Z4859 u12 12) u76 76) u107 107),Z774,Z774⟩,⟨Z1787,Z5666,Z1787,Z1787⟩,⟨Z2646,(R (R Z6782 u24 24) u68 68),Z2646,Z2646⟩,⟨Z3739,(R Z7516 u24 24),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7737 u28 28),(R u1 Z40 1)⟩,⟨Z1108,(R Z5022 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5918,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6926,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4455 u96 96) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,(R Z5290 u109 109),Z1370,Z1370⟩,⟨Z2256,Z6264,Z2256,Z2256⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7124 u24 24),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z646,(R (R (R Z4800 u12 12) u76 76) u96 96),Z646,Z646⟩,⟨(R u1 Z1672 1),(R (R Z5551 u107 107) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2485 104),Z6600,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3530,(R Z7356 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5710,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2706,(R Z6828 u68 68),Z2706,Z2706⟩,⟨Z3784,(R Z7582 u24 24),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4086 u107 107),(R Z7765 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z5215,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6004 u68 68),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u57 Z3022 57),Z6975,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4598 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1424 90),(R Z5431 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2304,Z6348,Z2304,Z2304⟩,⟨Z3341,(R Z7200 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z683,(R (R Z4819 u12 12) u76 76),Z683,Z683⟩,⟨Z1713,(R (R Z5604 u96 96) u117 117),Z1713,Z1713⟩,⟨(R u121 Z2541 121),Z6705,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7427,Z3616,Z3616⟩⟩,⟨⟨Z897,Z4926,Z897,Z897⟩,⟨Z1876,(R Z5748 u117 117),Z1876,Z1876⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6847 u28 28) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3832,(R Z7616 u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z267,(R Z4239 u117 117),Z7793,Z267⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5242 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2162,Z6068,Z2162,Z2162⟩,⟨Z3103,Z7008,Z3103,Z3103⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨(R Z1498 u94 94),(R Z5465 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2365 62),Z6428,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R Z7249 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4839 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,(R (R Z5627 u96 96) u109 109),Z1752,Z1752⟩,⟨Z2599,(R Z6740 u68 68),Z2599,Z2599⟩,⟨Z3671,Z7464,Z3671,Z3671⟩⟩,⟨⟨(R Z964 u84 84),Z4969,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R Z5779 u117 117),Z1931,Z1931⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6879 u52 52) u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3876,(R Z7671 u52 52),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R (R Z7694 u24 24) u28 28),(R u1 Z12 1)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z4979 u96 96),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R Z1950 u40 40),(R (R Z5794 u107 107) u109 109),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2837,Z6885,Z2837,Z2837⟩⟩,⟨⟨Z288,Z4316,(R Z7806 u52 52),Z288⟩,⟨(R u57 Z1248 57),(R Z5250 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2169,Z6100,Z2169,Z2169⟩,⟨Z3114,Z7024,Z3114,Z3114⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4736 u12 12) u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1516 62),(R (R Z5477 u107 107) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2388 126),Z6460,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,Z7258,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4844 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R (R Z5639 u96 96) u117 117),Z1757,Z1757⟩,⟨(R Z2610 u122 122),(R (R Z6753 u24 24) u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3710,(R Z7484 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3995 u12 12) u76 76),(R Z7719 u24 24),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),Z5005,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),(R Z6906 u24 24),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4405 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5273 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2209,Z6204,Z2209,Z2209⟩,⟨(R u126 Z3198 126),Z7070,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4772 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5515 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6532 u24 24),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3503,Z7320,Z3503,Z3503⟩⟩,⟨⟨Z788,(R (R (R Z4864 u12 12) u76 76) u117 117),Z788,Z788⟩,⟨Z1803,(R Z5674 u107 107),Z1803,Z1803⟩,⟨Z2658,(R (R Z6791 u52 52) u68 68),Z2658,Z2658⟩,⟨Z3759,Z7535,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4028 u12 12) u76 76),(R Z7742 u28 28),(R u65 Z67 65)⟩,⟨Z1118,(R Z5031 u109 109),Z1118,Z1118⟩,⟨(R u104 Z2057 104),(R Z5964 u68 68),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2961 121),Z6937,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4518 u107 107),Z334,Z334⟩,⟨Z1376,(R Z5303 u117 117),Z1376,Z1376⟩,⟨(R Z2268 u12 12),Z6292,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3318,Z7149,Z3318,Z3318⟩⟩,⟨⟨Z652,(R (R (R Z4805 u12 12) u76 76) u109 109),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5568 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2495 104),Z6632,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3575,Z7379,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4887 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1849 104),(R Z5718 u107 107),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6833 u24 24) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3803,(R Z7589 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4195,Z7772,(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),Z5225,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R (R Z6024 u52 52) u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R (R Z6982 u24 24) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4623 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,(R Z5436 u96 96),Z1461,Z1461⟩,⟨(R Z2319 u61 61),Z6372,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4826 u12 12) u76 76) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,(R Z5611 u96 96),Z1726,Z1726⟩,⟨Z2560,(R Z6716 u68 68),Z2560,Z2560⟩,⟨Z3632,(R (R Z7442 u24 24) u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u90 Z910 90),Z4932,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1893,(R (R Z5757 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6854 u52 52) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3859,(R (R Z7633 u24 24) u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R Z7699 u24 24),(R u1 Z16 1)⟩,⟨Z1025,(R (R Z4983 u96 96) u109 109),Z1025,Z1025⟩,⟨(R u104 Z1954 104),(R Z5800 u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z2842 63),Z6889,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z294,Z4331,(R Z7817 u52 52),Z294⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5258,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2177,(R Z6128 u24 24),Z2177,Z2177⟩,⟨(R Z3118 u122 122),Z7033,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z484,(R (R Z4740 u12 12) u76 76),Z484,Z484⟩,⟨Z1555,(R (R Z5484 u109 109) u117 117),Z1555,Z1555⟩,⟨(R u126 Z2394 126),(R Z6488 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z7268,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨Z2629,(R Z6757 u68 68),Z2629,Z2629⟩,⟨Z3725,(R Z7491 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4002 u12 12) u76 76),(R Z7729 u24 24),(R u65 Z33 65)⟩,⟨Z1082,(R Z5013 u109 109),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5848 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6919,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4423 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R Z5279 u107 107),Z1341,Z1341⟩,⟨Z2244,Z6232,Z2244,Z2244⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7078,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z609,(R (R (R Z4776 u12 12) u76 76) u109 109),Z609,Z609⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5534 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2458,Z6576,Z2458,Z2458⟩,⟨Z3515,(R Z7333 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1816 u107 107),(R (R Z5683 u109 109) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2662,(R (R Z6816 u52 52) u68 68),Z2662,Z2662⟩,⟨Z3764,(R Z7550 u52 52),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7750 u28 28),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R Z5038 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2069 104),(R Z5980 u68 68),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6942,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4528,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,Z5421,Z1387,Z1387⟩,⟨Z2285,(R Z6308 u24 24),Z2285,Z2285⟩,⟨Z3322,Z7167,Z3322,Z3322⟩⟩,⟨⟨Z657,(R (R Z4811 u12 12) u76 76),Z657,Z657⟩,⟨(R u65 Z1698 65),(R (R Z5590 u96 96) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2503,Z6652,Z2503,Z2503⟩,⟨Z3596,(R Z7400 u24 24),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1856 104),(R Z5726 u109 109),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2738,(R (R Z6838 u24 24) u68 68),Z2738,Z2738⟩,⟨Z3809,(R Z7594 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4215,Z7778,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5235 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6040,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u121 Z3059 121),(R Z6986 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4635 u109 109) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u61 61),Z5444,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2351 62),Z6400,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z7239 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4830 u12 12) u76 76) u96 96) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,(R (R (R Z5617 u96 96) u107 107) u109 109),Z1740,Z1740⟩,⟨Z2585,(R Z6725 u68 68),Z2585,Z2585⟩,⟨Z3645,(R (R Z7451 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z922 20),Z4955,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1898,(R Z5763 u109 109),Z1898,Z1898⟩,⟨(R u62 Z2792 62),(R (R Z6861 u52 52) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3863,(R (R Z7650 u28 28) u52 52),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3976 u12 12) u76 76),(R Z7704 u24 24),(R u65 Z20 65)⟩,⟨Z1047,(R (R Z4987 u96 96) u117 117),Z1047,Z1047⟩,⟨(R u104 Z1961 104),(R Z5818 u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6894,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z298,Z4343,(R Z7830 u52 52),Z298⟩,⟨(R u121 Z1277 121),Z5263,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u122 122),Z6172,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3123 u122 122),Z7055,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z493,(R (R Z4744 u12 12) u76 76),Z493,Z493⟩,⟨(R u63 Z1562 63),Z5494,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2407 63),(R Z6497 u24 24),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3446,(R Z7288 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z754,(R (R Z4854 u12 12) u76 76),Z754,Z754⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨Z2640,(R Z6764 u68 68),Z2640,Z2640⟩,⟨Z3735,(R Z7513 u24 24),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u12 12) u76 76),(R Z7733 u28 28),(R u1 Z37 1)⟩,⟨Z1103,(R Z5017 u117 117),Z1103,Z1103⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5878,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6923,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4439 u96 96) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z5286 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z6248,Z2250,Z2250⟩,⟨(R u63 Z3231 63),Z7104,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z625,(R (R (R Z4780 u12 12) u76 76) u117 117),Z625,Z625⟩,⟨Z1659,(R Z5543 u109 109),Z1659,Z1659⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6593 u52 52),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3524,(R Z7344 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5698 u117 117),Z1822,Z1822⟩,⟨Z2694,(R Z6823 u68 68),Z2694,Z2694⟩,⟨Z3780,Z7577,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4044 u12 12) u76 76),(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5211,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2078 104),(R (R Z5992 u28 28) u68 68),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6972 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4590 u107 107) u109 109),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1391,Z5425,Z1391,Z1391⟩,⟨(R (R Z2293 u76 76) u107 107),Z6324,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3333,Z7194,Z3333,Z3333⟩⟩,⟨⟨Z676,(R (R Z4816 u12 12) u76 76),Z676,Z676⟩,⟨(R u65 Z1704 65),(R (R Z5600 u96 96) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z6700,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,(R Z7413 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z864,Z4923,Z864,Z864⟩,⟨Z1871,(R Z5734 u117 117),Z1871,Z1871⟩,⟨(R Z2744 u61 61),(R (R Z6844 u28 28) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3828,(R Z7603 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4223 u109 109),Z7786,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R (R Z5239 u96 96) u109 109),Z1177,Z1177⟩,⟨Z2159,Z6056,Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6995 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4654,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u94 94),(R Z5456 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2360 62),Z6416,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R (R Z7246 u24 24) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4834 u12 12) u76 76) u96 96) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R (R Z5623 u96 96) u107 107),Z1746,Z1746⟩,⟨Z2593,(R Z6733 u68 68),Z2593,Z2593⟩,⟨Z3661,Z7458,Z3661,Z3661⟩⟩,⟨⟨Z956,(R Z4966 u96 96),Z956,Z956⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5770 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6867 u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3873,(R Z7658 u52 52),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u12 12) u76 76),(R Z7714 u24 24),(R u65 Z25 65)⟩,⟨Z1060,Z4995,Z1060,Z1060⟩,⟨(R u104 Z1966 104),(R (R Z5824 u109 109) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R Z6899 u52 52),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4390 u109 109),(R Z7852 u52 52),(R u7 Z308 7)⟩,⟨(R u90 Z1317 90),(R Z5269 u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2196,Z6188,Z2196,Z2196⟩,⟨(R u62 Z3193 62),Z7061,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z519,(R (R Z4749 u12 12) u76 76),Z519,Z519⟩,⟨Z1591,(R Z5511 u96 96),Z1591,Z1591⟩,⟨(R u63 Z2420 63),(R Z6512 u24 24),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3470,Z7299,Z3470,Z3470⟩⟩,⟨⟨Z778,(R (R (R Z4860 u12 12) u76 76) u109 109),Z778,Z778⟩,⟨Z1788,(R Z5668 u117 117),Z1788,Z1788⟩,⟨Z2649,(R (R Z6783 u28 28) u68 68),Z2649,Z2649⟩,⟨Z3741,(R Z7518 u24 24),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7738 u28 28),(R u1 Z41 1)⟩,⟨Z1109,(R Z5023 u107 107),Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z5942,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6928,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4464 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5294 u117 117),Z1372,Z1372⟩,⟨Z2259,Z6268,Z2259,Z2259⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7126 u24 24) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4801 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1674 1),(R Z5559 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,Z6604,Z2487,Z2487⟩,⟨Z3531,Z7363,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5712,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z2713 u120 120),(R (R (R Z6829 u24 24) u28 28) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3786,(R Z7584 u24 24),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4087 u107 107),(R (R Z7766 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z5216,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z6008 u68 68),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6976,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4603 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5432 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2310,Z6352,Z2310,Z2310⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩,⟨⟨Z685,(R (R Z4820 u12 12) u76 76),Z685,Z685⟩,⟨Z1715,(R Z5606 u96 96),Z1715,Z1715⟩,⟨(R u121 Z2542 121),Z6708,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,Z7428,Z3617,Z3617⟩⟩,⟨⟨(R u90 Z899 90),Z4927,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1877,(R (R Z5753 u107 107) u109 109),Z1877,Z1877⟩,⟨(R u62 Z2777 62),(R Z6848 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,(R Z7628 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z268,(R Z4240 u117 117),(R Z7794 u52 52),Z268⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5243 u96 96) u117 117),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2163,Z6072,Z2163,Z2163⟩,⟨Z3104,Z7010,Z3104,Z3104⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4679 u117 117),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u62 Z1504 62),Z5466,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2367 62),Z6440,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R (R (R Z5628 u96 96) u109 109) u117 117),Z1753,Z1753⟩,⟨Z2602,(R Z6741 u68 68),Z2602,Z2602⟩,⟨Z3672,Z7465,Z3672,Z3672⟩⟩,⟨⟨(R Z966 u84 84),(R Z4971 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1942,(R Z5784 u117 117),Z1942,Z1942⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6880 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3877,(R (R Z7688 u24 24) u28 28),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33922 ok33922)
