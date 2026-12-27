import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38623 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 101166076264484) (lf 90117)) (node (lf 1035927981531652230) (lf 13690830888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 1026930672914874440) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084331) (lf 999873890375335944) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 106507) (lf 954857688062918700) (lf 7969876242132420296752) (lf 106507)) (node (lf 35737416622121) (lf 7896071249239915102252) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960776315090) (lf 125351439925338) (lf 120960776315090) (lf 120960776315090)) (node (lf 8121147447) (lf 8781541966586139164680) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1026938369496236039) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 918834386655871030) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026697) (lf 138002265882644) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 7305766414088694906892) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 8265006121918684200988) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 15033253984) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942040) (lf 1130511270421233712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162439) (lf 972886377069330452) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597573) (lf 3473791) (lf 828759099599880230) (lf 1597573)) (node (lf 95669055742090) (lf 1116998268757737512) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707854107422429315212) (lf 9150539935839179931724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941709) (lf 7969687068957837836296) (lf 1941709) (lf 1941709))) (node (node (lf 112710479126669) (lf 14228217940) (lf 909835988728627270) (lf 112710479126669)) (node (lf 1466419) (lf 918828889097732140) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 138000521404464) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264583256) (lf 792710503452540940) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 900805692213231644) (lf 1237015) (lf 1237015)) (node (lf 141300197695665) (lf 9150593966940080570422) (lf 141300197695665) (lf 141300197695665)) (node (lf 12765570287955624935450) (lf 1130525562327777302) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277083) (lf 891795194289242132) (lf 3277083) (lf 3277083))) (node (node (lf 794653) (lf 918820091930968092) (lf 794653) (lf 794653)) (node (lf 127008023109831) (lf 9150485886046581620800) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604257418382426180) (lf 1130512370872401982) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244369) (lf 7010510428015306260502) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 954848892238331932) (lf 7969849215037097885734) (lf 2483134469)) (node (lf 97318390292621) (lf 1026937269984591912) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 9150611993433217990732) (lf 14966972615) (lf 14966972615)) (node (lf 1958125) (lf 8191102041038283653128) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723245044590002182) (lf 900825487650652224) (lf 891817185193279550) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 1008900881645305900) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 1130507969201946632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986864191) (lf 675616915288408076) (lf 7986864191) (lf 7986864191))) (node (node (lf 729109) (lf 774704903854850076) (lf 729109) (lf 729109)) (node (lf 13624729795) (lf 117661166649416) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 1130496975964553252) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 855774093314916372) (lf 3457321) (lf 3457321))) (node (node (lf 12013838499) (lf 9150548916650155622428) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 9150548936441364922432) (lf 48933703852041) (lf 48933703852041)) (node (lf 65428391780423) (lf 138002265931850) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342687) (lf 855766397941694486) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 112159246352424) (lf 7969849217236121141290) (lf 581639)) (node (lf 4228243499) (lf 8412535047308448284716) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 1026937270387376212) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 999900281473581064) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1026930675263766600) (lf 8191264204709729747014) (lf 1187857)) (node (lf 105015642742935) (lf 7379562420672666271798) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1130500272888872972) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 7010510422517748121612) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 123159530176596) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926440472734) (lf 137999850012710) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408183) (lf 108863999754260) (lf 3408183) (lf 3408183))) (node (node (lf 15369347237) (lf 864785690750451752) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 8412634141893413404744) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526599) (lf 6493884492663606050824) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 909828290133966874) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 855774094523088932) (lf 548871)) (node (lf 26940786663433) (lf 15301640232) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 1008916274808094792) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535475786) (lf 6272568599774962565128) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1155211) (lf 1116987274648551468) (lf 972874282441506864) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 864785693569187884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 136347495776346) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 8781559980984648679432) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422740499) (lf 7114276875) (lf 3422740499) (lf 3422740499)) (node (lf 106115691372719) (lf 8412670160794827784246) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117015867454570708) (lf 138004682096660) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244303) (lf 8191210129628363997196) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 9150449837458353291292) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 136354743648356) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859683) (lf 138000521101360) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 972888576092618772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 855785095410728998) (lf 1204363)) (node (lf 26941055131685) (lf 109957203165224) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 963882477557563468) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 7305649318299359805448) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 15033491552) (lf 111063023091786) (lf 112711552966797)) (node (lf 1466531) (lf 8412670155297269645356) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 16845283408) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 891789696731086860) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 118209782210711) (lf 1008892084880736284) (lf 118209782210711) (lf 118209782210711)) (node (lf 140750441922736) (lf 109964048269376) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510321755) (lf 1130496975293464602) (lf 6510321755) (lf 6510321755)) (node (lf 3326241) (lf 999881586956746772) (lf 3326241) (lf 3326241))) (node (node (lf 794689) (lf 918820093004709916) (lf 794689) (lf 794689)) (node (lf 8486466157489772093574) (lf 918839884214009920) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076771388835266596) (lf 1130525565012131902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 7453250300183650320406) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 1035913685262712860) (lf 7453376409769309945894) (lf 4630814725)) (node (lf 130303739076749) (lf 123151745499176) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 8412679184486756958292) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105521) (lf 7969759126551875895304) (lf 2105521) (lf 2105521))) (node (node (lf 1433745) (lf 105559156588555) (lf 972881979022901310) (lf 1433745)) (node (lf 11437260579116744491030) (lf 1116987273641803820) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348821) (lf 1130514566271811592) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640652350) (lf 828747003226963980) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 126457259802696) (lf 15235375299) (lf 15235375299)) (node (lf 1008927826794610844) (lf 1130512369127571492) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244331) (lf 855775192826560532) (lf 3244331) (lf 3244331))) (node (node (lf 15235080355) (lf 85769021243420) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 105560230543424) (lf 119310502125765) (lf 119310502125765)) (node (lf 13208400242012121219142) (lf 138003205521488) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 882787995705966614) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 123154362794024) (lf 909820588586516522) (lf 1630343)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1008923970718351446) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 855758701360300040) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 1117002667811340360) (lf 8191327255104513048646) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8412580088802280210486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 137998105182220) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 765688907835981836) (lf 3318163) (lf 3318163))) (node (node (lf 1946329101) (lf 117658213859356) (lf 1946329101) (lf 1946329101)) (node (lf 117111747322053) (lf 136353669906516) (lf 117111747322053) (lf 117111747322053)) (node (lf 122609909481630) (lf 1130500274902138922) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211583) (lf 122058139484180) (lf 3211583) (lf 3211583))) (node (node (lf 56627600613411) (lf 963864884028997672) (lf 56627600613411) (lf 56627600613411)) (node (lf 99739700883462732043010058) (lf 7896161336625625464904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 7969624018563054534664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211631) (lf 909811792493494298) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 286739) (lf 3441021) (lf 7969885242734605287460) (lf 286739)) (node (lf 1333091880732508168) (lf 900825483422728232) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 100344827939107644646129676) (lf 9150620998433449492552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 7231799291609604079624) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 954863185621057590) (lf 891817192172601406) (lf 1155085)) (node (lf 11215908654132547092496) (lf 8412616112101741101100) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232641470535) (lf 9150621011627589025888) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130743) (lf 8191327221019652587528) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 105565935485086) (lf 8265105215404137693238) (lf 105565935485086) (lf 105565935485086)) (node (lf 52233044189259) (lf 1130496975025029142) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227927) (lf 909804095912099852) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 900805693421453340) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 7527172407557188288576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 138001461477438) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 999917870841004052) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597587) (lf 819740903148535836) (lf 101166210482214) (lf 1597587)) (node (lf 24741897609229) (lf 954875276826345512) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1035940071327088716) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 6272640657369000624136) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980976582794) (lf 15436144742) (lf 999917876880851032) (lf 7527046286980976582794)) (node (lf 12416606373) (lf 963864884297777196) (lf 12416606373) (lf 12416606373)) (node (lf 122609976631447) (lf 137997836255240) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711431637323710524) (lf 999876089398591500) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 963870386419851398) (lf 1116978477548240924) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033730115) (lf 12885639232) (lf 5033730115) (lf 5033730115)) (node (lf 6510321749) (lf 1130511268944838682) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 855768595756695572) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 8265096193911231774748) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 8265096213702441074752) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 1130522266879852612) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 855785094336987158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 1116978478555529244) (lf 8191264187117543702566) (lf 11074117765)) (node (lf 1062944631225090188) (lf 123152416636968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 1026937269984641108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 792708306576998408) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 105562445267008) (lf 891820483728162884) (lf 1695883)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 1130534357481406472) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018049) (lf 7453178237092054122508) (lf 17249018049) (lf 17249018049))) (node (node (lf 10404098780955983101962) (lf 7527091322972686172188) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734412161093) (lf 13690945612) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 792726996127137812) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 1008892085552283676) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 1008911876761583680) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007367) (lf 1130534362850115672) (lf 15504007367) (lf 15504007367)) (node (lf 3457381) (lf 909809593470238742) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605864921497911300) (lf 126453166161960) (lf 909828291610361904) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 123156845821996) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 8412724221582542372950) (lf 51133264076869) (lf 51133264076869)) (node (lf 1126035161941164210) (lf 7453367386077380771848) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 401425) (lf 112159515033676) (lf 8781623067663315697738) (lf 401425)) (node (lf 9076653868811560468630) (lf 900819987072614454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 137999044263956) (lf 123709622509781) (lf 123709622509781)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707))) (node (node (lf 120956816408716) (lf 126454307012636) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111478853765) (lf 136353804124246) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338137) (lf 1130512369530224682) (lf 6510338137) (lf 6510338137)) (node (lf 3375425) (lf 104458973855764) (lf 3375425) (lf 3375425))) (node (node (lf 88858040197222780681601030) (lf 864791188308672552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 954873079279550536) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040039) (lf 747672307484491784) (lf 2040039) (lf 2040039)) (node (lf 3482023) (lf 7969741127546529169444) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 8781623046772594769956) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1008911876090232872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 8265096220299510841420) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315693645) (lf 7969669054559328321544) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 1035927978913873974) (lf 909834889216999492) (lf 81000833945388945089052676)) (node (lf 12953460909) (lf 7896125292435443646508) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 137998105485324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117028512710705334) (lf 693631310173995020) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161240211) (lf 774704900767809564) (lf 14161240211) (lf 14161240211)) (node (lf 4362592317) (lf 1035927976699183158) (lf 4362592317) (lf 4362592317)) (node (lf 52232909840411) (lf 1130511268676403222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 792716001010696212) (lf 3490073) (lf 3490073))) (node (node (lf 999903581552459926) (lf 900805694495195164) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 118210990497987) (lf 8265042170506912530496) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504007331) (lf 138003206307928) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 828752501456273430) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 918820094950866972) (lf 7231979452087373643814) (lf 872488965)) (node (lf 59926672416805) (lf 1035940071326973992) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 1008918473831350348) (lf 7449862223) (lf 7449862223)) (node (lf 7449927727) (lf 7305658325498614562824) (lf 7449927727) (lf 7449927727))) (node (node (lf 385035) (lf 868363) (lf 7453367415764194721854) (lf 385035)) (node (lf 1458340) (lf 1026915279752085548) (lf 1458340) (lf 1458340)) (node (lf 135804653068439) (lf 1130494775062216712) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105581) (lf 6493929530858903093260) (lf 2105581) (lf 2105581))) (node (node (lf 188425) (lf 7379472334386467536924) (lf 188425) (lf 188425)) (node (lf 13356277955) (lf 12885770304) (lf 13356277955) (lf 13356277955)) (node (lf 6241820701) (lf 1130522264061280282) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 84667764260884) (lf 3309863) (lf 3309863))) (node (node (lf 3422904355) (lf 9150539909450900865052) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964745) (lf 963875879414054976) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062975421309026468) (lf 138001997496390) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473755) (lf 999900282413105174) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 1138728) (lf 7969786166841337839658) (lf 1105927)) (node (lf 3288719399) (lf 136347495776296) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632368042000) (lf 8486511196778003169364) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 891813890416492552) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 954873081225707592) (lf 972885277557784644) (lf 1433759)) (node (lf 135802505339063) (lf 125356540198966) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401673) (lf 1130493675819008012) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 711654513434574986) (lf 8264961085922410414108) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 13691076684) (lf 55531042086981) (lf 55531042086981)) (node (lf 105784551419033653416149022) (lf 1130507971215212582) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211569) (lf 909823886718533652) (lf 3211569) (lf 3211569))) (node (node (lf 10773348921001831055364) (lf 9150620974244193681436) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490495625) (lf 9150620994035402981440) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 5682227753418909384712) (lf 16040911015) (lf 16040911015)) (node (lf 3408231) (lf 828753601236353050) (lf 3408231) (lf 3408231)))) (node (node (node (lf 109960357789828) (lf 11543863340) (lf 855780691592855600) (lf 109960357789828)) (node (lf 12819226791) (lf 136350985551916) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400518164) (lf 1117010363385987158) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 7453376393276635529224) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 116555346771979) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 9150485880549023481910) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 138000520839188) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326217) (lf 909828289194442764) (lf 3326217) (lf 3326217))) (node (node (lf 253979) (lf 7527136358968959959068) (lf 253979) (lf 253979)) (node (lf 125908377182341) (lf 868442) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212121) (lf 1130525563669954602) (lf 123710025212121) (lf 123710025212121)) (node (lf 3547567) (lf 909834881834975252) (lf 3547567) (lf 3547567))) (node (node (lf 127005875298467) (lf 1008906378532012072) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263389532298) (lf 8412679177889687191624) (lf 113263389532298) (lf 113263389532298)) (node (lf 1876169) (lf 891787497707831304) (lf 1876169) (lf 1876169)) (node (lf 3375481) (lf 7453277329477995986980) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 7231979450987862016036) (lf 155653)) (node (lf 8486322024707295297670) (lf 14227767336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140427) (lf 109958277054536) (lf 51132727140427) (lf 51132727140427)) (node (lf 59930564976683) (lf 1071931485487005704) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 221195) (lf 963864887317676076) (lf 7453376415266868084784) (lf 221195)) (node (lf 35737416605737) (lf 864785692495446060) (lf 35737416605737) (lf 35737416605737)) (node (lf 118761551708356) (lf 1117018059967332442) (lf 118761551708356) (lf 118761551708356)) (node (lf 974951) (lf 909801896888844296) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 16844980244) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326221) (lf 7453340366678639755276) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 8412580074508629049372) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 136354475212896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589668572) (lf 1130512369932877872) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211591) (lf 999907975236206612) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 3506559) (lf 7305703377987562766374) (lf 1204359)) (node (lf 94569476931722) (lf 918844280247222312) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062970472097415308) (lf 963882476483821644) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941677) (lf 8191047997842755108872) (lf 1941677) (lf 1941677))) (node (node (lf 112711552868493) (lf 737291) (lf 108863999836230) (lf 112711552868493)) (node (lf 3691405347) (lf 9150503889449974857772) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 138001863581764) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307144792) (lf 101164465160204) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5838921751) (lf 918820090991149084) (lf 5838921751) (lf 5838921751)) (node (lf 106115624272048) (lf 1026920777712959542) (lf 106115624272048) (lf 106115624272048)) (node (lf 12765561280206010400794) (lf 1130534358420930582) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293467) (lf 909809593067159572) (lf 3293467) (lf 3293467))) (node (node (lf 6509797393) (lf 8265060165114212745244) (lf 6509797393) (lf 6509797393)) (node (lf 7896134315035445444742) (lf 918839883140268096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134604257418382426148) (lf 1130514569895690302) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342673) (lf 7453232285785140805654) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 1008892087498440732) (lf 7453367402570055188518) (lf 4630618117)) (node (lf 95119232770189) (lf 116555346772008) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1117004865827848268) (lf 16040714439) (lf 16040714439)) (node (lf 2105583) (lf 8781397851398063046664) (lf 2105583) (lf 2105583))) (node (node (lf 1187979) (lf 954868679756480523) (lf 7969885257028256448574) (lf 1187979)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1130511267736879112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986733119) (lf 6051225687487578062860) (lf 7986733119) (lf 7986733119))) (node (node (lf 5972860937) (lf 8264916049926136627228) (lf 5972860937) (lf 5972860937)) (node (lf 14161600707) (lf 13422510152) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 1130500274499485732) (lf 14832804045) (lf 14832804045)) (node (lf 3522857) (lf 891802890870751252) (lf 3522857) (lf 3522857))) (node (node (lf 15235063971) (lf 1008892084881145884) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473106039095364) (lf 1008911876090445888) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 65428391780391) (lf 1130522267282505802) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408225) (lf 7969849206241004863510) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 116557292929064) (lf 8781505956480817807402) (lf 1122439)) (node (lf 7449468971) (lf 819749697295401004) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 9150611997831264501844) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7231979435594699227144) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 8781560015069509140550) (lf 1140957193)) (node (lf 135802505322647) (lf 7822284278442500816950) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 1130507969470382092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 1946378261) (lf 109961632350236) (lf 1946378261) (lf 1946378261)) (node (lf 117111747289283) (lf 125358553464916) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269340830) (lf 1130522264866586662) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424567) (lf 111063023042580) (lf 3424567) (lf 3424567))) (node (node (lf 125905692565637) (lf 900814488306286632) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 8486421118188385828936) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 7231754255613330292744) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441003) (lf 7453340374375221149722) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 7969849213937586257956) (lf 155659)) (node (lf 26940786647049) (lf 15435874344) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 9150593976835685220424) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355938164705535475754) (lf 6493929528659879837704) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1269899) (lf 12214255623) (lf 8191327243009885143088) (lf 1269899)) (node (lf 11215841098488869093392) (lf 9150449846254446313516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 1026943867457142880) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 972852292208951304) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 1035951068658057312) (lf 5570224147) (lf 5570224147)) (node (lf 864796144030826654) (lf 954863183674900534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117012018962530504) (lf 1130488178931875862) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260687) (lf 7453367388276404027404) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 7527172387765978988572) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 15435907174) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 1130522265537675312) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 999910174259494932) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 123154362793995) (lf 882806693175001126) (lf 1335435)) (node (lf 33538393350187) (lf 1008916274136809512) (lf 33538393350187) (lf 33538393350187)) (node (lf 6376005711) (lf 9150548943038434689100) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7453223270889304653832) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 15033524320) (lf 999910180299456586) (lf 6346382602072256233604)) (node (lf 1466515) (lf 8486457131592242069548) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 138003608412254) (lf 119311441649815) (lf 119311441649815)) (node (lf 893021) (lf 909804095509004300) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 1026906483658653724) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140750441873584) (lf 112163071557696) (lf 140750441873584) (lf 140750441873584)) (node (lf 6241869909) (lf 1130500273828397082) (lf 6241869909) (lf 6241869909)) (node (lf 3178789) (lf 738675003700232212) (lf 3178789) (lf 3178789))) (node (node (lf 10625756967207314882576) (lf 9150503880653881835548) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 8486466157489704943750) (lf 9150503900445091135552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418382180388) (lf 1130534361105285182) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490133) (lf 7010555464011580047382) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 85769020735495) (lf 891803991053746214) (lf 9463472261)) (node (lf 792728653582860428) (lf 7114276904) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 963886875604074580) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198448) (lf 7231916385199915925512) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1695889) (lf 1008911876090232843) (lf 999903577189777470) (lf 1695889)) (node (lf 11437512784544503578662) (lf 105565330604086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 137997836746760) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014640521278) (lf 7010456379322219577356) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 50029859676187) (lf 100066027552796) (lf 50029859676187) (lf 50029859676187)) (node (lf 8338874188302428700867) (lf 13422641224) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 1130514568150859812) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 891803990382395412) (lf 3260715) (lf 3260715))) (node (node (lf 12013887651) (lf 1116978477548650524) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 1116998268757950528) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219110) (lf 138003608223824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375461) (lf 7969876227838769135638) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2751602697) (lf 125353386082344) (lf 7969903260431649685546) (lf 2751602697)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1026938369496268886) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 7969849198544423469064) (lf 1859795) (lf 1859795))) (node (node (lf 139273) (lf 1117002668079775816) (lf 8781623065464292442182) (lf 139273)) (node (lf 9076653869361651925142) (lf 7527172402059630149686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 1130525561656688652) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 7969759128750899150860) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 10469720092) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840344261) (lf 14362034262) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 138001058709546) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 882809985133166612) (lf 3244351) (lf 3244351))) (node (node (lf 56628003282983) (lf 94564040146984) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 8265096218100487585864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892581) (lf 675614712372822024) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 828753601907441700) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3473789) (lf 7969903257133114802212) (lf 548883)) (node (lf 1333091880732491784) (lf 918839882200645672) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121509793849541) (lf 1117002666804592712) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742821) (lf 7305586267904576503816) (lf 7315742821) (lf 7315742821))) (node (node (lf 24740152582149) (lf 963870384875814966) (lf 104465953325118) (lf 24740152582149)) (node (lf 11879702701) (lf 8486403088396713525292) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 1117015860944126048) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 8781623031379431981064) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1035953267681312868) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 8412679167994082541622) (lf 105015575691422) (lf 105015575691422)) (node (lf 52233044189211) (lf 1130500273559961622) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277079) (lf 7969903243938975268876) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 8265042150715703230492) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 7822320312737077985344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789635) (lf 138001998348358) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7453178242589612261398) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 10469212171) (lf 972878685722574886) (lf 1597603)) (node (lf 59926403964941) (lf 112156226453544) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 112157300310092) (lf 7449731147) (lf 7449731147)) (node (lf 7449960527) (lf 828753600028393480) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980775231620) (lf 15435874315) (lf 1071975470918910040) (lf 7527046286980775231620)) (node (lf 12349489316) (lf 8265105209906579554348) (lf 12349489316) (lf 12349489316)) (node (lf 118211661586583) (lf 1130485978969063432) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105595) (lf 1071933684510261260) (lf 2105595) (lf 2105595))) (node (node (lf 7896026205551422750854) (lf 6715389547731715719196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 123158187999296) (lf 5033746499) (lf 5033746499)) (node (lf 6510321741) (lf 1130512368456482842) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 882790193923571732) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 8412670166292385923136) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1130525565414785092) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 891813891356016662) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 1116978477548142603) (lf 972868784883367974) (lf 13221601413)) (node (lf 1062946280693858444) (lf 1117015860944044072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396576851988690042896) (lf 116555346821204) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 7969786148149640167432) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1116998268757737483) (lf 7969885260326791331908) (lf 1302663)) (node (lf 101717107957911) (lf 117659958689846) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 137998104690700) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105569) (lf 693631313797922828) (lf 2105569) (lf 2105569))) (node (node (lf 85232590831888008332066826) (lf 7822239228152575868956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 123158993305676) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376087639) (lf 1130496976098770982) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 909820588183601172) (lf 3457325) (lf 3457325))) (node (node (lf 55528088969221) (lf 9150593952646429409308) (lf 55528088969221) (lf 55528088969221)) (node (lf 13490512009) (lf 9150593972437638709312) (lf 13490512009) (lf 13490512009)) (node (lf 15504007335) (lf 1130534363252768862) (lf 15504007335) (lf 15504007335)) (node (lf 3506533) (lf 972859988790345750) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79174032212100) (lf 9329000488) (lf 7231979457584931782704) (lf 79174032212100)) (node (lf 11745452199) (lf 125355869110316) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 1008923971389489238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 882780299124572168) (lf 991349) (lf 991349))) (node (node (lf 663569) (lf 1117004865827602439) (lf 1071975465952673872) (lf 663569)) (node (lf 12953526455) (lf 8265042165009354391606) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 137999715434516) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178761) (lf 855785093665898508) (lf 3178761) (lf 3178761))) (node (node (lf 120956816408716) (lf 10469851164) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377247941) (lf 15033172058) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338129) (lf 1130514568553513002) (lf 6510338129) (lf 6510338129)) (node (lf 3408193) (lf 972881979022753812) (lf 3408193) (lf 3408193))) (node (node (lf 88859811084653856798556166) (lf 900819985864507432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263389532354) (lf 9150539933640156676168) (lf 113263389532354) (lf 113263389532354)) (node (lf 1892553) (lf 792708304429285384) (lf 1892553) (lf 1892553)) (node (lf 3359091) (lf 7453250307880231714852) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 828755801064947750) (lf 1138821)) (node (lf 10994736874783114616842) (lf 1026926274868150312) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 990904631520952460) (lf 8412670172889455689804) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315693613) (lf 8191029983444245594120) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 12886007872) (lf 107764488208452) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 918828888023990316) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 137999045009434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 738667307118788620) (lf 2039929) (lf 2039929))) (node (node (lf 945853788618670227) (lf 819740897712603164) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362592305) (lf 100062672404534) (lf 4362592305) (lf 4362592305)) (node (lf 50033349713947) (lf 1130512368188047382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 101165136265236) (lf 3162395) (lf 3162395))) (node (node (lf 4362330141) (lf 9150485866255372320796) (lf 4362330141) (lf 4362330141)) (node (lf 118211393167559) (lf 8412616123096857378880) (lf 118211393167559) (lf 118211393167559)) (node (lf 1035953273856082082) (lf 138003608961118) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 7010501420816051503126) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 918820090991050763) (lf 7305766428382346068006) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 112157300195368) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198023) (lf 9150593979034708475980) (lf 13893198023) (lf 13893198023)) (node (lf 13503516619794991923246) (lf 7453232278088559411208) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385055) (lf 1138794) (lf 882809985938522174) (lf 385055)) (node (lf 1507492) (lf 1035922479141044268) (lf 1507492) (lf 1507492)) (node (lf 9076798002144061571270) (lf 1130496974085505032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105565) (lf 7010438364923710062604) (lf 2105565) (lf 2105565))) (node (node (lf 729111) (lf 7527046286976412385308) (lf 729111) (lf 729111)) (node (lf 13624713411) (lf 136352327729216) (lf 13624713411) (lf 13624713411)) (node (lf 6241755165) (lf 1130525562596212762) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 972862187813158932) (lf 3326247) (lf 3326247))) (node (node (lf 6644129827) (lf 963856088204754972) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852101) (lf 8265105220901695832128) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1130522267014070342) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 7231979443291280621590) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 105562176487464) (lf 909828291207708714) (lf 73735)) (node (lf 4228259887) (lf 100067101294636) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1008922871877861460) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 909828288926007304) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695903) (lf 963880280480464968) (lf 8191327254005001420868) (lf 1695903)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 1130494775330652172) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 738667310071709708) (lf 3187075) (lf 3187075))) (node (node (lf 86871888846986) (lf 8412535038512355262492) (lf 86871888846986) (lf 86871888846986)) (node (lf 97926090784102505085681668) (lf 136353133035596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025162959) (lf 1130511269750145062) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244337) (lf 96762392346644) (lf 3244337) (lf 3244337))) (node (node (lf 11611185315) (lf 1116978477548781596) (lf 11611185315) (lf 11611185315)) (node (lf 14564270217) (lf 1116998268758081600) (lf 14564270217) (lf 14564270217)) (node (lf 16577781959) (lf 6051162634893771505672) (lf 16577781959) (lf 16577781959)) (node (lf 3424615) (lf 7453232287984164061210) (lf 3424615) (lf 3424615)))) (node (node (node (lf 109960827576454) (lf 900814492534374444) (lf 7969849220534656024624) (lf 109960827576454)) (node (lf 16040452263) (lf 7379562415175108132908) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 1035951066443415642) (lf 119311307530437) (lf 119311307530437)) (node (lf 991351) (lf 891787498379329544) (lf 991351) (lf 991351))) (node (node (lf 11879456905) (lf 117656804606038) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 7822338321638029361206) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043081) (lf 16845832212) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178765) (lf 101164465651724) (lf 3178765) (lf 3178765))) (node (node (lf 253975) (lf 7822284264148849655836) (lf 253975) (lf 253975)) (node (lf 8412670172896167502018) (lf 16643981402) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345490649) (lf 1130534359763107882) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178821) (lf 972885277557686292) (lf 3178821) (lf 3178821))) (node (node (lf 819750800901554310) (lf 1116992771199516712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112163810721930) (lf 963880278534307912) (lf 112163810721930) (lf 112163810721930)) (node (lf 16711983305) (lf 909801896485748744) (lf 16711983305) (lf 16711983305)) (node (lf 3408249) (lf 7969786163542802956324) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 7305766427282834440228) (lf 286725)) (node (lf 26940786663461) (lf 737320) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162635) (lf 1117002666804461640) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076604459) (lf 6051207670890045292552) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 94564040146951) (lf 909823887121399856) (lf 352267)) (node (lf 26941055115281) (lf 8265006130714777223212) (lf 26941055115281) (lf 26941055115281)) (node (lf 120960574963908) (lf 126450951569498) (lf 120960574963908) (lf 120960574963908)) (node (lf 974935) (lf 7969903241739952013320) (lf 974935) (lf 974935))) (node (node (lf 3422724115) (lf 117654858416139) (lf 3422724115) (lf 3422724115)) (node (lf 4362592311) (lf 954863182601158710) (lf 4362592311) (lf 4362592311)) (node (lf 9150593986187843240136) (lf 138003205521428) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3162383) (lf 855760900383555596) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 8486367050803601473564) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 126459138850916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140752589668568) (lf 909823889604427824) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227975) (lf 1071965570347876372) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 3539327) (lf 7453277330577507614758) (lf 1335431)) (node (lf 95668988559498) (lf 954873077803057192) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 8265105227498765598796) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 6272631650169745866760) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 1138778) (lf 972886383511928902) (lf 112710479093893)) (node (lf 3691405331) (lf 954857685043019820) (lf 3691405331) (lf 3691405331)) (node (lf 135804653084887) (lf 138001997799494) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130745) (lf 855760899175251980) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279781031942) (lf 954848888546983964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027620231119024) (lf 1035927976967716918) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12765570287405265141786) (lf 1130493676758532122) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178785) (lf 82468740972564) (lf 3178785) (lf 3178785))) (node (node (lf 6510092317) (lf 8412634117704157593628) (lf 6510092317) (lf 6510092317)) (node (lf 8486430125394151096454) (lf 8265060184905422045248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134568224772871192612) (lf 138001460625470) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375445) (lf 8191102048734865047574) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 1026906486007955484) (lf 882796791798988838) (lf 2483200005)) (node (lf 97318390243469) (lf 1117009263874179112) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 963886874530332756) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 6494019600652427411464) (lf 1958065) (lf 1958065))) (node (node (lf 1187975) (lf 963875882433953856) (lf 909831583702794302) (lf 1187975)) (node (lf 65425170161703) (lf 1026915280154820652) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 1130512367248523272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7449862207) (lf 6125012663782550487052) (lf 7449862207) (lf 7449862207))) (node (node (lf 729097) (lf 8412490002516081475612) (lf 729097) (lf 729097)) (node (lf 15235342531) (lf 123158724870216) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 138001058660388) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 909817289648668692) (lf 3162411) (lf 3162411))) (node (node (lf 11476983971) (lf 1026906483659063324) (lf 11476983971) (lf 11476983971)) (node (lf 12101460469257547055112) (lf 1026926274868363328) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61029808136231) (lf 1130525565817438282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473761) (lf 7305793441184017317910) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1237127) (lf 117656804573224) (lf 7453367404769078444074) (lf 1237127)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 9150621005030519259220) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 7305766411889671651336) (lf 2056419) (lf 2056419))) (node (node (lf 139277) (lf 109960223342664) (lf 972886377069412422) (lf 139277)) (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 1130512367516958732) (lf 5973385289) (lf 5973385289)) (node (lf 3260675) (lf 747674509326467084) (lf 3260675) (lf 3260675))) (node (node (lf 1946378253) (lf 112160655638556) (lf 1946378253) (lf 1946378253)) (node (lf 125907840311491) (lf 126458065109076) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269275294) (lf 1130525563401519142) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473719) (lf 12348686356) (lf 3473719) (lf 3473719))) (node (node (lf 15369281669) (lf 918828887084204072) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 918844282260521032) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941383) (lf 7453115184498247565320) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457387) (lf 7969849208440028119066) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3391869) (lf 7969876235535350530084) (lf 286731)) (node (lf 1333091880732508196) (lf 868392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388872717) (lf 1026930673317609544) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355929156955920744490) (lf 828744803935240200) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1400971) (lf 12214951990) (lf 8781623053369664536624) (lf 1400971)) (node (lf 11215908654132681342992) (lf 7527172396562072010796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 9150612004428334268512) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 999873890375827464) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 123152416636939) (lf 3422773267) (lf 3422773267)) (node (lf 105565935550638) (lf 9150539923744552026166) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454570696) (lf 1130493676490096662) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293455) (lf 7969876222341210996748) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 7822320292945868685340) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 136354877866086) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181475939) (lf 1130525564072607792) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 1071967769371164692) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597579) (lf 85770966990876) (lf 891813892429758502) (lf 1597579)) (node (lf 26941055131661) (lf 1026930672914726952) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1008918473160212556) (lf 7449747535) (lf 7449747535)) (node (lf 7449960551) (lf 738665111048454152) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 15301640203) (lf 118759604551760) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 954857686116761644) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 1130480481410842632) (lf 135804250415255) (lf 135804250415255)) (node (lf 892989) (lf 76971182817292) (lf 892989) (lf 892989))) (node (node (lf 963857191810515078) (lf 1035913683047612444) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 116561118134336) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 138001058578458) (lf 6241869901) (lf 6241869901)) (node (lf 3195173) (lf 747682203089190932) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 7896161312436369653788) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 15369789637) (lf 1130512371275055172) (lf 15369789637) (lf 15369789637)) (node (lf 3359063) (lf 7453277321781414592534) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 85770967531548) (lf 909818389563260966) (lf 11074084997)) (node (lf 1062946280693907620) (lf 136347495645224) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750363153) (lf 9150548947436481200212) (lf 53331750363153) (lf 53331750363153)) (node (lf 958563) (lf 7305703361494888349704) (lf 958563) (lf 958563))) (node (node (lf 1302667) (lf 1026926274868150283) (lf 8191327250706466537534) (lf 1302667)) (node (lf 11437512784544503578646) (lf 109963377180726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 1130522262853320712) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105593) (lf 7231817308207136849932) (lf 2105593) (lf 2105593))) (node (node (lf 50029725442067) (lf 7084369465202851627036) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 136352864600136) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 137999715794980) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 909818389160312852) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 8412724189696705167388) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 8412724209487914467392) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400238163494748198) (lf 138004682096720) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391845) (lf 891795194960723990) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4899086345) (lf 126452897726504) (lf 8191327239711350259754) (lf 4899086345)) (node (lf 11879702695) (lf 116559775957036) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 117654858448982) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8191210127429340741640) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1026932871938015243) (lf 999910174259544138) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 1130534357749841932) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 7010555458514021908492) (lf 3514795) (lf 3514795))) (node (node (lf 10537353356) (lf 123155772080156) (lf 10537353356) (lf 10537353356)) (node (lf 112713432342661) (lf 123159664394326) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690051161) (lf 1130507971483648042) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277119) (lf 891817184522125332) (lf 3277119) (lf 3277119))) (node (node (lf 56628540153895) (lf 1026915279751708712) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 8412670170690432434248) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16711999717) (lf 693629111150739464) (lf 16711999717) (lf 16711999717)) (node (lf 3309935) (lf 7305658340891777351716) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 3506557) (lf 972867685371740196) (lf 548899)) (node (lf 1400875) (lf 954868679756480552) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7896161338824648720460) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 7453160220494521352200) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 1008906381149601846) (lf 972881985465417790) (lf 42334217805837)) (node (lf 12953460911) (lf 900814490588217388) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 1117018059967381604) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 8781650052977196253192) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 125351439925259) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 9150548930943806783542) (lf 1581121) (lf 1581121)) (node (lf 51133398212635) (lf 138001058545686) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 8191264172823892541452) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 8412616103305648078876) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 7896107289032050409536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 6272631657866327261206) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1008918473160097832) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 1117004865827717196) (lf 6375989319) (lf 6375989319)) (node (lf 7449960495) (lf 7010510420318724866056) (lf 7449960495) (lf 7449960495))) (node (node (lf 253969) (lf 15436177510) (lf 1071978769453793374) (lf 253969)) (node (lf 1507506) (lf 9150548925446248644652) (lf 1507506) (lf 1507506)) (node (lf 135804653068487) (lf 1130488177992351752) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056429) (lf 6051207673089068548108) (lf 2056429) (lf 2056429))) (node (node (lf 188437) (lf 94568469331996) (lf 188437) (lf 188437)) (node (lf 5570617411) (lf 125357211287616) (lf 5570617411) (lf 5570617411)) (node (lf 6510321693) (lf 1130514567479771162) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 891797393312530452) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 8486457122796149047324) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852103) (lf 954868681233039424) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 101165136740374) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 1116978478823964700) (lf 8191327237512327004198) (lf 13221798021)) (node (lf 1433647) (lf 125351439925288) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 1117009263874228308) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 855785093397463048) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 1116998270033264704) (lf 8781541999571487998020) (lf 1433735)) (node (lf 105015777091751) (lf 12214550582) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 1130485979237498892) (lf 6510288983) (lf 6510288983)) (node (lf 2105537) (lf 7969687071156861091852) (lf 2105537) (lf 2105537))) (node (node (lf 10404368998033204142090) (lf 7896026204447548293148) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 55531042054213) (lf 125358016593996) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087631) (lf 1130500274633703462) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 855780690384781332) (lf 3522861) (lf 3522861))) (node (node (lf 10773096719422698307588) (lf 8486529180390187106332) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270277) (lf 1026926275271098432) (lf 14564270277) (lf 14564270277)) (node (lf 16577847527) (lf 630578715964833800) (lf 16577847527) (lf 16577847527)) (node (lf 3539301) (lf 8191327228716233981974) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900799099506311300) (lf 136348502523944) (lf 7305766433879904206896) (lf 900799099506311300)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 9150593984532266614870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958565) (lf 7969876220142187741192) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 1008922873824018516) (lf 8781650096957661364312) (lf 5436219409)) (node (lf 16711622839) (lf 8412616117599299239990) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 137999849668628) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529))) (node (node (lf 14765236364) (lf 136349911810076) (lf 14765236364) (lf 14765236364)) (node (lf 117111747289221) (lf 15301640282) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510288977) (lf 138000118448170) (lf 6510288977) (lf 6510288977)) (node (lf 3440961) (lf 999903577189629972) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120685952419553286) (lf 954863182198259752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 963880277460566088) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711999689) (lf 101164196724744) (lf 16711999689) (lf 16711999689)) (node (lf 3391859) (lf 7969759141945038684196) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 7453250308979743342630) (lf 1204357)) (node (lf 10994736874783047434250) (lf 1035933474257109032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062962225558880396) (lf 8486457149184428113996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315497005) (lf 8781325793804024987656) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098436) (lf 12885426187) (lf 972885284000301124) (lf 81000834017453136398098436)) (node (lf 12953460881) (lf 8265060173910305767468) (lf 12953460881) (lf 12953460881)) (node (lf 122610110882003) (lf 137999716098084) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 747674506507747340) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5704425491) (lf 10469310492) (lf 5704425491) (lf 5704425491)) (node (lf 1441187619047702576) (lf 1116992771199811638) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955625001034) (lf 1130514567211335702) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195163) (lf 855766396733407252) (lf 3195163) (lf 3195163))) (node (node (lf 532511) (lf 7822338307344378200092) (lf 532511) (lf 532511)) (node (lf 127008023060679) (lf 8486403099391829803072) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 138004682702958) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 738672807629848598) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 918820095219302428) (lf 7453340380972290916390) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 1117004865827602472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 8486529206778466173004) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 747672310303211528) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 16643981323) (lf 7969876249829001691198) (lf 647199)) (node (lf 1499191) (lf 94565114265644) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1130500272620437512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1941725) (lf 7231799293808627335180) (lf 1941725) (lf 1941725))) (node (node (lf 5972877321) (lf 7822194192156302082076) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 112163608428616) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 1130534358689366042) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 765702099425329172) (lf 3408169) (lf 3408169))) (node (node (lf 11208532131) (lf 8265105201110486532124) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 8412679173491640680512) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808365607) (lf 1130525565549002822) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277151) (lf 7305766419586253045782) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 109960223064104) (lf 999900283755282474) (lf 188423)) (node (lf 7449485359) (lf 7084369473998944649260) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 101164197216264) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 109960223211592) (lf 8781623064364780814404) (lf 1695919)) (node (lf 135802102669463) (lf 12214681654) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 1130496974353940492) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 7969732107153134878732) (lf 3195139) (lf 3195139))) (node (node (lf 85772310036618) (lf 819740901202378780) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926681079912863791333380) (lf 117661971955796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025162911) (lf 1130512369261789222) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309873) (lf 972874282441244692) (lf 3309873) (lf 3309873))) (node (node (lf 15369281699) (lf 819749693805658152) (lf 15369281699) (lf 15369281699)) (node (lf 972888033719779464) (lf 7896125307828606435400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781927) (lf 6124949611188743929864) (lf 16577781927) (lf 16577781927)) (node (lf 3457383) (lf 7453250302382673575962) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109960827576452) (lf 918828891043889196) (lf 7453367408067613327408) (lf 109960827576452)) (node (lf 16040583343) (lf 7527136367765052981292) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 123152416637018) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147495) (lf 7969885227341442498568) (lf 8121147495) (lf 8121147495))) (node (node (lf 96766755176584) (lf 1008923973335646294) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362575917) (lf 8412634131997808754742) (lf 4362575917) (lf 4362575917)) (node (lf 123709622493385) (lf 138001460477972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 999900281742016524) (lf 3195149) (lf 3195149))) (node (node (lf 516127) (lf 7896071240443822080028) (lf 516127) (lf 516127)) (node (lf 7822338331541218279556) (lf 125359358771296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942040) (lf 138001058758704) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 909835981346619412) (lf 3195205) (lf 3195205))) (node (node (lf 1035923583015338118) (lf 12885426216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263322349706) (lf 9150548940839411433544) (lf 113263322349706) (lf 113263322349706)) (node (lf 2040009) (lf 74772159561736) (lf 2040009) (lf 2040009)) (node (lf 3424633) (lf 855785095276511268) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 7453340379872779288612) (lf 548869)) (node (lf 22542605918217) (lf 15033172008) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 8486511190180933402696) (lf 44535388921869) (lf 44535388921869)) (node (lf 58830516477995) (lf 6124994647185017716744) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 94567328989228) (lf 7969903263730184568880) (lf 614411)) (node (lf 35737416572945) (lf 8412580083304722071596) (lf 35737416572945) (lf 35737416572945)) (node (lf 120960776315076) (lf 1117019159478976602) (lf 120960776315076) (lf 120960776315076)) (node (lf 974903) (lf 8191264170624869285896) (lf 974903) (lf 974903))) (node (node (lf 1812127763) (lf 1117010364392734806) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893667069982) (lf 8265096208204882935862) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008925627905638600) (lf 138003608223764) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211535) (lf 7969849200743446724620) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 864776897476165660) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 15301689444) (lf 1630279) (lf 1630279)) (node (lf 140752589652184) (lf 1130514568956166192) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260743) (lf 111056043720724) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 9060024331) (lf 7969786164642314584102) (lf 1597575)) (node (lf 1417261) (lf 963880277192015912) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 8412679180088710447180) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 6493992579054663139336) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 15033171975) (lf 999907981276201030) (lf 112711552835717)) (node (lf 1499315) (lf 8265096202707324796972) (lf 1499315) (lf 1499315)) (node (lf 122610110881943) (lf 138002266234954) (lf 122610110881943) (lf 122610110881943)) (node (lf 16711884985) (lf 882782497342128140) (lf 16711884985) (lf 16711884985))) (node (node (lf 118209782145171) (lf 85767947091996) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922744) (lf 1116992771199942710) (lf 140750441922744) (lf 140750441922744)) (node (lf 1810525) (lf 1130494776270176282) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 972859988789870612) (lf 3277089) (lf 3277089))) (node (node (lf 532497) (lf 8486421093999130017820) (lf 532497) (lf 532497)) (node (lf 8486466154191170060422) (lf 8412634137495366893632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134604253569890156580) (lf 1130522266477199422) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391829) (lf 6494019608349008805910) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 1026906486276390940) (lf 7969876236634862157862) (lf 4630683653)) (node (lf 130304007577741) (lf 1117010363385823272) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 8265105231896812109908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941681) (lf 7453250292487068925960) (lf 1941681) (lf 1941681))) (node (node (lf 1302673) (lf 963875879145439243) (lf 7969903271426765963326) (lf 1302673)) (node (lf 65424633159703) (lf 9150611975841031946284) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 909801899371872264) (lf 1777753) (lf 1777753)) (node (lf 210014640652382) (lf 6272586616372495335436) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1261056275651919880) (lf 774704904928591900) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14161633475) (lf 125357748158536) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 1130507971080994852) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 101166210138132) (lf 3195179) (lf 3195179))) (node (node (lf 12013854883) (lf 1035913683048022044) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039078920) (lf 1035933474257322048) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 65427854647335) (lf 1130534361910591562) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490145) (lf 7453367393773962166294) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 6040125447) (lf 7453376411968333201450) (lf 1368199)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1117009263874359380) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 7453340364479616499720) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 109960491778120) (lf 1071965570347958342) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 1130514566540247052) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 7453250294686092181516) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 116558702215196) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 14227947604) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 1130534359494672422) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522871) (lf 118759604551700) (lf 3522871) (lf 3522871))) (node (node (lf 1026915284114751620) (lf 954857684640038952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 9150503904843137646664) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143297191) (lf 630578719991365640) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506539) (lf 7453376403172240179226) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 891802891542118436) (lf 548875)) (node (lf 1333088032240467976) (lf 16643981352) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947084) (lf 9150611991234194735176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164155175485482) (lf 7010438362724686807048) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1663115) (lf 900819990092513334) (lf 882809992917844030) (lf 1663115)) (node (lf 11215908654132681310224) (lf 7822320301741961707564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106488855) (lf 1035951066711900256) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 1071931485487497224) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 123154631311456) (lf 5570256915) (lf 5570256915)) (node (lf 105565935550622) (lf 963870381855916086) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117015867454554312) (lf 1130494776001740822) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326223) (lf 7453376395475658784780) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 7896107269240841109532) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 16643981418) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 1130534360165761072) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 118753162035220) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 774704906874748956) (lf 909828290939273254) (lf 1335443)) (node (lf 59926672416811) (lf 1117002666804314152) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 1026932871938129996) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833871) (lf 7969732104954111623176) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046280383705464964) (lf 15301959780) (lf 130854232637520) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 9150539918246993887276) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 74774642589704) (lf 122609976631495) (lf 122609976631495)) (node (lf 761917) (lf 972854491231715340) (lf 761917) (lf 761917))) (node (node (lf 963870385950048390) (lf 85769020833820) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4765294659) (lf 117660629778496) (lf 4765294659) (lf 4765294659)) (node (lf 6241869853) (lf 1130507970409906202) (lf 6241869853) (lf 6241869853)) (node (lf 3227941) (lf 101165404733460) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 954848888949997596) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 954868680159297600) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789605) (lf 138001863278660) (lf 15369789605) (lf 15369789605)) (node (lf 3408215) (lf 7969786155846221561878) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 85769020735499) (lf 7969903258232626429990) (lf 13221568645)) (node (lf 1062946280693907596) (lf 1026943867054456872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292552) (lf 1008922871206723668) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958547) (lf 7453277314084833198088) (lf 958547) (lf 958547))) (node (node (lf 1433739) (lf 105560230330379) (lf 8781623061066245931070) (lf 1433739)) (node (lf 11437512784544503480342) (lf 112162400469046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401685) (lf 1130525561388253192) (lf 5973401685) (lf 5973401685)) (node (lf 17249018081) (lf 7305604284502109274124) (lf 17249018081) (lf 17249018081))) (node (node (lf 50029859659795) (lf 7379517370382741323804) (lf 50029859659795) (lf 50029859659795)) (node (lf 55530505150531) (lf 117661435084876) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338139) (lf 1130525563267301412) (lf 6510338139) (lf 6510338139)) (node (lf 3326251) (lf 972868784883023892) (lf 3326251) (lf 3326251))) (node (node (lf 1351717) (lf 8486511165991677591580) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 8486511185782886891584) (lf 14564270279) (lf 14564270279)) (node (lf 16040911075) (lf 1130525566756962392) (lf 16040911075) (lf 16040911075)) (node (lf 3424613) (lf 8191246163922941165590) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4899282953) (lf 126450682626059) (lf 855785096081817648) (lf 4899282953)) (node (lf 12819243183) (lf 11543461932) (lf 12819243183) (lf 12819243183)) (node (lf 963886882651390098) (lf 1117010363385856086) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1728691) (lf 7305793433487435923464) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 112157300195339) (lf 8191327257303536304202) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 7896107283534492270646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 137998775795732) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 7453277316283856453644) (lf 3547567) (lf 3547567))) (node (node (lf 14765236378) (lf 125354795368476) (lf 14765236378) (lf 14765236378)) (node (lf 125908377215173) (lf 125358687682646) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 1130511270018580522) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 909831583300042772) (lf 3350935) (lf 3350935))) (node (node (lf 56628003266595) (lf 12214255656) (lf 56628003266595) (lf 56628003266595)) (node (lf 99740291233317385788735498) (lf 8486457146985404858440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504023753) (lf 738665108095533064) (lf 15504023753) (lf 15504023753)) (node (lf 3342703) (lf 7453232293481722200100) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 8191327236412815376420) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 105559156588584) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 954875277229064268) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 675614716265152520) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 1026920779659116598) (lf 891820490707484740) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 9150485875051465343020) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 137997837049864) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 675616911396077580) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1117018060974129252) (lf 12013756563) (lf 12013756563)) (node (lf 35738356260913) (lf 1026920777310224438) (lf 35738356260913) (lf 35738356260913)) (node (lf 52232909905947) (lf 1130507970141470742) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326231) (lf 747680004065902612) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 8486403079600620503068) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 900825484630753344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 16845832272) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 6493992586751244533782) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 900805696441352220) (lf 1071957877524906022) (lf 1089541)) (node (lf 26941055082509) (lf 1026932871938015272) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8412724216084984234060) (lf 7449731143) (lf 7449731143)) (node (lf 7449927759) (lf 7231871349203642138632) (lf 7449927759) (lf 7449927759))) (node (node (lf 647185) (lf 868359) (lf 7305793463174249873470) (lf 647185)) (node (lf 12349489316) (lf 1008900880974168108) (lf 12349489316) (lf 12349489316)) (node (lf 122609976533143) (lf 1130493675550572552) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056413) (lf 6272568601973985820684) (lf 2056413) (lf 2056413))) (node (node (lf 1543675913) (lf 7084324429206577840156) (lf 1543675913) (lf 1543675913)) (node (lf 6644359235) (lf 126456722931776) (lf 6644359235) (lf 6644359235)) (node (lf 6241820749) (lf 137999044706330) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 909811792090447892) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 954848890023739420) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453641) (lf 9150539929242110165056) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1130514570432561222) (lf 15369543845) (lf 15369543845)) (node (lf 3440987) (lf 972878684648833046) (lf 3440987) (lf 3440987)))) (node (node (node (lf 882795696314450053) (lf 1105960) (lf 7453277332776530870314) (lf 882795696314450053)) (node (lf 3288719403) (lf 1117018059967332392) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 8412724220483030745172) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 882806691161735176) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 918844284206678088) (lf 7969903274725300846660) (lf 1695879)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1130488178260787212) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 7010501415318493364236) (lf 17248821441) (lf 17248821441))) (node (node (lf 10404368998033136959498) (lf 819740900128636956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734143692805) (lf 126457528238156) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376087583) (lf 138001058676774) (lf 6376087583) (lf 6376087583)) (node (lf 3178801) (lf 891809487940616212) (lf 3178801) (lf 3178801))) (node (node (lf 88255274378863047984037892) (lf 1026906484061798428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 9150611986836148224064) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 5534653800828964536328) (lf 16040911047) (lf 16040911047)) (node (lf 3359079) (lf 7453223280784909303834) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 819749699241558060) (lf 7453340386469849055280) (lf 900799099506311300)) (node (lf 16040452267) (lf 11543593004) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 9150611998930776129622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958549) (lf 8191237149027105013768) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 1035944471588290644) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 900819988146356278) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 138000118136852) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227913) (lf 891813890684928012) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 7379562406379015110684) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 15435874394) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 1130522265135022122) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 891820483057057812) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120685952352403462) (lf 100061598367784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 8265105225299742343240) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040037) (lf 882780298318872584) (lf 2040037) (lf 2040037)) (node (lf 3252619) (lf 7305703376888051138596) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 7969759143044550311974) (lf 1335429)) (node (lf 783720904639398026) (lf 105560230330408) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097464460) (lf 954875278302806092) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941733) (lf 7453178234893030866952) (lf 1941733) (lf 1941733))) (node (node (lf 95118293082253) (lf 13691347020) (lf 999906881764573252) (lf 95118293082253)) (node (lf 864788446912544912) (lf 8412634126500250615852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748167) (lf 137999850315814) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161204) (lf 765688905285664780) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5704491029) (lf 864776894657396764) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389105) (lf 8412724203990356328502) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287955625000986) (lf 137998776270870) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244315) (lf 882787994900283412) (lf 3244315) (lf 3244315))) (node (node (lf 532509) (lf 7896125283639350624284) (lf 532509) (lf 532509)) (node (lf 127008023044291) (lf 900825485704495168) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930162274341) (lf 1130511271360757822) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211601) (lf 828753600967917590) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 855775194034716710) (lf 1409392645)) (node (lf 97318390292645) (lf 116554273030184) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1026932872340865100) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 7969741112153366380552) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 16644137080) (lf 7453376422963449479230) (lf 647215)) (node (lf 34638307680295) (lf 1116987273641672748) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571222) (lf 138001058430984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754267504860) (lf 7453160222693544607756) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 172041) (lf 7895981168451274506268) (lf 172041) (lf 172041)) (node (lf 15235326147) (lf 116561655005256) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 1130494776941264932) (lf 15101305037) (lf 15101305037)) (node (lf 3424553) (lf 792723697592205332) (lf 3424553) (lf 3424553))) (node (node (lf 11476967587) (lf 963856089278496796) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 963875880487796800) (lf 48933166948361) (lf 48933166948361)) (node (lf 56631493189671) (lf 1130534361642156102) (lf 56631493189671) (lf 56631493189671)) (node (lf 3318163) (lf 7453340372176197894166) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 109955994943499) (lf 7453340383171314171946) (lf 319495)) (node (lf 3154468903) (lf 7379517379178834346028) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 972878683709308936) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 1008916276754251848) (lf 909835981749305414) (lf 7600842271574581133446)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 792710508083281932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 828753600296828940) (lf 3219847) (lf 3219847))) (node (node (lf 86871821664394) (lf 9150404801462079504412) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342723) (lf 14227816532) (lf 112713432342723) (lf 112713432342723)) (node (lf 123160269340878) (lf 1130514568285077542) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326257) (lf 104465953177620) (lf 3326257) (lf 3326257))) (node (node (lf 11611185285) (lf 11543085096) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 8265060189303468556360) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 6272523563778688778248) (lf 15503777959) (lf 15503777959)) (node (lf 3539303) (lf 7453277323980437848090) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1138699) (lf 918828891312324652) (lf 882802289357127728) (lf 1138699)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 990910679573217476) (lf 1117015860944044122) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1008923970718318603) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 8486421108292781178934) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930389) (lf 138001997414420) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 7231979437793722482700) (lf 3244301) (lf 3244301))) (node (node (lf 778271) (lf 864776896402423836) (lf 778271) (lf 778271)) (node (lf 8412634141899923931268) (lf 126458870415456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709958095064) (lf 1130507971886301232) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227973) (lf 108857020432404) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 13422362664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1008916274136957000) (lf 1679437) (lf 1679437)) (node (lf 136354878750920) (lf 972852292208459784) (lf 136354878750920) (lf 136354878750920)) (node (lf 3449251) (lf 909828290805055524) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p38623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35cc078825d0106041c004c4390a32002214bc6b5156247d4044830f052e09e46ce824d23b307141124d9d852e36748e2c31f05aa0c3214bc30f1aa247d414b8d67238a081c8fd51c5a38a47628f0c2bd062a47e28ecc30f1aa2359c0d7805f23ea022414b8ab123c2363c13782411af6021412f91fd23b20c4c18882bd063e07c439a87f723ca1c2406f84250181476655891f5048235ec12f808500be065c6e991af01821c24371873523820af48ec51fda3ea0a5c07591fb99a2012c89b51d9a3b20c328f0c30f1aa2359c0d791f501122ac411386b504fe093413a8225005e477469e808323c203c48ea51e184ea47d40448225004a0a5c21291af01be065c6e951d584b2017c06091bd0e120c54371830d0e6a0af40f8430fa3ea0a5c5588227048609140288d7b1b1e021412b91d501a605dc0cb81931ba6348c8d7805d01e2030438486e30e6a0c3c6b391e1237a470418a82bd06194786104807319a146d68da8730861f019c13c81bd061e07ea8ead1e101aa475466891f500a20a5c03951f98512454c0f851f7900e1cc28f0d1f51562091402882970d660c4419591e1226e33428fad1f50326348c09a8d08a3eb2ac48db826f23b20c428f9c8090e3946de35a824f04a6023413a91ee852f2ac435a80c3018e03241888297236e093c8f8c25323df06fc11251b79562031c0648311052e363c18a91a90196030c11386b3014603dc1fc8dcd065633446e391c505aa016c0438d6704b208248db512b87fe455c20a8dbf1b6a37340308429065e0ebc8f58dd3087a15942b4856b091244aa8f6c8070f0147ae2148061030a030438287090db61b8c3ce878508a215341c7479781821c74373c8090e0d00260a9871d0e421b7c37387070f2e030400483e895632ac46ce51e98e421fac3cb51a18d6646828dcc0c123721c920adc08b02b5479e359830d062609bc19551e58cd21974032806705da46aa8f1c0c7053d47868f0819323bd478618982d723bf04e469151dd831e466a8eac13f1a111cde38987eb0e6d46d640386f295632ac406a91d4956346d41798ab1239235ec35b8311018e03340c7829f1b1e08a41168d5119da01440b780aaa3ab46d416b8d23156247246bd80c904de363c114822d1aa233b40288d0900e604dc66851b5956247246bd830d235246ac18f8d8f045208b46a88ced00a23424039813f19a12ac655891d51b3a0bcc8d5831313be03248da51d5956247741884ab1a3aa2ac28eec9df019203548dac27904de359c6c78209040a33446a8804d00e52ac6333865d032e064c0c78dd31a4646d46e391571b7e131424a8ab0a3b7206c3f951d9863e36728e4c08d239144fe047913ea3af1ba439c51d58d6e1acc333865d032e064c0c78dd31a7a154c2a785191b8e455c26285831565474e0258072a3a320748e7c80f0fc1473616b812aa3971ce406086e90e19472613a8220a38f0f5c8d251c582ee05e40bd8d3d1a46470e04591bea38306cc0f851bf8222057a8dec289237703043ab91b9900e1c128dbc0f505121d5c36d87050182109c21491aca36b34f428c8a6ea36703cc6e651b182c634228d7c435086246b66df91571b8d46ae06980d5062546a606380c90625469e0de81faa34b018c03c51a380ce09e40de81fca343032407d919f86560c428cec67b0d92441c87b519b8116057a884c67b22114666333865d074a0e9c22084be861f0b546ce430d861e0364186519784fa18fc8cac0db06211d9e1b4854308fd1bbe3778766a32713d43545191838e072433846a188ea1eac35086ed8dda200a8c7c67d21ed1bc63fc86f11032463633d86ca8d131a241c58498a3170a9c15a51898d220bd4354517b854e45ea8c3c1c10069461623284f50901460e34386caa30311948bfc54509011f0e2bb87a7101e1f0a890c673224145f631086bea2f70bd415a47a98ffe1ea238cc6ed0e311ece40d87b2a2f31ecc40d87f8a2ef12648bac7a50f5b206c3d6516fa2de19c28b9c29d052a037a8b8c6410d7d45be01780310b3545b634684d522d7048c24d51698a8618941b98418a2cf1a1c18282caa2cb19dc265845d08e5458e00e803106f9458604681bf22bf09d410f515d896e12bc08d515b80c603ec039515980c60f6c03c43f586820fd28abc08f08760d041fe51558516454e39888070ead454606380cb0ac9453e3c3914d8fd61c4a8a5c3a5229317442ed8670a28f034406b8034a28b19d42d581c38d621f3c3ff8810838307040e18670a28701a421d83a2a283023c667913f887a0ff289ec44501bd44ee29f841ea273109c22a513780c601ca89ac53f084544ce31486bea263018c07d8076a25f018c896c3d900ed44ae1c7845122531e04261c8070f390fd6047843b07e912f626186610979449e35986b70b0d158e6648519199d157e2b180db0abd4496358831d101a203c3b9512383ca077401a51218d0213b4350511f8cce44762a386bea237147435887b32233206c405511784ee088288ac6730d3e168c889c7fb0f9b203c3e651118d621d4c3f88812a21f18a4886c53f0d7d046608c816ea21719cc33d85e90c56442634f86c9220f1fe4882c81b1031440e33984e90d45440633986810d4143fe2338469006943f687e84d309ae2e6287ecb9509d22eea87dcbc117a613445d050f983da083287bc6730d39) (ReplayFast.packedGroup 6 0x4a7638680c0a53734bc8e18d16a533345494bd1c31a591e9e40787a6a52b19a415a5293844a35b2948cd3d251f1b1469d528d863e34b2945c30515b94a1e8e08305051d485e0459216a50b063c18952178446088401780d92335470e0c691c2a3ab00bc00e81e70571468669486051a690a06140927aa33f031c8d049e98d6a192a48cc04d250d158e2b18cb485030a0413e89190d6609fc8cf428184fa24648e4827f0cba1acc33380db02ee063c0c981970c7e479419592170bce0c3426282bd23aa364c6cd828113d6154c4f44281886a0a041438d151a5a125492ec107241147565418a810aa6366a6a2c25704b2354a187c05d1af235c418781891a89246613f891900fe475413e92830d6e1974333816f24ba019c16a91a9062608040fd80cd032e179c00f84c50156279c4a08933127e048c2a98d20a507064c16b8312a3ab09fc03f827d031e49d24f3c9e719a6058c66b49e782d205946784919a50a4a0c93d827d23921adc3339287003a012c026804f23ba47340b8848501e2279c8f282051231279e67981351a1924668e491d51232279c08f8cf6a50f018c0398079019617cc31f5285a50a4a1c8e6c06503264732943d1c9250a47748f2927b01e24a0c94391d504124a26659813519612ac6558863ea50f1b8c65d51d584fa096402f81b323aa109431f85bb22aa4862942c6690cce4a140c9818f02354a1693d827d24e94a0e93d827d02ee49d2940c17b1a3949d693a8312a4ff05ec0bc8d0aa4fb05dc0bc817b1a52470c688527b84fe49c293cc21924ef03043738746a4eb0bcc1885273809a4562938c6b50d66192a937c1391a3949b68ab926b8272346a92bcd7322ae35c2371c1391a211b6e02f825d01821c2437187350e0a1b6c3ab9256a4d3023413a8221044a089c0d691d4a4af495c8e05267836617140fb52658182498e90391c0a4c31fdc39a525f840a082465b4d41846e08b46a05253803a466a909c7f70ded212e6649157198901fe14b825d0012494c03f925f00ca064c16b830d06260c5406780dd04ea354c09591c31a4e05e492a86b700620ff467a816f1abe058c302884b1392030428c87051aca1b6c2b287250ad606aa03fc07f010602146938d53031e484a929c0e101da32e40319252a4bf002492ecd0f026a33d292dc6051abd496607b8072a4af0af41868315051d495621984371abe455c6ae520980ba03049048124a4a703b40738cb923a6336a928c0db0625493e8ab8db8a49b357c2e28db68dfb202437e51bba3760a2a925c2bd238149266938d350b8a455c69951198cb61ac488c87f28e8b1d1410e52478d96491635891191031490e88287caa48336e491c8dcaa3b7168c32d91db0f9548fe02880aaa47b20243a35207a40e1cd291dc05f243148e6220920aa46f05e40b280c1013248d638288070df548ce02980aea463022402580aaa45f1adc0258172a45b00e4374807103e61bcc00a86db0f020e42915c433086e36da8fdc78b0dd70304375870e8dd31cc439c86db0dd21bcc3c491faa4531b8c913c7090181489606087050e121b6c37186f30f0a47ee8fd8070a4471fdc3c252218486088290fc7390f7e1e2290ec05f00c2357290dc1ad044948660d981f2a42f1acc334865d05da0cac1865215866612541cb5213a33609d4908c02f0449483e02f81f1238206b46b4920d84ea08928dfc08902f205ec69591bf1a25482e25b8568a40b10cc21b92039b0e455c6c151f58c0a0ccc28c83ee9b3b455c6de430f81fe041c8ee8d2880130a5c004830f0d660cac18682e11a2a04d467d4d7d9a66455c69a4ab1884a480236fc09705121bf44048758861f46dc8e4827900ce1adc16a830d23520c4c0fd8315019a036c0bb8197031e007c01981ad037a05c41fe830f0dbe34ac6708d431ad236346c381650a3208c44a046df80ba2ac46be86df045208b466c4d7d80ba352c6be8d9c95631adc0b88cdd1a8234a46b98d79046e059428c8940861f064c06691c923ea3442004c27900ce00240de830f001209e4558920303264814028806700e5482638892078fee1c22902cd15027232fa901c2790d66467a900c0c10e1a0a343aec6e90eb947fe0c081851a4147ee0038390a3d3181468e51e58106021469451d981ea03b46654009801209e4033866923ca07ea6a2c4950249221613c8067061f0b540fd40098d6a09e404491d9049a0a5c00f802f006647744428d45018e036c0bb8197015e02ac1fe83ff02c200240c9830e801300bc8ee81ad003e019c042826323f601740048d7d1a5636346c381070872146430283ed23d2054a8fec7eb0e4135f610582290dbe01cc66446df84c60214219860504321d1c36f870701e20302004cd431a4a353c6a5810701e200226a2c27900ce0c4c16a8ab100e635146be820b197d47ee35a827923b209348fa831305aa0b8468a51f5805e477401980db032e064c1fe8d131a1a342c68e8d210452181428c8abc861f0c3c6884885852e19a444291e585aa0aca558c6b3018e467a442c02f23ba00cc00f86b504f202248ec824d061a46a41898315015e02ac06d8177032e064c1ff816107fa2ac46898d111a4234346858d1d04ba021407884390a3208a444291bc956301741878ab11b3b098c0428d871a96371411480f1087246f2558c60514190c3e6b48d291af2)) (q (ReplayFast.packedGroup 6 0x34ec041817701b6033402d80c10e0e1c2440487f70e8e1e1410e86051b8a455c1fe8dbd065a0cec2e293091b654c769628d3b010605dc06d80d901a6033402d8225006606b40df83fd1a9e3714103803b08664cd406085bb0b8a1c146de880726514c5e07592f303264c5c9979339263a03649a28209040e33e29a2c43902ee016c04180c10e0a201c3ab81930d8a03640668d6d1afe08849a1c22705154ce69798193258a1b14697532fa5e6064c98b8439258a05dc04293391a4e34bc695820906364cba98bc43901d64b140bb80db019a016c98b92c71a4e4d0c8f28d2923420304302915707fa1c249248d33065a0cec3fb8d310f0a4c229a1d2c502ee036c06c80d3019a016c11292e725b200cc0d68cd71a4a020401c820701824cd438285bb0b8a201c69993298de64ca298bc43901d605dc02d808301824ce438288070df64bcc0c986c5010603640668d6d04424b9c113931719c54d063628d6ca67303ac99c533f8b8a4c2299cd2f3019a036c0c9843902ee016c04180c126720fe41ff91570e0a201c3ce86c51b4a36842b983b708a14ce636293391b454cf616282bf22314cee1d583a5079e12fa979c139258a342c3178d21019a036c06c92f31a22089401983fd1a3a146468781bf1a1a081c35b86b31a3e160c2b98a48a66b472c0f952f3827218bc69092f31a1e47bc9628d0b010605dc06d80d900b6097c99a8d230c7e16ec99d81f30e721efc38680c101de347a99dc2090c8a344a99ac1391a1e097c3178d2125e64b1468593351a3a4ce628c93378c0a2de299ad2c51a16020c0bb80db019a016c8ab83fd1a360cb419d85c51a320ecc1c887850fee1c2490dc0eb018118be09c86690cba065c0ca82f11a1e18bc1048d130c8a348c90d81ed266718b456e521b82720654687862f0412344c32292c51a16065c68b82071a1a4b6468891ef01060994075817700b6486c961cd230cca197410e8b8b0e8e17a440491570e0e347421980c0a437065409c8d0f0c5e082468986451a464b1468581971a2e081c68692d91a22020c13280eb02ee036c066805b0c0a18cc68e80c122ae0ff43848d1f1a360cb43fb83b7258518be09c81951a1e065c68b86690cba0bc4317831b25164c7c689933323de4b14685808304ca03ac0bb805b24361ce43df870d01820f9421b926d1a39486e132876b860a07c2317c139032a343c8f792c51a16020c0cb8d1704ca03ac0bb80db01b2016c3b581f30b7618bc31f8d131a46171468d91571a3a10cc06087050e0e201c40486fb0e8e486c6888605043918be8f792c51a16020c075817700b61acc13f832916724cb4691862f265d47be06c80cd035a06cc1128d108ed7016c09c8195032e345c68780eb0ed6099439888070eae4cd414791eea66b065409c80eb258a342c0418d0f032e345c132817700b61ce43df870d01821cd43fb87490e02486c68881b3043a18cc999c6451a45486e96281951a16020c07580d9019a08849738227262e33523b5c26502ee486c39a87f70ed60c1a998d15303e94cbe133805b01da4be2996c25901b6036431f85bb03e6454e8a9828ea6570a648e45329874a0eb40385327901e4c963fa865aa64706cc1138216a64315ac22b4ad3860a2b4a98fc30515a94c763628d58a527036406681ad03664a4a98dc4890ad6157a98bc039262d4c662dd863ea62f059404b53159af64b646a848ff8d6e19743598667010a021c6b9925722ae125426285831aea15cc47f531384c2095c6bf531181b6036421784331b7a374c2f3c5e70c7d4c3e3028dc4a61b09a46bd530b86360a3a984c3b307214c1e2dd81fca60b15cc22b530381b60364980c5d90c7d486e06c80cd238207c490d8d10a5ff10e48d75207a40e07d297ec6c51af54bee3f5876ca5f3030497bc705100e1d5c14752f5844e0a7a979c431086a34748ab8d1aa5cb10c406051ef9afe0b0c6894d4384de4a12373c01701821b9c36e4d058f7e1d3267dc13f19f533e66a18d69011a47ba677d2e5041233bc09f8cf899e70b5c9524cef827e33cc03786b70cce04e40a28cef1a0a470c0b7923f13ce258c4b583d50cf612143508966a5b306fc96c4cf3a5ca081c67952f182fa4b762b992dca5df201c3ce8456a5db01940ca84a702591dfe3fb877ea5d719146aa52e98ede1e2a973c08904820882972c13f19e94b8e91a80c0a5c3202496fc70701814b7621584c38182115c2618704a5b7023495a52d9811a08fc1114885837a221296bc13719f54b5629484630a9a147a8d3c067234d4b4e0c7826f06214b46951820d0e822002951c67325454b3e67c81371a254b3635a825304a24b2e1358224a5931fac3a552c799e24b168e1813f256f04e46774cf1a56e33c2961c78507214b063d1876f0e054afe3a687bf0e014aee07c8245053d48fe04480f9048a48fa95bd2bb1a4a04fc65a8063256e013492c92bd93ce25ca375c6eb0f454aee33492b9839e0ae295bc0630d6e05cc9179258a56b07141398224a56734843628d22a56309b40fd52af8d3e4ab635887fb101e20323a0c7f10e814aae3348073009a0ae2954c01d009605d40ae51b9a37206aa953c5d709891a86339845f09ce14ac35046ed8dda1eaa8d3c26d234d4a9618f830ca54719ec34f407f80fe3552950c66905714a7e40e87b5901e1ed23fec7ff0ff9) (q (ReplayFast.packedGroup 6 0x4ad413b8225076e357c0df82651a964bce060820700764ade384921300e147d62f38db899ff374c24a8d228c5f4dfc6e3419981d618bc96280db01b2066467f8d3322ae179c9b24d079a46041c0ab4cff9a0e0664962862f25b647940bb80db01b2016c9888197032a4adc9798cff23ea455c0aa871d10121c1c9b880c099ff4bcc988819503324d6c67f534b885a493a67fd34b25e6036406d862f03324c440cb92b7032a341c96292db23ca05dc02d80c10e0e202438e87470f2646c467f91570272345c68e935307dd4d2e9af93118c5e4b6c98892f301b2036c0cc92b7052e098c9a59379a38a35aa988d2f30c5e4d2c0cc93111a0e4b1496d91e502ee016c0609379238a064c68a53798e0e202438e91e502ee05549c091b126f233fc5bc9157261f1b149875381a6ea35b2387c70f01814dfe3628dc4a6d314bc30285190a364d4c10d821d07d632ac360830126d14dee69085191a394dce6e98519235947a66df86c51b79341e0cc862f01b603646838197032a4adc8f491f522ae179c9b8c13926bb348c2198d1ca3eb06548fa52b7a56e09841318da10bce36aa95bd2db1ada35c42f3930ca3d34adc683819503324b1431792db23ca05dc06d80d900b6030438388090e3a1d1c9ae91570bce4d7c0a88011020e08748f48d22a6bb346c0838150a6b74d6c2168433249e49ba9add1ad084e37329a3d30d26b94ade95b8d0699ff058c67f4d079a0e4d1c9abc1391a414d1e683851923ea455c93751f5833249aa683c62f03324c4496d8635258a47940bb805b0326346413080c11a0e1c1c404871d0e8e4bcc0a88011043a47d46de8dd322ae4c3a8fac19923e94c4606d80d9268e4bfc6de9311269d4d1e2f38dbd085636e2683c19903264bcc9a381631a0d4d1e68c91f58a321b148d64d199b4236a48ab85191b4518d692b85191af10666962862f25b647940bb805b25e64d6c0cc8d3d1a524dcc13180c083334dec8fa937126b64bcc962862f25b647940bb805b1a324d1c060937f070e197433384c5033218d414b5347a3ea4dc49a592c50c5e4b6c8f281770e0e202438e8153020e4d5c68b4d19a3ea4dc49ad92f3258a18bc96d91e502ee016c68c80c1268e4dfe0cb935d9ada098c6d553478c5e4b6c9628199052e098c3714d19a6e234642a58197268d346609c91f526b618bc06d80d901a6033469085191a3a0ff49ae833b1a3147d69b8935b25e64b1431792db23ca05dc02d812103264c746b68dab04c6030438388090f264dfc8fa8da2a6ff4b1431792db23ca4d6c0bb805b26e24bcc6d58d6d04c6030406d80d901a603349bec3fd26ba0cec6cf463584c634446bc84950c6a31b29bdd37b03264d2c31791c51a2b04e468a537ba6e24de60b18cfca6e34d6c97992c50c5e4b6c8f2817700b64c34060937126e54ace8f28157020e4aca9bad3511af54dce9ad92f30c5e4b1406d80d901a603349b283fd26ba0cec69853718c5e4b6c979937126e635ea9b8d375258a18bc96d91e526b605dc02d92f3261a030438388090e8e1c740a880130022085c1139371076e340e0818d02a6ef0ffc0d08450a6eb4dd495bc19502c64ada9bad2f302c634243628d06a6e74d7c9a85371a58a18bc96d91e526b605dc02d92f3261a030438587eb0eda1c243fb87852696031c06c80d307224dbe2dd936d84020a7c15e8315060d4dae00f81fca6d306ec0dc861d22314d9e24a8d1ca6cb18bc96d92c526c74b1c9b0d1a11a790fbe30283eea6bf18bc96d81950dc54c36130930ca6bb1c243fb8785065a00cc02d83b3260e0e429add2f3086e10d46e9819523bd130e2b984c2a6b347146cd5357a38a34529aac30122314d4e1308013002a055c1f3821ca44b016c91253518d8a35e29a7d1571b894d3624a9208a6971acc35a92f30c954d1e09c931ca45748ac6df842f1b8d4c766d481951a2d4c0e38280c0a5ef0c6c53352f3a60618ba975d31304b635b28d7c0c123761c144038757261635b41148d468c5f1adc359862f25e6064c9758d591aca46bc1948d550636160c6b08573166546be32291aea5d703648d7862f019a016c98e92eb01d64d1c3228d8d06364cb40d681b325ed4d1e97591af0c5e08243228d8ca5ef08946bc52eba5d6036c06c91af0c7e16ec9628177019a016c9a392f701d635f499c8225006606b41fe9335010e34d299cd1e51a5206cc99a4d7d886210d46be52f781d6020c9a3931d25d646bc0bb805b0c8a4d2c99c80c106364bda9a5c0db01b218fc0668431086a4d2418d932d035a06cc1129256a693175c6c15347a35e082432280eb267210ac6c45339a58a46bc9a2808325d605dc02d86eb26714d163228d2aa673036c06c91af0c7e19142eb8d831b1215cc997c3b708ad4c7697580db01b246bc31f85bb25e6064c317813902ee016c94d92931b52020c075932f266a082498e532f886210d46d191571b414bae8d792f303264bac1328259263b19146bf52eba35e4bcc0c98d5904b64baa8d7d2f3032646bc984d30904ce09a46ac53099ace09946d551af81d618bc98491af1ba54c5e01d81d4a35f4b1469e808302ee016c8d780c10e0e202438e80db019a46c40a88155002614646e3915707f20ff46df83ff067636d41d991eb1b994c26075862f262e35949848433086e36766ce8dc4a6134c746bc81b3258a) (ReplayFast.packedGroup 6 0x144c6d1827904de03ac99e45138a32052c289521b891204c2894c22b02961464994422b829614646e3822b1ae6098c97f81850106016c90d814b0a32371c1158d7304c6066438487f70e6a144c6d1831306220af46d992651abd08ae0a585191b8e4bfc0c2808326b608ac894535b81da038c6c392e719cd4cf66af8d870db7082436d53299b8e09d43628da2a253016c04692b5044a357c0128033035a06fc1338d4b0182081c01d8705266a201c2dd9329249936ce02d91c10412365418f8d868a271b146e3422b81ae03440a585191b8e4bfc0c280830332016c95a82251abe00bc0d681bf04ce352c06082070e121fdc39a81f1057a04ac189937b0586368a0a5c5130296023c8ab843f07f20ff46de83ff065a0cec6d9803d0766372c041805b01de10a40a7825504e209ec13e8d8d1aca36a41048183256d053e21480ef0c7e16ec229912925e5052e2898dc50a2a146c655808300b6372c077842702960954138827b04fa09dc6c68d651b5235e410481b303060304383870910121fdc3a38735237608748e0822f0456181c99e414b8a2637146e58427029e052c6bc817926b54e1e104938ea6b718fc2dd85131b8a06649cc8da906264d6c9c39233884e016c1999232a73318fc2dd842701de020c02d826101821c1c38488090fee1c743a3878526a64bcc9c3c5d71b794bce02d9233876e0e420a5c5131b9603bc041819900b61ad404692b5044208946b28227004a06fc06f8d4f0536081c6c6825304b246ec04f814b1239053e2898dc51b96034406584431b7a0ccc1db92f31b52053c6bc9233270e47fa9c7d153238148ce0cc8311076e144c6e280ef0106016c91982571b1a4e2618f8d9aa467109c919535b9b8a109c077808300b61e143fb87090182097c6b2926585c24e220a7c19906260af46e580ef0106016c95a82251aca06b40df8d4f040e00ec03886f3100e1b6400b814f029a4992979c513088636f41db80cb01a2109c077808300b6060c6c08d7904c248ce06087050e0e201c404879d0e8e114c1ff83e30802101c10d8db319d646be11392329b03016c95a82251aca06fc13292f31a9d353602d84352452016c3c2873507220ecc6ad8d81036608240f9451784564462289cd4d04fa095406e80cf0a32144c68c8da31b4a0fe41fe83ff065a4d7a289cd4d04f609c412a80dd019e144c28b8519030a020c02d91af26b6455c1fc83fd07fe0cb419d938f1ac236246dc8daf041203b421a803d07664ade95b80c0a71f0614041805b01de10ac9af80c11b5a1c141de938d900e1e742295385876648929b2c20926694d6e02d8ca71b82361c6af80ef085606cc10480c1266a1c143838709100e20243fb87570e8e1cd4145821d03e2185c115858f267946be6a6827701aa14640c2935a9a9b35340cc86b70d661ad48d793650c7e4e14047915707f20ff4019802700420cec06f8423014603e42c185eb0be6079c9c6938f076e4e461d98daea71f153c5a253859a9a14649c29388a6cb353428c86b70cba1acc3338443087e36dc9c284c526f612542a7858316d946be28c8185010606648d7863f26ca023c1fc938307fa0ffc6ba8d6d24ae009c196831122e64d7c6b485d91a894d960cc8da31b8235cc18880ef0856023495a82211abe0a646c3820924d146be04181490d6e0344212843f1b4637046b980ef256a08946af81bf1a96081c9348d8725ce339c0b88165123935368d7830303321adc35a9365042a09849c7808f22ae10fc1fc83fd0c7e0ffc019802700420cb419d80df0846038405180f90bb217ac0f38d4d24d54e3e9b28261235e14640c2808300b64dec6e0810701de10ac06087050e0e1c2440388090fee1e7438e87470f0a1cd40a8938f0c7e16ec9cc8db70bce357c16181b303ed4e3e6e0842b01de034406b80cb088636dc1db93072722085a9b2c519030a020c9b2938f011e10fc01383fca72f339c12792f7845a4bda8d7c06506060614041819900b61adc35a938f042a09849cb808f22ae10fc1fc83fd01be18fc1ff803300420cb419d80e10846028c07c85d90bd6079c6a68db91aba360c2158209235d35360c2808300b610d49af8d4d1ac2362410391aea72f14640c2808300b63704077842b01821c1438488070fee1e743c293970c7e16ec9cc85d71b6d4e6621580ef00b60edc22b854d07294e5e04185191b8203bc0c2805b0856030438487f70f0a1c1c40487470e3a1c14403879d00ca066406880cb088636dc1db9307042e4e440a880ff00264e561c79393891204b2983c05b035a00540d98391260e357a9c8c1610d6e1ad41139391015602c40298418a72337042158ce7012a153c2284d0182c634029c7c519030a020c9b2938326b74d6c92b53659b8235cc215808d256a089498881ad037e4d929c6cd191a92360c9c5c22905014e2609c937aa70f4a0c6cd52659b96020c21393871af2097c93253879b96109c1ef808302921adc35a92691b1a4b9c675841f02e2101c49153859b4609f49418d94a707023413b8225006610fc1fe536580b636dc6e08d5f1a96110c077842b04ca081c31f85bb26694d6e21a85190106066435b86b52622023c21f83f907fa0ffc019832d0676108c9ad935f1aea09dc112535f810603bc1db91eaa6b7095412d80df044a03e46b4531180b635cc6e080eb011a)))) (q (q (ReplayFast.packedGroup 6 0xccc01c814d829a025a99fc2690106060c02d80c10e121fdc3c281991ae6354c9ac8d712472110499f8d10a6b317149198d74a443052c11c81991b8e4884915923923bd48866bd808d256a359c18193090306020c0cc805b01821c1438488070fee1bcc3c293111b1e08249108dbf24721104691933f8ad2041c1618489241148861999221262b0edc6e65221811a066402d838f00e2122401c803b0ad233b46a880dd24414c4638487f70e6a35ec04692b51ace0c0c984819900b64c541358207035e08940f88025005e0af4161812b1a4508e62228239260309ec9804239833211142b486450c6a08e48959239094616f4973cd77027a3442895cce91b6e44a62138db899d310bc2148dc08c6b096c1328d548473066432284450306020c02d80c10e121fdc3c28735047218d46b8851304ee4c6231ac4450ad212240c18083247216f46a9822b1a2116f613b85d70c7d144e02d8d5d1ae2360c0468277044a08240d681f28473066422285690912016c9888333072e0e3c2dd83b70c7e09dc6ba422b820e0b0c904414b829608ac11c91571b7a144c89488b11b5205e46e9863504c610dc041805b036616f42e2933f266922c68948083030649c48ab912b1ba636f421b826300b6030438288070e121fdc3c287351162019c38388090e8e1e741368dcb19d24bcc2dd81fd035a18b410e4ce9811e0cb41fd83ff08a522c66e982631b7a10dc0cc805b0cca19746b285e9036617140fb88b1072a0af4161848902623482289c14b0456374c11c91571b7a10dc04780831af24ad46b282670b8a33a42898da903064b9a674c22b1af203b4674826b1b194b9e04792b51aca44ac8ab8dbd25ce489499fc2091b1944ae8ab912b1b794b9e8ab8dbd011e09ac6c0912b876e372a11cc22b047244a60778dca995735946e986650cba36f4386c5e90db717145c545c384d64b9a11cc14b0456374c6e28433047236a42898d790c0a170c31acd6526b200222e1c22b0b7a36341048a0c8b7b066413793890621144e041819900b6023495a82751aca08941898267035a06fc15e8d4f040e07c439c87bf0e1a0c5e0bc80c08473052c1158dd30866020c02d818304d2030438388090e3a1d1c3c9823925b635e43029369043a00440a84239829608ac6e984330106060c02d826901821c1c40487471aca08e46bc86050366087211cc22b1aca052c6e984330106060c02d82690182145428d85131b1a0824046826901821c243fb87350e0a201c3ab8cab051e46ec18b8227044606b40df933503e2353c2e185bd057e08e488c4513811a1c1c40486dd0e0a201c37d822b0106016c13592e7044208946758227035a00e41f0d12b012e0f840a6c14d002d08ae0758513029608ac36d91291b56098c97f81850106016c06087050e12201c3fb879d0f0a4cfc0048d190c6a369299fc14b25fe020c0c2851304561b6c8948dab04c6016c06087090fee1e1438288070f3a09b49c2933d9b4a4ca68e28d969a9b00ec03846db8456052c994933d0db603b40778da504de362236dc14b0456144c994933d1b56023c06e83fd06760cb412a915725fe0614041805b01821c243fb8785267e09bc36d8d4d0b8a4e6299fc14b1b56016c68c8d59267e367a99ec08f01ba0ff419d832d04aa455c97f81850106016c99e80c101de4d6e3628dcca67b1b1438487f70f0a4bfc02d8dbf1b6a0ecc2a9838ea65303ac289814b265236ac131822b22ae4bfc0c2808300b603043828709100e1fdc3ce935b267a1b6a9ccc07f1aad4cf639a87850c6a4cf236dcdab1b42357436d8d82a6b7052c97f8083030a144c9948dab04c6016c06087090fee1cd43c28705100e1e74115915726b64e168ab81990c6a4d7e6d08311063e364a9add33d1b7148a66ac922906214cf6131819900b635846d281b30b8a0c4c15e81f6a653052c11585132253061404186c52251499619d80f9084544a689480ef1b9944a613092ff00b603043828709100e1fdc3ce878522ae36fc97f8dcd0c6b016c1db808f0aa6153c1c78451065a0ffc1fd45138332144c31a92db1ada09e418982e10dc518d60a585131b5608ac04792ff030a020c31a912901ba095413a826b07fa34646ac8d7f067617140768209270a367a894c6350296144c6d5822b033233a4894930904ba099c1888d5524530c7c6ab5129811e089401983fb07fe06fc110822722ae4bfc0c2808300b61acc35a80c10e0a201c37d912b22524b9c3254dab852e36aa31ac5130456455c0a592ff030a020c02d8d7b1aa635b4133863519d248a49324635829635ec6a982670c6a08ac04780dd07f20ff41ff832d26514996388819906260af41878d11250635aa289c22b011e144c06e825507f20ff41ff832d24ca4b6c31a9329a6be35d2932c51301ba0954932826b265203b40778d88a653052c1159157011e0ff419d92ff030a020c02d80c10e0a201c37986c525fb016c6b38dbf1b1e36d4104803d076601c2932c14b25f9144e0a58ce90a264b6c97e4ce981da038c0778d751b124b9c674451382960c0c984822b25fe0614041805b01821c1440386fb0d8a144a895c039013544a66748cdb19ca33641db85c5040e4892289c08f010606646bd8221044a089c01981bf07f635441ff912b0076026c676422b8a32052c97f81850106371c11591291ae6) (q (ReplayFast.packedGroup 6 0x191413080830332016c6b08d891b5e06cc104803d076601c437988070db21cc400b91c1020e0af40958d1e8d83052c0cc81bb087a15942b585690912023c1fe833b065a0fe41ff915703ea09840c1808300b603043828709100e1fdc3ce87850d8236b49278dc3877a1142674c08f07fa0cec01383f90d6a09b406f80f922691b0602d8d5b27220e3a0ddc14b033206ec212856919d21b046db92390946370c68e45e784f6179a360c14b037633a42128433084e0f943608dcd1a0309ec68046c183320c0c334865d2436191491586c11ace48e416182f115b9486e18181990cd21974359913924720bc49458329167144e618186b31b060ca488dc31b1671340631f85d71b7106ee0fa82610306052c041819900b6030438388090e3a1d1c3c981bb1a0206e46db9239088234742b484a31b8704f46e14d01837607d4130814b033218042b4848922324c046a68d01045636dc91c8d1ca233066430085691b7e1b04251813d1ba134060a581990c0215942b58569091207d413080830306016c060870710121d1c38288070f3a152c6a681b3043a0f8c1159139193f490468f4c9980b616ec99a820926911b066df92391a4508ae0c180830455180622084451b7d06ee0fa82610106060c02d80c10e121fdc3c2870710121e4c3a3871d0296152c0cc921b0372329c0dd85690912146c28a838e8a370edc6e045158e8e1c740418013002a0cd40a8821d042e14bc1808601223506ee0fa82610106060c02d80c10e0e202438e87470f26486c0dc8c9f00ce18ac38487f70f0a03746e083b7260e085c11392710196037403380830306016c060870b0fd61db438487f70f0a1c1c404871d03764dbc97941bb810634020dcc2610306020c28d851526a618141f5821d1176086c1ff861d002206c40dd81b9044e1b040a881610602025488c8c99193a01440594c9fa4360e1c0fa82610106060c02d80c10e121fdc3c2870710121e4c3a3871d193e49346e092f31a0334040098150993f18ac32e83870cca17a413081830106146c28a93530c0a0fac10e8b8b0436187400881b3037606e42e08151193e4d5290dc14b243648846e39257888a4c02910c1f504c2020c0c1805b01821c243fb87850e0e20243a3871d029606649a9925701ba09ec2b48489262a0e3a90dd22103ea0984041818300b6030438487f70e6a1c1c40487470296152c90d8d5f1b0e06cc104821d042e486430b858f0c12171c3f0c7e1101e4c5e40e86c6a43707d413080830306016c06087090fee1e1438388090e8e1c7438288070f3a1d5c0a59353243635846c492fd84124c2a910c1f504c2020c0c1805b01821c14403879d02960664910826d24ae371c22285651b8215ac997525780ce07d413080830306016c06087090fee1e1438388090e8e1c7438288070f3a052c0cc93531b160edc9198d5b071e16ec1ff83e3080e12249b588bb043615a411380cb088a02bc6765221a44219146e3522183ea0984041818300b6030438487f70f0a1c1c40487470e3a1c14403879d02964d4c90d8d8b04e2373290dc19900b60edc6ad838f07c6122410e8569036611146b34d8b8332016c6bb856909120e5c2dd863f1b9935de2228dcc9ab7016c1db838f263611420fac1830296020c0fa83df1ab635dc9c18d8b269646b26c5c437085237326bbc3df24ae10a46ba4d5b833210f42b48489011e0ff419d832d004e00cc8ab830300b635dc95a9383044a4c2413580c10e0a1c2440387f70de61e1497e8d5b243635726adc05b071e0e5c1d985c51ab535de0cc843d0aca15ac04783fd06760cb41fc83ff07be495c6b78d8b07661e04403879d08a235d20fac14b033208e40fa922b24724dc20fad22104d2060c0a580830332016c06087050e12201c3fb879d0f0a07d496d8d731ac635c491c84411a2215a4251813d1aed362e0cc805b0ad212241c783b71ae9358e19992db00b635d41db872b871e1224990855e83eb4884134818302964cfc0a681f50296060c041872b1a9b06646ae92390882343c2b484a3027a358a395c08d04d2016c0608705100e1d5c0cc872b01aa03742b4921b2472128c6c582091a9a4d0c1114d4d8e121fdc39a8705100e1bcc02d8033035a06fc0f981f10b760b0c8cc8d0d075a35326c5cd8b027a344a90dc08d0e121fdc39a8705100e1d5c134819900b6360c104921b044e088c01781ad03e20af4161812b1a35486e134828a8e5702340cc86b70d6608841128227035a06fc9c48705100e1cac6c18d4904124c5a0fac08d04d2020c0c1805b01821c243fb87350f0a06641c393651abe49346c3820903e607d40d68015057a0b0c11283971a3a035490d53658106016c06087090fee1e140cc833307c235549b280dd0ad212241c783b71ac14d960468705100e1cac1108225044e06b40df8d3f0076082c0ea43e18666023402d80c10e121fdc3c281990b8a48cc1cb84890ad203741128d89035a4d920a6c08d0106016c060814b033209ac96c85c30442089411381ad029a4e6c1f08db6a7371adc359938988824e162b4856519b3128c2c343e18e0e202436e8705100e1bec041805b1a92339401d83e0829b020c02d80c10e0e202436e8705100e1bec66c803b26d2357c66d833302994da602d85c5040e4cd266cc70710121b7438288070df6020c02d8d4b19b2) (ReplayFast.packedGroup 6 0x30438388090e3a05326dac70710121d1c38e8183010646b498893530e0e20243c9871d0306109406580d10296020c8d683e907fe100420381551b6a33b40b080530159493e0a580830026054c0d08456a483060c21280dd01a2020c21f84431b6e357413280c10e0a1c1c40388090df61c743a387931a920fa400393531b5b35c42e1822119ca089c04d4d4984ca032c068808307fe10042038dad19ca170c0298d71264602ba1c6c1830106016c003935300e235c410392d91a910c5e041805b08520edc18b864526120e346d4818501821c1438488070fee1e743c284570aa234321c6c3170c8a4c24214808300b6060c1c680c0a4530fbc203921b9aa6170c66d438d80b610a41db83870c8a1c243fb87851a1a1c1c404871d0e0a201c3ce81830cba19942f48daf0d661adc2c183b708520e3497985c5260a35926d7c6b30d6e160c0a58dd31b0315cc5b9438d8296020c009838d02a6068463d4d0d870e0e3c1ca832d0666365c9268dc6862f0edc214808300b60c5c6d48d59030a19146d593090b8a03043828709100e1fdc3ce878508ae15441ca481999c6170c6b64317876e10a41c3808300b6060c3229309088e030438388090e3a20642448d0d01ae052c0cc83169a1b020c0c1805b01821c1c404871d01ba03440a58149256633fc6c092d9044a125468681ad26d2343a40cc7090fee1e1438388090e3a1c14403879d030603441db84290296020c02d838f065a004c1fd937702a51e2e02d87070e1220243fb871d0f0a06ec1c743f381ae0c5e0968183010603fc0ab41bb8306052c041814d8026055a0a5c0eb03760c5c0a58199029a15942b486b70d6633646dc41bb829a1e2c98081bb00120fca0ddc1bb029a052c0cc85690aca0c5c3c593011b5610b496d848901061adc359826d07e60c4c15e82e102f2161c2518d711a36098c92e478b829606640a686b30d6a1e2c1f9864b0aca15a435b86690cba1acc13783110626161c18f84a705d91e2e18b814d0c8a1e2c12a863f0bae4d2412c8d5c8f170534322831707e61d7e0cc805b04fa0c44189863f062a0af42dd85d726923574104933087e70c5c0a58199029a15a40dd83939b4248e42518d17027a369a18bc14d03760fcc40c8317260200246d2431790320fcc0a681bb0296020c02d83931b5610dc3a2921b062d0e4e40c83f3029a49043c5842f07260ecc28d808f07fa0cec6d74393829a0fcc40c814b033215a424481bb072609f46d24393a482066402d863f0b7636946b08d8924520c441048393062a1d7a920cd6104b236223c5c81907e6052c0cc814d0ad212240dd805b1b4a09f4188863f062a16ec9148d611b120e5c104875f8f160a3c3b7875ea4530cb41998d971b8120661f9814b033205342b2856b0ad212240dd92710d3b0edc214805b103209f42e0838f065a0ccc6cb8da287e706ec1f9869d2679365617083128d3b0fcc1368199029605342b28ce925b615ac2b484890376020c02d8429076e20646d5869d1b4635cc1898263057a0b840bc925d1a391a7602d814d029606642b484890aca15ac1db84290d392066214863f0b7620621f9c14d0376052c041805b0c8a36ac21b83f31b2a1d1418bc7850fee1c2418b4745886e0e1c0cc85690912016c3a2832d0666365c926851b0729365e04783fc9b2b099c6b04745886e06642b4848900b60e5c2e28d6087e706ec0a686451b5610dc0a581990aca15ac2b484890106016c1db874507e636546cb8263062d365602d814d029606642b484890aca15ac0dd86451b560edc6ca4d97870e49342e2808f07fa354c01992ca9b2b10dc40cc5c107290fce21b83870e0a1c2440387f70f3a1e14228838f072a0ffc19683f324991d161db81bb029a19146d58437029606642b2856b0ad2122402d869d86660e3c2e0d2ef0f0105360a586b30d6a1114325819901ba06ec0a5844126be052c22286b30d6a192c0cc80dd037605346d28311063e365a0a6c14b088a1acc35a864b0376052c21e9229029a368c8e28d94829b48a40dd814b088a36ac0a68263076e109406e80d70a96020c02d83330c0a2d2c9208b8b0b8217e42fe8b8703fa2e3c33a81ad231a08743a288190e92201c40d87f70f3a1fe43c284570d3a134c1c75241876e17cc5a552298376052c0a6843d01ba06649148da306220c7c6ca52298296111432e84410cca17a40dd8dab01ba06643028b8b0b8a48a20a6c14b088a1acc35a814d0c95486e12e82671aa905360dd814d25b64de46b6414d8376052c2228dab087a110421280dd01a2020c0cc805b0cca19742f4921b244205342e18d5304ce4d6493e91fa829b05e40a652218d6e1ad40488407083e44e290dcd731b46088414c8310a2732d643168b56829b06ec0a584451b5610f42128cdd19b6099c0a641bb81d606ea680c2c30e1b181456e46d9888236e2360c06704da037a0facdc11b9a18140fa41b98e3a1d1c3c981b883eb0e1c332865d0e1a35820ddc14b033206ec1ef9157087a159436081f50db233a43988d01227218cc8d64731885a4c048d646d9811e052c21e83fd0676455c6d681990aca15ac1fc83ff1aba1b643228d83249e082401e805b077a01c437b87f70f42116236cd15707be46b42168db883eb1b040a581bb087a07d421b84291b9a4c04047843d07fa0cec1968031004e))) (q (ReplayFast.packedGroup 6 0xfbe0608d5b0e0d053668a831704da4b6c0a580830332016c6548645268e0304383870910121fdc3c987851b4a36d40a688b10aca33a46b1851b06660fbc6c54db59a2a19149ad4ca99a2a0c5c96d808300b632a46d793470182369438388090f2634546d7831725b6052c0419255116210f46bb83ef1b8136be2228dca9953345418b92db0296016c6548da51a2a4d6a654c083087e37046d28ca91aea0ccc13080c116f21c1c30186070d86202438e87470f26055c90381549a2b05e46d78317033209b468a4daf9b6a0c5c8e28daf2602446696d814b033249742b48565223233a49738b790c0a4e6c6db52e79ae212dc25192e6a4bb36f46bc8dd322ae4cdc6e24daf862e471496d814b0c8a36bc92e51c59b6a0c5c96d814b0106066402d83b7238a19149a380c10e0e20243c9814d1ada36ac6d483ef0aca33a46d1414d8e121fdc3c2870710121e4c38e831725b6052c041819900b622c42b48489029a0e3a458c14b0106374c6bc88b107de37128e2cdb5062e09b496d80670296020c02d8645268e030438388090f2636bc6b68dab07de368c047937c9b5f152c3628dae9b5b152c6d64db5862e09b40cc8db51a2b0c4c8e282e11a29364e2218d9287df0ccc1f752ef871e004c19981251a394ace63e855118d948a62a88b6a9b6b48a46da818323d211046d04db5a4520c5c96d8645029636d492ecd6d1b4236ac8ab93371b4536d618b92db0c8a4d1c041805b018248a40a58db50d8a493c5bc86050c5a2ddc2ef8dbd087a36da927cd79088235c2914c645062e052c041819900b60edc9278183030247a46d58d17087a368c19993070f2a1fdc3c29228a49f0c5c96d8645268e052c041805b0182493c38388090f2649746d48dab087a368c1999306a4bb0c5c96d8645268e020c02d80c10e161fac3b687090fee1e1438388090e8e1c7492780cb04da019c0a5925502ae004c00892f3042e16ec113936ca4ab4b6c6bc843d1ac71c243fb87850e0a201c3ce92db1ac635ca927c3b70c8a0c5c0a580830332016c06087090fee1e149278dab24aa48a69148d90a4ab152c1c3865d0cce131468b849518da18b41ca524f8106016c060870710121c740a581570d8a49060818d08a45309b403382db2562080401785bb026612241ca520787d214ec008810f021a4d5410b51e9830606146d44dad8d6e1acc6b5c5730b062dca6a6c5510f1506ee38487f70f0a1c1c404871d24664bcc0dd8da29a0f18146b54cfb8ce644223a2c6b70d66160c6b2857318fa18b463d431783320c5c1378311063e33ea2e0d20701810e4e12f91c0862f0c5c6d2831702960664334865d0726170432287451b72455c91c82f126ba446492a82c30c662c6a3a2c4371b99170632292ff1ba610dc219934f23d10e4e0c183170106016c1c985c10c8a4c2406087090fee1e146e687451a9a0e4c18b85c10306020c02d81990c8a4c2406087090fee1e146e687450ad212242a5822b193d17060a586650cba11042228d770db235842f485c516ed0fb68d8815487270c5c322838da6b6372a18bc3ed071a356418b81991b5a15a42b28645091215ac1c983b70b82341a6d6c14b01061104222843d1b4236ac6d185c5066648cc98387831ab720243c9438d871a0fb6214842d084e19148d6438d862e066435b86b307da15a42b28645261233641c64d49811a09ac06f438d833215a424486450106060c02d80c10e121fdc3c28d070e0e20243c987470e3a1c14403879d0de615942b58d5d1b7e08ac68d84a71b760f0422883ff071a36dc686c08f07f10e360a58083071a101c1f78ce50b8635c2683c05b076e34321f6c183062e052c041805b0882111421e930901821c143838709100e20243fb879d0f261e141f68d5d1abe359c19992291ab50fb6041818300b6030438388090f261d1c38288070df610f422080dd01a2052c68383b70c0236dc6a483ed07d218140038dac9a0f020c0c1805b01821c1c40487930e8e1c7438288070de619742228665088217a421e80d70296341c6db8d49071a0fa2683c0830306016c06087090fee1e1438388090e3a052c0cc815716ee03fc00981070b8a0e3c9c98d22862f052c041805b062e49046e88d071b5235646d0818500d2455c6d18645261236ac06087050e0e201c40486f30e3a1e4c983832d002a49741d683a50b7601bc99a4dd18856109c6ce4d07862e191498491e922ae020c0c1805b01821c1c40487930296493c1e0931125664bbc0c1808302961c1c404871d02ae03fc03481991a0e3744255812ca623020c0c1805b01821c1c404871d02960532927d1570e0e20243c9814b0106493c98892ef1b5d4c468ab92b38e0e20243c9814b01064acc988524f8e0e202438e8705100e1e740c1924ea6471e742a88456a64303e406f531b80b6030438288070de601c40029334a62b0a6c06f5241862e052c041805b084a49046d48da1030a455c2218da3261236ac060870710121c743c9814d260f0fbc1f48d6d080e170c671525da2ae368c0a5808300b61adc35a832d000e004c198807102a6367c10381611a8e0f2c2db8055247e107c1bf5241884a0c5c0a5808300b6060c920930901821c1c404879323d2455c6da925d25664bbe1f7937ea5671b146e28d7907d2170c2038ceaa4bb0c5c02d814b2482109404181832612) (q (ReplayFast.packedGroup 6 0x359c19482090636285a117d2051b1d043e21293830b7a44aa086c14d0296043411785130012043c502431780b6082418b4513845e043405f819904fa0c4c28982570b920af40418d6105c24c0468f851b1b5e041c0c0934c8b9304342898257033208bc2d2c27d06260af418883150a2f016c9c34513845e09f408680bf03320c4c15e8311062a016c6ba808d256a47241128d61044e06b4104825923f1100e98f8329166108be0bc808300b604340a6822f25b64bac060870710121c7405f814b0106340c0ab43f3a4b6359a187c14d24e10a460d68223044e46ea11cc05b01821c243fb87350e0a201c3ab8209250d08be08680bf029606ee1f98d60821b02fc0a68d88817f05340a581990cd219740868425017e10a421684271ba246b4398875f240608bc8ab92391b4606ec6af422f8852052c1f98d5c83770bc468e82c315a904360a686b30d6a0434325410f84124e62086c1bb0332043413e8313021e4c0416a8d92821f0534087822f0ebe351412c85bd1ab908be0cc827d06260af4041805b088a110c6ae8dbd041209640c292690182498c6b8410f9b06110c2de85e70ebe33e46b4410d837605340a5808300b60a4411792db26024bac222843f088647a46528db71b7a36846b880c10e0e2de440486030c0e1b0c38e87470f264d4c0ab83e90022043c08684030a2e085a117c1bb0522066437b822f030606048f48da12416345a117c1bb05221bdc0a6814b0106016c1178da11ab216f410482591ada03040d987071932202431f871d019e03248dd8227045a08a46718d4700a202ac0b08154845f06ec148862b029a052c041805b04b603043828707100e2024379871d0e8e0c3c5bc823902ae0ef4008810f021a085c11782290a262ddc2c786830b921f5c3ec881b101e1f2c3fa85a50cb62dd464e85b71945144e2eb8c991ab90c3e0a6808300b606ec148825b01821c243fb87350dee144c6b8830f00d2175c1d683bd074a0ce46b7451384ee16f431f85bb0a251bde0a5808300b6034406e8445088647a46ae8da104ca082406087050e12201c3fb87570e6a46ec1478227263e088415e91c11ae10a46315814d0296020c02d8d7f1b0632840c19157088616f46c385e71ad2355431a81b316f23264060860716ee1c1c34188090b921c743ec8157101e043c08693248377053435986b50c960a441db814b0c5606ec181827d0c7e17cc2f585f11802301433a910883770a4498081990376060c8f485690aca12242b5869c83770edc0a6808300b606ec98980c10e0a1c1c40388090de61c7411cc14b0106016c5a18157000601c42fe8cef16f506ee0a68239037618d412c8d58837708e414883b70106016c060830f270609dc98c81ba861f020c02d80c10e0e202438e8705100e1bcc0a58d53041201c40018156847305346bf8d69270608e46548d8c8523053435986b50c960a4406e8199088a0c3c8f48d9523fd0c3e21f844505224b6c06e83b7070e05340a5819900b61974333878b06260af416a82e1098a0c3c37b82570e2e2daa37bc3b70106016c06087090fee1e1438892ef1b361bdc9b347179b1a1254689430f870e35e46b98d1106660c3c24a871725d20e3a3c5c43f088a0a4406580dd01ae03441db814d0296020c02d878b2626030438287070376201c40485bb0f3a1c749b5845708a60ffc6748dc5080e33ac0aa8161015933a638487f70f0a0edc02d8d4d1b460ccc2a8838e8f17111414892db076e0534041805b1ada35e46b4825b0f150a460a686b30d6a192c06e814d0332016c2228291017606148f48d651b1a0c441898209062a0af418b938f1af10c5e06e80d1044a08840d6822723f10a4622280dd029a020c0cc805b062e0c4c15e82911aca363410482590182498c68a4291829a0a4410a8ce91a7f351467cc25f1aa933a6148819901ba0c5c18982bd062210fc041805b01821c243fb87350dee36cc6af46f78106016c06087090fee1e1438288070f3a0edc0a58333071e12249148456852303740cc831706220c5421f80d1076e0534041805b19d20894110802f037e089c68a8cf904b234fc01d820b00e21bdc3fb875b052133e606e80d7029a066402d8d551b0e33e4199803b040e01c437988070f020e3c2448495025a344a68ac0dd01a20664188831519d20884113843f00b6030438487f70f0a1cd468a8ab1237a16ec10492331abd34560cc80dd06260af40688d5519f2081c9074ce980b635a46a9825904124be218bc445029a052c18b8d651b1a0fce1048a04862f037406883b7029a020c02d83f3062e08940df8ca91ab235fc6a38259041200ec95b4ca9876e0534041805b0c6a1e2e06087050f16201c99143f3887e032c06883b7029a020c02d931301821c14403879d08ae114c6a683ff1ab2368c6bf8407080208248dd8ce3235e367a18bc14d0296020c0cc805b1ad235b412d80c10e0e1e2c4048489092a1c741f98d10829b066418b92db04da05342128ca919d247d497f814b033249749cd8db899d332a4212842f086a372c6e08ce90ac932a62128429085a109c6e891ad0aca179c6748db6829b05e468a831704da06640a6831305c222c609c8d1e829b053468a831704da4b6c0a586d923ea36949ad91188db31b6428d88b11b4a1b1492e48b19b9a146e2218db8829b345418b93290299) (ReplayFast.packedGroup 6 0x16c1c6822f02be03ac01883fd07f6109421e83ff07e603040428d1111fe35e21f9c705100e1e7445883b708a508be05f819900b634ac68591e51a7a03b421b80c10e121fdc3c2822f1b2e0cb419d8d3107660e3c24484950ad234ea1c6c0bf0332016c8e18d2b23ca34f4076843701821c243fb8785045e365c018832d067634c41d99394852310fc980423982fa053c8ab80bf047234cc8e1926a84730afc0a786350376023c0cc823902be00c41fe83f3087a0e3211cc63503760f7c05f805b1a7a34ac6939249086e03b4104822f1b2e0cec69883b326361ba400681f2845f10f438b41bba2ae02fc0cc805b087e4e0c6cb80310676466c6988d2b1a66349c8f2803d076603b410480710de6201c38280c1085234da0a7c14f03764b6c39891c324de053c0dd92db0e62470c05f92c725b616f20ddc17d057e053c0dd93090522470c937814f26120afc0dd8291017e4b1c2308215047208bc21983e50a2508e690b80eb23864b3c1fc8087047111863bd8460852302fc0cc8d3d0e6234ac69a8d331a4e021c2198291030e0c3c91c8d0a85230824076808d017e016c06087090fee1cd43038d0b05860a440f84607817e066491c928e8377053c0dd92db0e62470c64e45bd87c2181c3028b6a87c3300469141bb857e053c98492c5037508e6113820900b646ea0ddc387245602fc69e87311a6a349c0be8087017e34ac07683e1251d053e0dd930102fa06ec0cc85bd0ad2159415f814f0472470c35b86b319b249aa2dec2bf0376053c11c808b238606640af8023006216f46ae85d70ed516f615f81bb029e08e404591c3033203ac0af80230b7a09dc01886350dc649ac3b586c324dd1dae32e866726751b0e0d98085193210c49ab45bd8c7e175c93542398c6a02fc0cc8d351a66349c11c8569096e128c685813d1a7108e605f8d330b7a34a40438d2b01da0c3c69d8d7d0471053e962814e87f3343c09b8cf4829f06ec05f8d3526020afc05f8d2b033219a432e86b31a4e053c2b48565028a34e425384f71a160bc469b832905860edc18d8ae0829f02fc6938209029e09dc69481b3085e021c12d80ed00b60c3c06087050e12201c3fb87570e6a1dac147414f866602fc963863f0be634dc1db814f07c628a20ddc2bf08860fe48e1926b057e0374068819907f2057c01780d7037617262ec81fc88074c4c9758d6883770afc1fc91c311620afc31a80eb01ba03440cc83f902be00bc11291c30dc60214334865d05e21acc0dd840287f302fc222830f01d6110c212805b1a5634d469b8d3b1a66096c04383b709850afe05f82bf058b4a6c09b8cfc857f19140cc86b70d6a172415f92db04da1b0c398808f07f20ff493286c0857f172405f8199057e0b14047915707fa34cc018815e858b0afc32285c9017e4b1c0cc82c523861b0c13591df0fea35cc3bdd1c3017e4b1c30286e288c3470c8ef42c5817e06646998d3d27364a3a15fc6452612172405f819900b61e4c2b4848919420f7c04783f907fa0ffc0198031065a0cec8cd8d311a7a349c924803d076610dc1cb87810f061e2440388090f7e1dec36e873906ba0d6c96580bf258e184c2c68c9b00b6479469481b32432499c00b8207058a0afc23091da994317240cc87930ad212243229309258a0e1c91580bf00b634f46938d350e62171419992d9072e34943c481af040e1efc39c81f28f2719142e480bf03321e4c04783fd0062466c94847938c8a0e1c98485c9017e4b1c0cc922b0e2e1b0c1359375010a4c3c045819902be03fc8e180bf061e348c67f8d67058603ac90446c38d6e1b0a398c0bf26c517262e4873101ba034405f92c7033235dc21e8d371b82057c302802f044a35d2398c645071a172606e80d701a2191405f81990e6217241878ca125b64c343c991c302be00bc0fe926d0bbe111a651c6c51b39328605f87310b920c3c32293091941172606e80d1017e4b1c0cc8601273610f42e486051b6d328606e80d103321e4c8e1815f005e08949368c9d817e4b1c37191df0feb1814937479381de109406e80d1017e4b1c02d8d331a7a455c8d08d3525b2170c11080871a4a335c11380c10076101c91a809a8e63037406b80d10c8a02fc96381990e62470c0af802f044a4c341f981fd0b761e4c21e8c9d0fe91e4e32287930e610fce06e80d10332057c0178225238602fc9638793087a0fcc64ec1871a463474600c6051a210fce98680bf258e1fd43c583f30b8a477a5b5c1371a111fd60778425029649ba3c9c38701ba03440cc815f005e08949868031076e03bc21280bf00b60c3c22383fb07fe4e04042814c8f1735ec2e28d528e6302fc9638d3d0e624b6c3c54731817e34f413483b701de10949638d270b8a1cc43c5d1a1087a4a3a398c0bf00b64b642e18d2519ae081c9164717817e4a4237bc2651aa51b0e045815b02be008c36180de837702fc222830f087e10940688199037634d46e28d5f2386057c68e80ff05864d32361c0f902e9181e09b8cf68c0747b437945c9817e06646998d712422057a0ddc0bf258e0f8c0dd430f830e062c69091c31a7506ee04383b700b60536060938d0e09052e02d808723f648ca05fc0eb017d04366ac8dab0cca19742f48da10b8a321205fc30f029a02fc08684250296362498081ba8a370c6c59845138d6636ac6bd808d256a))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc35a8cd11ace348c6e68dbf0586041c0798add15aa2b6c90483e307162b3c56683d908310c5e32e86650bd21adc35a841f062e0f946b0922119b50f9635a86b7083e0fe41f383e4862f359c6918dcd19da0b0c2038ace829f024c32280d9019a06541c683ed062e4e02049c093016a111c65a4093812602d42238cc08127020c3228093011a09ac11082270b864b640c18447029d144e07d8025003e11861e98076829f02d40a78cc8888f024c046826b062f0c5c112414f816a33442198cb900be053a1fcc2c31a3e488466a43e587ca2c621f3c5c51b723394203862d16010f9659283e315fd0c5e07d8316871b02d466886c5199d0c5e012822b803e01ca0a7c0b51972332c65b8cad04ca010420380e901774b8c04d40938cca1974049864503ea060c0c091e91b4635646b68dab1a2e48e430285e90db63682049d1e50d6e1acc05d864503ea11841c680931b4636ac3028317270a0e1c68c8512812719a432e82f1029e024c6af8d1d1b8e017c0d9810705862b74362862d1b8a07dc22085690e7212243df87150249024e1c386690cba0bc40a7851501f6024c18b822b16f20f8430282c31acd08ae1c3851501f6024c223822a862f110418b422b8a324dec1618d648127222c4468ad515ba0f9428c83e10c0a0f9c0838d671ba618040d98569091208ac09287130e221fac3fb86e50e961c7c00b821702a200dc049822702c202ac676438d88c2191432e86650bd20e3432e86450cca17a433480bb05e20fe46af8d1d1b8e4934303c2c315b50fe6230864503ea19a432e80bb05e2053c8f283ed0a2a0fe407d80630cba199c2b28569098213dc03d45bd92960c144b045a58586346c69183e10db50fe61fc8b7915aa18142de8d6687f31454915921d0b4a16f46b383f91ac116f690e81b30586346c68f8d2307c2171407992c28b4b032c06b86b70d6a2b741f18acf083e1064025912c8a2b02d465c8cb31a023342230c6450cd2197405d82f11ada354c6888d7b058606649cd9350888f15a425191270ac90666332865d1ae217a43c58ada8177066432281f50176111c91c8387029e11846d18d191b561814289cda90d6e1acc2c18da50ae631f2230d239070e07d48f2846119460e1c09084330c0a22dc5bc85190372202438380c101e6327a230d239070e4dcc162cdd30d6e1acc16244478cba19942f48447071b0e346d144478d6e1acc2308dc70d8a111c6e244618d6e1acc1f684478aca15a4253858687db0fb430286c519550fb635b86b31ba61464162c5831b0237320fad36119e102ee0cc8645058a10940658065029e4794332865d062e152c91c921d0bd207d46538d5f1b6e08e46e385c501822ddc383870910121fdc28a878501760e420fac65d0c8a19948f28199062e48e42f4854b029e07d41c6cd591b4236ac2e28605171507d690e8425024207d41c68b790c0a03cc060870710121c741f641f583ea327a1c6d21d084a0fe41c643fd81e603021c6c42501e6030438388090e3a46c49208150862f111c1c383170d661adc2c18425029e0e346d48d651ba6372c92e805f07f303cc1f9d2e103710e3628c8d810db10c5e3178da2858b02d4332865d19723324668860516f2158c91c85e90db6331211cc0f31b8106ee05a80f3199506666b986451af610cc6a9805f016a32ec07d8065029e47940cc81bb018208be07291d319b906ee6bd84331aa6017c38487f70f0a4e0491c85691ae21224199878b072d06666b98d7b0866354c02f814f033203040798d74833335ec2198d5300be02d465d80fb0e121fdc3c29341249e0ccc3c58d7507220eb41d78d6f00fb013c03e415f809649620a7c14f04c2097c6ac414f8dee35b205fc5191b3502ee1d6807a816b053c1c681990472023c05a815f00620ff421e82c4816b08e4047822f037602d405d814f017e06646938d2b07e634a413a83110626089418a82bd00660c5c1fe43f3845e02fc6958d27041208e48ab8d3307be06ec05e80b50176053c02d83f3052e492490c86e9076e34da1f9c1bb016a02ec0a781990b4908e60a781990472022c0af802f241a08e48e1814f07e60a5c0dd80bf258e49f4302928087e7053c0cc815b045e06ec05a80bb06061adc13e831106260c5415e927d02ea46fc16284450aca15a43af856b09121a7428b8d60858b470c0dd813902fe348211cc22f037602d405d814f017e066402d8d271a56082411c808d239209d4112822706220c4c0d691e0847302fc0dd80b50176053c0cc87310b4a34a20ddd2c50332053c07582c5258a08e41179157029e02fc02d86650cba349c6998d2b041209640dd82970bd210dc2e2933910de49a211cc239029e0e360cc827906260b5496b814f033209e418982d5017e4a62162c27906260b5405f8d2c847303ac11c42bfa5a6350c18f82ec8473053c0cc86690cba08e412a831106260afc04591c302be0bb4017831f044a34fc37142bf829e066412a8311017e349c12c928d1a5508e6962822f017e34ac69a8d2704720a462138d368473082405f8d35010e053c0cc805b018249a438487311a521fdc13e873524960c4a117c14f017e0664334865d04de0c44189831f252e0bb20a7c0bf058a0afc0a7823900ce4b6c201829102fa455c04783df017e066411791ad1a66057c01883fd087a328a117c08f0332) (ReplayFast.packedGroup 6 0x46cc3028b79037220243f4863b0b7608aa117c0fb25b6019c117451381264b6c8f2810d0c8a1b6c07d8183268e019c28986e50dee110423083d30bbe00841d246f7a456030403088b70c0a36fa372c0fb04da019c383870b10121fac3a3876d0dc60a7c113821b042e06b40d881fd0a2a01343028d508dc703ec0c1826d00ce0c5414c830726da0af428a801f25611b761ce84c08a274b6c9a3826d00ce35ec6ba84330dba35c428985df03f91b7607d8061066603043828709100e1fdc3ce87850e564b6c03383ad075e01dc0278d6e8db7060c96d9347016a334465d84330c0a2de445b81b90db3202438381bb0181146e07d91d2858b10bc894410d821a146c6d1410d8126043405a8cc901f6371403386b70d66160c6e0857300e6012c91789e712d904360498645071a47a496d91e507ce0432115c22b03f9043616280f3084e0432162c2c51b95043635986b70b064c3408682c51ba635e430281b1116e1b0e93b821c8c6b1acc35b858300c236f46dc8573114d179e22185e6821b353c04ec5191b01024e04e8d35012634bc31a8d2b0d660ca408692708523065491c410d9a5e349c148808701e205f402f80c10e161fac3b68705100e1d5c18d930b2402089c0868d29011a445a086c0b5196a018c116830719ae07b407b86c3166d027608680931b4649c46c8809d0a350ff613b863e8443018c0268076813b11146bf80f102f21acc1948d5904b2017c05a8cc100c6020c6d283fd0e0a201c37d86d901b2031c31f86c30a2a338c01b804d02ca101c04e82211a811b6635b86690cba1acc2b285690b0e13e425382f105f5146e6d485190d661adc6b58da48443023435a91f1044104363598093021a27a20a7c0b519a232ec302911a821b043413b808d044a06fc1108227012618d40c18083029e357c6c38d4b00be081418d80f1021e46f20a7c093021a023413b8225037e06b4012801f029e031c06d863f0a36145405a8cb901e2497c02f831b2659146e012801f016a145465e414f8d6a023413b8221044a06fc1298025003e089c31a8183010602d4087814f088a037c07b851b1979053e31a81830106053c92c851b816a32e4078925f00be0c6c8de414f8d6e1acc6c685190b0636046c4410d812604340a780b51992036c06c863f018e034c35983290d8618ba0a7c10d01b6036431f80c701a6024c334865d0d660ca428d819505e2053c36180b5197232f4659831b05862b2a361c04b0a29053e334865d021a146c0ca814e8a2b17cc03b410d8126043405a8cc91b0e1adc3598329063618bc07b804b0d3a11142b285690b0e018c28a469d966202d466480630d6e1acc6e285530a9e2cbc59985150b0118be6b98d870d6a4e5a303c24d015d169638580c08a371acc049832907ca18041fcc6b70d6a093c0b883f90b4a146c28c92f719d516966708d8d02ca14644b543f99ad233746bc8165063614644bf43e5816a32f42b1851a821b0fe40498d55021a018c35b86b306520f9407b804b06362cc428c85a51ac901d61d680748c03012c031925887f3024c08680630c6a1adc359832907ca03dc02583f90b4b11142b285690b0e145627b807487f3017c0c1808307da06cc223870710121d1c10b822707f1111e1fe8d891b9603c497243fd884e0ff21fcc0f70d6e05bc91843ed8d661adc2c18d691af235d418d85190ae62f0a1f2c6b301260ca435b86690cba1ad420f817107ca11142b285690b0e129c0a7c2f1029d0f9635b86b30b060f9428c896b03332dcc0d28b30821b18d40c18083016a32e46658cbd00be03d421380c10e161fac3b68183016a1adc3598199063611142b28569060e161c16184a71965024e04980cd01b205dc0868d2f1a6a349c043805f04ca0fb40fa8d3d25b2170c11084331a4a335c113804107f2039405d43f9880e34da1f6c27f26890436049810d07d90fce6d28da30d6e1ad4671841f02e2101c0b289a887db02d466080c701a64aaa1f3c04d22b50c5e025915a821b043404980d9019a02d4334865d0c8a4c241f38cc91abe0c5c1788d1d05860fb46b9851304490fb66af805f1b8e020c0bb81b315ba18cc31681f70e721efc11c929c87cf1914984810d0126036406686b70cd2197418b82f107ce4b642e1822502e2144c04180b5197232cc6688cb7195a017c161843300820594072895d246e0f8c4ab43e7812619a432e831705e2191408683e7018e034c0a7804b08c10c5e04981950c8a043418b838c858b146436282c4862f031c06983d300f5053e35b86b5083e05c40a783ed0586358418b8cda87db347c18b8cd487cb33ac6e5831782ca101c4b241998d661adc2c180b50ac6333c6c08cca829f2b7456a83e3159d0436041809302ee4874322922b2612053c6d18d591b5636849498333021a345c08381990c0a35b440c92d91a8e010400b86dd10121c1c07280c0833319746ac86451b5636842e286650bd22e2a086cd590c8a36ac6d085c50cba19942f486b702424c7428c810d0c0a35b440c85c302ca05c44e3414f8cba024c32286650bd219a40a78d5f1b8e49340cc82f10c0e34720ccc19526fd053e04986452612197433285e92456487404181770cd2053c17883170122170c1f281990b4a486c6b0860501e60fcc5bc41998e1a06621f3c0b50a2a32ea1f2c65d0cca17a49158083016a)) (q (ReplayFast.packedGroup 6 0x1bde05a8cba8dcb02d465c46e3816a32da36fc0b519651b6e05a8cb0875702d46564297816a32d20fac0b51981030605a8c9680e707d4039903d20ee3f8c82f805f04b2020c0d9817901e20a5c781822d02ca08643a3874d10121efc38387010182025c01b803900860eac7334297852e1b66733869d827e3dba1f9c25b07e63792039c0731fbe409428ad0570106060c13281b3043a1d343df87231eb2020c081816302a101ce03985150c6b391c317c13f1ea5181e3f887528a2b01cc22385150bcf387c2e1c13f1e6d14562e185148b930c6c12d828e8b87096c0d9810302c6057a28ac25b010a06cc10e874710121d646fd80ed25f9111e71d813f1e990b1636b910c80e707d40398fdf204a415c13281b3052e3bbc0b2815f02063d62039c1f504b60b140398fdd010603c418d82971dce05942238513806e01347f98205046e1b7a223c06500f33b9c0788fdd0106017c7a9803f00f20f4c1ec906920ce4194214840d246d0f96314824c80e7017c12d8065010a06cc14b80731da2039c116817d04321d1c40487070eb203041f282051fae013403c83d31fd210a47f343f381ce08b40b283ec80e7096c0d9840300ca0fcc102812b018e01cc1fc804d02be040c7a2440381fe057c1fcc16502c63aaa1f9c25b010a06cc10e874710121d64078930a87db021410e874d0f7e1c040af8003012d0f9612d80f106360a220afc0850306057c0a842c584b640747ed8085030603c414b8ee3045a059410d874d0f7e1c0439182c4852f012c032925883eb07d414b903d20ee3f8c82f8fbf00be09640418181036603c43008f03045a059410c87470e9a20243df87070e02030404b803700860eae85c806300f20f348628429217d0afe102828a852f0a5c7ef902520ae3eb40418183020e09940d982c3043a1d1c3a688090f7e1da43918307033e054214bc25b0c020a5c02f82bf1fba3ea477382c301ce0eac7f9804d02760f86835808300c601e41eb83d120d24194833840d008610a491b43ab81ce017c0d78205046e45540f842bf84b602140d982bf1f263afc0c180e7045a08743a687bf0e021c8c0b282c5812e000c0a842bf8586061c0d9808504b608743a388090ed20c6c183429784b640747ed8fa31dc602140c18107045a086c3a687bf0e4605940a841f583ea399c09c8fbe85231e7422a41f5852209940fa82c31f263eb470a8fa90106082407681b3043a1d1c4048759261507d60fa8e1f02723e4a0fac2650106060c0fa81b3043a1d1c4048769060e0c6c7278fad026e3d62148ce3b02723e8a117c069075507d67d481391c8d057e10e92c90e4102fe03a86690cba02fc8e182be817f01d40af830d2656057c11780bf03ea01d4952826f06262c6c0dc804b032e46ac8d48a4b0c8a0a5c1488c8503da1d146b042918cca197423085e883eb08bc678807504de057c0fa40bf845e33c403a826f02be4a9435b8171017e279c4e440bf80ea0c4c0cb80be845f01d40af92a50c8a341c14b41f58626065c95280be82bf4a5415e807504de021c18f8cf3062249fc06680d3018e065c0af829100ea09bc18f8311018e034c0fa91d300ea09bc18f8311018e08bc14f41f5857a07d403a826f063e0c440cb80c719e649fc0498087016a32e46678cbb0862097c0d9829f044e086436c874683eb057c03a826f063e0c440cb80c701a60334679927f010e07d4148d2d90b8647249658227003e01cc05a8cb50ac632dc656810700820594072809702a61bec11cc8070e3507d603a826f063e0c4406381f5053e034c8e9822f8d6a0f9c12841f5816a07d20afc07504de0c7c188819701b633cc93f80931a1e342c8f78d2126f610c4117815f16f108be03a8cf304de0c7c18881971a164dec35b85c302e233540b2896a82bf021c68883e104be18fc68f85bb01e6472c0fb40b78102039c11b8041012d01d603a822f02be018c35b807324b2031c05b422fa38608ae05a928883eb32ec322860519a106e605a8cbe82bf022c35b92a8816f05d40ad409380ba017c687407581264b6c03a81f5016e4b6c697817d1a52098469580f1063609ec05a8cb5123234ac2f38d3300c209ec96d8d2923ca349411485d9156102de03a809325b619140fa409d80ce172203ac0751b46024c96d8d6d013a36ac30280b51982019c0af83f2813b1acc35b8da5260211142c1809d1b5101d635980b70652024c96d8067016a01d46648d870c5e0c6c02580f716721a7492b8dc70c5a145459b414f837a079a086c4270866373203ac0b724e2024c2f3827b016e1acc194810d03064b6c20191e500ce1adc35a930101a2032c22283f907da18d402584470e0e1c2440487f70e3a1d1c3c2935300ea01dc0fe83d9037a106430340758bce18d403385bb00ea0b141c88dbd1b7214646d6410da5b602d465e83e524ae053a05bc0b71b46024c96d8d6d0c8a36ac30280b5198203ec03386b70d661ad46d283f3009601dc1ed83d91b4e161c20c8d9f0aea100461c40b7821a02dc11780b5199203ec04986451b8e4b6c6b98183268e09b48f28dc1047210b406081b9045508be02e80611a3a0a446db422b81f609b4383870b10121fac3a3876d042e1b8c97a41b9a5b635cc05a8cc900ce06b40d881fd1a96013428a40b78c8a024c96d91e50db6144c11780b701f64b6c9a3826d00ce) (q (ReplayFast.packedGroup 6 0x391c4038fa9239a3d4c00e814107c1201e09a8f528fff103404c47f38ffe00dc3f98807007e010c8d283d91ef1201e40381411d55201e8ac8f128fff06cc0bc808301e2096402f87f11bca1ffc75f82d7032647340988eab003a03fc0a08f13094e12ac78a8f0f086a489c00b832f238e3c2a3ffc25903661fc409a8eaa8fef0f648d247f58a8612023f9cde5007e37ea3f8c0f102ca1fbe11681548fd71a9c17d41539fb6054c80e42338c0208cc3b4ce4f027e3d62119c601046618d23acc0c9018e0c42124c2490d7d08ce00182330192031c93a474b85e60c4a392c03306fd0c663bc870f0de64ba43ac42338e9606cc02f8257010a1804385808900060c6410282091c56387c741805102f203d41198779253a1c946828219044e0a0c05580af02c20ffc0d5814d0ad615d42b983ad1d0a3a1c353850f0a1a45a423284a50bcf07040f343198c02179c3a58003063205e4078805f04ae0214044813f028a04e47c38f891e46019416b819302620fb424484ab0ef21c3c7be86f325d20edc3acc071000e0e3a3a5c1531fb51d2624a81248633054c18c8002846710942158429085a3a1c73c8e89032e01a41194561891215821f6c4251f0e10ac2168f8b1f1a065c119431981e205e402f8257010a0c6406480c701ee37ec7418163026a050470a8e8505ae04c418584ab094e0c5473c8e87086a15cc8dc43198366095c1f68219044e08a418c43ed811203c40bc81b300be095c0428749247a341493092df03e20af43008dfb026a050470a8e8500ca064c09884a707da3a1c21c8e88863318047158051063202aa39cc2bd24111b6690980708a2b110c19c83a48a27013489b43ed84fa037c2128445253a061474342918ef20a4219ec32f07210c66057854702dd0c1e13e83108473070c2d4423384fa037a0a9c003088e40bc07882570c023b8c116816504363fbc02691a5226e031c8268f4d075a05940bc8103007e04d40a080971f46413c37d82d702620f5c25383d10472410c828904902a6103419787ea843701040d88155812e4afc10c4079867e0cf433840738e5e1d22001c073057a086c02f851500f241dc7ef90571b0a3bbc1308183010606cc10e87490e9648f4682926123fa4bec38081f7060e1a0c0b280e5063205540af83ed25be155400182330c6e1b1c04c881d0a5a1d32146c16705dd01e628a821b051a01e482f43f38ea61eec2bb40798c6a3b9c18d8fdd02ca039c041825900c6144c03c428d8436096428a81b3043a48f43ac83f31fc63b4418d80e5045a0a321f9c21b00e60af40d982590a2a08743a4926103e208241028d050e021d2c97d86d907e6399a36cc6d901ce08b43f7900702ca013404b91a500860f6485c46d98fde3c0a28ac21b0db241dc28a8fde8db3180431a821b0c0201cc36c81b304b20af43f882091c3e0c6c39c821d247a1da23f8c1b304b20af41c98733247a0872177c10302bd0b9e173866305dd1fb690f8390843701cc15e8fdb207a407481282610fda3b8c116821b0e964bec3f7c31b0e711fb630084468fd7020c8f543ed84c20fb205dc08101751fa602f93348b83017c2e047e581ca48da3eec0692295052e217814a8a2f096428b46e980c21ba20afc26102bd085e04282168fb703bc6e147d788564c123e8c54b11fd1f3e03092668f9310c490a47c780d246623e0d0fd21f5118603484608ac710a4979407f816a158a004c00900fd01c602d80708b4f19d42d345a98cea16a20a8c08302a107c602f81f08137020404d4219810a08620a9c08302a5055e0418156872301841c840978102025a1f5c08707d50e3e030838e872f01841cb439580c20e520aac08302a907de02f81f683e7017c0f9412580ba04921f4c08707d10266040809888f319dc23c44778cee11da23ac67708e90876042821c8d3f19cc34f46a38ce61a8a239c67708e5086e042821a8b5719d42d545a18cea16822d1c6750b451efe3ff87da8f631ffc3d847638ffe1d8a39fc7ff0e7d1ef63ff87ce8e9b203c3a64751901e1d4200bc7f7002d1cbe3fb872e8ef3201c98147778ef21dda3aac7790ea91d0e3bc87428f771f243e347ab8f921eea3d1c7c90f551e6e3e4879a8f231f243c847998fe21f923c9c7f10fb91e3e3f887988f171fc43c747858fe21f4232dc81b0cb51e0640d87d68edf1dbc3f7477d8ede1f023bdc76f0f451db63df87ec8ed71fac3de47278fd61c9a3afc8090ef91cb6404872c8d63205c3584753902a1ac23a6c80d0d611d1e40586b08e8b204c35846e190221ac232dc7f30cb5005e37080168e73060c13083068727017c1c9473580ce4ac2398d28b16711cae2a291848e431a3c8c9471f811a457a059c089016502be04480ae83f7019c0fd43f7811e0fda1fdc08f07f5080e033820283ff019c0ff41fd80ce07f2100c067040108960468224843f023410f4223811a088a1d2c069074904ae032812a82630194098413380ca04ca03dc06300f502b604480ac8157022405540b1811202c2097c065025d04b6032812c80ef018c03b4159811605620aec08b02b90e9e03483a6875301a41d443a380d20e8a05fc3df017d0c3e0c1830e8e3b02d4425471b8682450a38bc04d22611c5605a8cd08e2702d46674711816a3332386c0b519951c2e05a8cc88e1302d46624707816a330a382c0b51979) (ReplayFast.packedGroup 6 0x11fa450c8a110f2350e044808d0532350a455c6bd049d228617c88bf1aba22346a588a0914b0224045854502e505c6044808b02e122864528673106a0c0445088ab0a6a4ab4340869e8dbb1a4c36e48a58c2e22ea450c8351ade22846b688a4909713344254d6d8dae35b435f853f113e025404780891176047c1f18eaa9adf1b5c29e88a50d7e35b642c8227011e022400d802b0c3e188445d88af03ce227c0e8809507c63b6267fc53d19fd35ae3b6929c9ad3059474d4d6784fe192a6b1c08f0112107a6b0c58d0b45357e18983289abb033c066808f062601d20b8c54102e1355637087fd0d4523c630b88f09aa7117c23a4d5188ba133c23a4d4f88be138423a4d4d8112022c0b94d4b8112022c0b64d478b9e19c26a1c623049d35063a287850b4134fe0f082509a4b49143644d239a46349269cc6811a7134ee7b981671e0d34e616690f70dde201269bc54f0a3d1bb637684749a631a3c3544d2f805203340954d2d82d2058c7694cb1996211ca695c6731095349679881691d95348e0b181651d49348613981c503f9347e1368d189a3b014c05741cd948228c41a98a248397072c0e686709a37021412b929c9a3306f40fe48178672205a68bc433066617141cb4d15810e10c43bc4d138d061b22687d09d077a42b2685c44307513426135821e9a0f444c34f4d0388d612d41a286709a03150467fc4f1180116a62c685a899fb01541e64cf9880e10047534cf78f521f8a329ceaf027a3a5a167d29f0a3d0b261648653059d0fa628c83e882a30604083815099eb09bc14f4cf3811a09d406f4cf184f207ea677c117233533b602a803499d7165c34a867099d316e431286270165339606e80cb03fa007c03b4ce3831a04440994ce18946336e22083a8997710ec65d4cd99e4e3ca42518f20848f091c319c0f9015d15562aa86330d8d335e88386ca99ab151c668c0a902e9333e1378312999b44143634ccb8b16168a664c7810f95208e3dd8822998b14f435f4cc38a7a11fa660c299065532fe1b48486997b197435f4cbb86820e9265cc6230d7d0e163de87e286f70dec0108384996f1b3435f4cb580a6105419d837c996719b42dc4cb18f461d4a656c6cf0d7d32ae3fd92a29017184c4054ca98f4e1f342d0865508e5329e2a98524994b187c35f4ca383c20ae2650c6970989327e1b78c9d88ca120a64dc6d70af932663698586992f1d143cc860c980311942404b6b8ff61a8a592c3730b712c6e36986be96331b5c1934aff8a9e1482558c2750621292e3af879e94531fec87b49e98daa1afa45bc5950b2600d2445c29326291f2629587c890974ab487b480b810e021440548118ffa1f8a405c58d0c191f9636b86be8f93117c29146c384ea4a1234ec33907920e8a31acd0d1b2e0cec89a46038dfa1e0a2f2c3910c0601c22f0c05d092a1f248a781248b8715040ba45858c5210822bfc5850d7615fa28dc11702b1111e07d8403809e44ba18bc18d02550bbe0f382a9056908ce19c84b7046505560748043081a026a022c04d07b601da001c00302aa407431a8fdd20b60f9c7f980fb00c6020c02f851b1ea644dc03d8ee7028204d4022801d009e41ac7d491cd25da41941e8905f080641a4132840d0fc905560aa80eb02aa000c445831701e63a0a0aac1550b86000c22382ef02a9100e201842b086a437a201d0ed085243821f0c5e10bca19c2177c05f0366097c1f0880b19e6202c0bc869d0d86100c0ca813f05dd100e09f8425101601947c382ef028a10b47c48f8d25da09c4014932108050bbe1778f86901704e409f8f228e03166c33842ef88563e2a0aac4470366000c0aa82ef1c3d0fb62a286be85df37ec425813510160bba0aac003088e097c1f6815487f3151c057415587ce3cdc7eb83171da205a40aa43ed87ce097c0d9805f07da18041fc89e887db0f9c07d8063010a146c89b83f9003600dc40888b704de0c7c404829f02f2089c10c923d1a0a4b7c38083ed012e04d475f49e99df205547ff48b79e060554803481182be204408181551d55111e45b844692bb0d141a1867092334ba41c746c3810a098436148ff8a7e106245bc00307ce3fbc0d880fb1fb63d34081813502c640bc7d1815f101240f2458d1b503e5229e232847e911703940798f1090df0c8435f42ef9cce0bbc6fd484b82c637ea40dc2a70565206636a8326902f0f2c1d2481588561de2409c0650326037a408ced9051a3d12407c1950255203632486be901738546798e5a90134734403c01d226d1fce138829e8fe3150c35f41d7832e054a039c1b1043201cc0eb47ef89e611943b347698aea114201cc32f071d000e001803920e118be31d876f0e7500e6001803920b50f3603c838082a709f489e403980063f840a981b304b218bc11682191a0a039c042805f000605e40b287f1253a00e401b80431cb64264854842921420f348d2462f80063be400186011cb60f8609f8f62846711041d1421ba1e210e487740038466000c82b87691dde409412f8fdf02ca03940aa8ff9009a020c02f8f59007e05048d2908707ae0f44842907d2106103421487e482ab08c410d40e38b5e19c201cc03901c60552001c2330006054c12c83e11fba3b440d98f3701e205a401f87ee87c30f84317825903661fcc01c87f08fe704fc75543e181e2096402f87f31dce)))) (q (q (ReplayFast.packedGroup 6 0x35c02c817b027637fc6fe889508520ebc07986a702120e2c2498497036e0cdc0da8081010e37546d48dfa866f018c0338df104ce096470186451be506d60bd929d23ae06d20dbc0631bfe37d435380671be232bc0d781b7021637bc3e587f90b6e169c87b8916836b048c0fb410b836e06d432d410980c6019c6f880651bd632bc02c8829120e0b0419b82650586489c90492230026042408583970b8e16fc781433780c632bc88442c7a44e488c1cb8013066e0cd490482c71e050b062e28267244e488c1cb8013066e0cd490482c705823c0e87b865b0ff13b4e6ff8ecf876a37f26e8cdfd112a374435f4e0d8ad63832746c58d0c26168a706ce0d1d193b2e3c888029d1b018c2248ebd1d192036323880c9d2b04e47e44e878b16168273bd015040e414a711c543180138362248ded80ca38aa6ecc17b1d2d23f61d9909a91c705a40b18ece8893112447183c1075a0bdc06b80d30a1a159c47e4cd982723f12224c8e307821124032813f0272336268bc67b0d8d238e224806300d23af473f444d8c5202a42114449889a11241da83b711c6190c1d682f701ae034c033806500c6016401385651d22390470d8e9504ce3764711808303021c3c9748d971d0e345c244850c9bb3008c069919a91c70ebc1db80d701a6018c47185651ced244e2a2848491c70eb4471891305ee143a489c3b51225238e1da8dd911c6244a6ecc0d701a6018c2b2871291c70eb46b888e29afb35f46ea81651bd935f60b481631bb135c601380190c4216cc1bf48e388fa1afa462ceef1cb1179600a80050bc9225e30d8d7c8d13117434442f7918a0bda44ac069112a0edc1de8f76912b01a403188939bf20ebc6fb489180ca018c76542f785ee225435380650e6d0bde44a86a700ce018c719889505ee140427a8893111e224446d4893912a0bdc27a86a700d2018c44988910be222641c58e589123048c44a86a700ca018c70642f79da635c444a85fd004e006417b85f707021a9c448885d00c6218c781886a912317dc2f8802700320e0403480631122225c78581ed1cae39641d788e29e17018c4478f0386aa395a6b8c8951e0635c2448c89110c53c0e17b8ed30bee22543538027003213ec1c08f03111e21740f685f111c53c0e0348eef876e0ef484b4ed3912a1a9c769806700ca3b9e09c8f9e9da7019c0318e329ba3009c00c85b30701373631386be912b3af46e6889500ca04e47ea4dcd912a018c75e8e9092273af447ec06900c63a441db90e891bf1174239489580d2019444a88691d7a12f443284d10bfa217244ac89505f23b4a44ac1451129231634882f51ba1225646282f700d2019403188df05ea04ec70983b50aea391c2fa889491bf018c75e8e60918b23f446285fd11bd23f6033806500c63bba47bcfed0416408a44bc89703da244a47ac205040e394a46fc8df11ee23d217bcebd05ed237e46f88fd09d6236a46fc4d509b2237a47bc06900ca119426048f591ea139427088de91eb23d427588d8912323dc0f68890912b22540f6890a918b035c069868f0acd0bde6e68ee700ca3f5417b813911893b9e6e682f7028a2316034806500c63a4470d848f1cfd0bde6e68ee71e06019403484bd118a0bdc449c865112607b42f88902918b01946e68069097a23140d488fc9e070194033806320aa3bbe720813d1f493b9e0318ebd1cc2373475e806500d212f485890a71f720ee424785fd11b53b4e76981451da6019476cc1391f6d3b4e03280631da3397c09d8e0c9d971cdc6fa806500c63b0609a8e0c8e6f04e409f8f1a824b07dc39b81249d7b035c06985649b9b1a9c6e64e8980ca018c70d8e79826a3802733ce611f7204dc7b44e5b860a460c727c31d0eee2092723c8df03522302715c139027e3c9270fc23f053d374e7d981391cb132ce31381e119660aca6e8c06700ca0a9c176485b90d206a442d4dcd80ca018c7da81391cb9372e1ed807a9b8f44dc00f81fa9b8b09643f446e98dd207ca6e1c18d1b8312ac0964dbf865e0ec41c74dbd835e36e613381f29b6f114436cc6d90f4118be025862e9b6b013c8e347958efe1e526d9d147074936be22183a49b2b09e46ca4dad8196032431f4da9882a369e19d83f69b4b46440fd45198a32055a6d1c05d03124a726d0c3490ce11dbe12f81f68c5f03dc03b428580c21714043860503660a1431781f2850b0a143a7c2190e9e1dbc31d4285850a35ae6b5863a9b3f1d143cc86088f731e643dc4d9d825a0bc26cdc06703fa00ac06f4d938ff61f342d04d8f88ca363634b86709b17119c1bf4d8986aa361e2c685a09b0b15042c147e18fc218226c1c3551951360635e816e9a871a5c25d4d2f85560ae245ac5290a9e1472458c61b05fa0744141823c915f014c059489f8c5a172a446cd4310b121e6458807090b3228443c888d1a5e033c00d802b03f6216444f81ed116a17ac45781e703a23e6444680cf019a0b0c1898ffc913f21e4047808900360234015901b1dbe40bc116823120423fac32381e70b6e1074818902b0802227a6bfc539023e35426bec1d10b5535ee6bd8ec108023af26bdc40708123f226bbc3330dcd35d633782b49ae317f42834d3189f234c2425c67f109535be88286c89adb151c20f48f18c3a23c2443cf2f02ca3a8a43fc87f0c2a221a69fc089011a189c69f4d5d89fa) (q (ReplayFast.packedGroup 6 0xa647854fa98e9a32aa7d2c67b22293e8e084883691b3042446c4f858cea3e127ccc1ed25a1132626e84df09922ff27c9c62d16fd3e16309858d192d3d8e2a882f69b6f03bc6db428584ae0a1204bc0f1012d3d2e07a828e8bc306242f0414b81de052a28bc0ed0a2d3cbe3098f4a82a702240a9409b8082026a6fdc05f1bf5371e1368dc69a9f14ac6a74519830a14626c4c6131b111ffe07487fe994f118c6534aff8a522bfa10bc261042d1f5e07987d68fa304843e845c981e217223e7c2630f9d357629e8d5c9d9f071c7b14e0d80aa3cba6e1c1911c1936560c881589a7b00fc767444d8a8e1132660c6d5198116a630985a89a6b064c6ca4d338222370a694c30523050c5e0888316901303ec4044d2781f61182414c0b522811ce604180871a6a455c69980851a524b6c69393831a7a199432e8f84820f0574018815b01b6365c0c7807480ff009406a82250046034c8cd91e500ca018c36f8297020e01a4384802701ae365c385842f1052019c372825900fe1c4c2b48489030201d407887390625197e2e9865e9a631b3c6984f8d8b8a17927c5c6550a453e162e285e911653dfe22084a30d393df63fe869e9ef30d346614f7789e611fa7b7c1d10c36332a7b4c26d04011cf63e6873c9ec70b440ff4f59837a07fa7abc779001e0e3a374c66f05d917962f286e89ea711147a6c1970ac91dbe0d9876e9e8b14ac7a24f4b86b216a27a2c5390a6e268269dcd3b1fc93d0e29e84809e6f1a5c34a83a69e630d641aa8a2282a7018c07b81529e5f08fc2db8f29837e079a793c0e9085a02ea789c59900690bde33d82f69e171b543254ed38bae36ba47bc8f704123b4a706c43d0ac9381608891cc9b73188c14f42e58a821b4c65c42df811e019417282df232219c41a480348cbf197c332866b232209b40fe4d9380a602aa525c3bb081a010c0748429065e292c6df878324461d7c3d0835b09c21142525c3bb081a010c07484cf09aa0d6c52584509ae3133c26a84db18b9336607d8dca999b01ec8d280cb122300841d148698c321682421c67d0b16364c34f44498b8a36e21fcc0c500320fe4055410988923c4c7068109027e01940318e19076a385a224c109027e33347898e0d02120eb40328063004e00642248dd702d221a466c8e1706fa210c23e817490d30424789806500c611246eb8169199a20ac4218e169057151c0ba444980c63c4c03280671c0e333436f88911c1a0eb466c8e171e1610a422486a7101a244470582591056018c03280671c0e0eb4013801906fe16dc702820510d120ae1ff882b01e60164148817f02fa354a04bc169012d33367898e0d075a33646b88e0d1e2633640328063075a333436f8b1a9e4b0a9c15c4cd980ca33641d983b71f913c8e2a184849e3714ac22f8472995f06bc6574f15804e035c6cb4ee38102021c7714ed582d2058c76a4f13826a0422788c6610cde0bc2785c0270032105c7854f0fa16a42ac302905c812f08dc04b4e0d821204fc70644498ad61122785c47d06f9210e22488429da7081c7fb44498ae61122767c16901ca0262765c69705e1333601380190a7a333274ac66b0909383670681089d0743dc76583c49c1b018c0348065026a384a44ac50f0a1a150c24ec46509090426084849d112937ee040825901ce1c3a66cc06500c6384447dc3af1c2d225603188951bf901fe2a580d701a601a40328063004e008c333865d0dbe365c8cd84c5092a01fc47d472fa23e151c242449d99b20ef4397849c813708dc04d4cd982121cbc034806519b11cbe1db83b30212019474a41d98a8236a2084ce0d1d061a9c1d6872f0a1a006401381d906fa11f4084854b1b531b4c2c1472f8212152c03480651c1a0eb4013801903b20df423d84c50cc60dfc19bc5b7057107660ec80631bfa076409c80651e4907660ec83b702120ffc21a872f00c60cdc0328deb0312035c02c80f308aa1e7468a87791bf602046d48dd48e5f15cc08441d9821201a47bf857300d2018c6fc8ed300ca3c840c4842b01de019c7a583ad00b2009c00c8ecf244e1c3c397877b03b20dfc1ff845483b316742db8f430076081c0d781d89e0706bc0f84ed380ce01a47a5825904ce3d5c3228f849d9f035c0348081010e3aa46d48f7c9d0701a40318df51ec20edc7b24e7d8cde198c262467f8cfe43da706c0691c1a39f47c083c11efd39f61dc83b71f1d383603480631da637e26f7c3b7215937b61e090a29ba306cc3f44dc584be48ea6a9c6f12545333629f837c995f08146e2482980c620a4382490b8c8e1afa483d38b0ded20a606b806700c6009c6cb85c7817e1c2a2dfce830812379a2bdc52b1aa51276034806502723f3224bc2072001124e2e385c505ef43dc66687f8858f0edc86c42c19cfa434c1de90e48213042403480631bf2019409c8f20821304241db8dec836f04e479441b582723c9a084c063021206d417b84f91da506d608480631c0238340318ecf0912018c36d83ad1bfe127425281b519fe15e42bd8dd0836b018c0338df100ca37ac65783ad00b220ac4888dfd112a10a40db80f30582380c0da85bb0c8a37cc03180671be221a42ff82050b6e37ba0dac82b036a242a0dbc06500c605ec6f541b580c60cdc0338df100ca37ac65786db00b20b041638e030542351a084c06300ce37c40328deb1bea) (ReplayFast.packedGroup 6 0x136c6224fc99f9213942678bfc8c6b44ec31a83f1227d2a3e27384ef151d496627384ef17e1495e26d8c4a97f7495c27184cd17f5495e5f884d7189549561aa81c29f93313426c8bf29f8b3f2470883b71f891ec6346846307c614b42a9916b0f621472927c4c1101e12ea926cb9502462b823b3c54106d21d9c23390f10d72106489f857ea1e315042c3487b821221ea306c2150c1940661f190f08c1b0f7c30650139fea404c3029018a4970ce41d346098b1a1822924c3e3185545ae2a9916a9ac319ec6b05245839e48d28b5c46322d549062a0923b89ee326222ad2c108a947be8f78f1aa473150427c8580a46f140c64c523585f60aca167c6850aa6118c16786c6a463032c2b4522fa45e14ac2968c20a45f315429b8c34a45b0d4c44b522b88be118c6264c7189b631c2855d1c1215548a636a917306553c4e34986710b2f165c78952218c420da420c521fa25200d2553c4e7154d45061a69140a4371a0484b521986c6121290ac05506fe484601981e68e531dec394520fa10e4b526b0c61303a2358284bc58d0c26425a378c67b0de1413682685a2a41b12141a685aaa3630bf48d8520b8c2635823e5c5a907c61f2c3d98520a40f13cc60045e780aa179a902c6210845480e235859721dd47fe30d8613159147ee298854f1a6e4a7c8c151f9a5821142327c64f1e3547d637686a29fdf3fbc305511381ea09748dd4aa18cea2a82556c61b0c262ab26b0d0f7222635828f8c2fb0569126e231849b0a3d47be32785a8a3d70c1418e476b8b4a1dac2ac4ff987c63fe251aca350a5a292254fc06f153e225a8f4c54723c9452e2a7914aa3cb188465b460b8b1a182a0e1c1c31b0d172e0f685ca89371ec424d51e18f921ee63dc860895432a843704a9f8fa61e441e3479b8f362a7a8efca8303a2285a80ec6752039435e25f84c108821592786c35121b2435c2038f0ca3b713ac26a8be8a3a713942678bf6a3a313ac5f951c788d6448a8e2c115025d35be6b787a4a38310f468651bf88d619c2288c51121f546d61ef834d083146ce1a8844b09ba45b63e18f1a8a9b118c2a6916ca3630a0c72d51af8e9a4c5a8b2c35122c9421e0a4816e9833421c60c51ad86a232c25d1cb9706a22e8a60ccc190a6614a460b4c19983214b462751ab87c622d269bc45f1a6d2a768d586150c2e2a728d5cc390c3a2b028d0d1570975466627084e51815464e59084dd15f145a68b48bb0a2f30a0c18e516989d22e4a7dfcb0709c62bca649cc0b192631d4648838b0c5a43aa264d17909923efc8b45179a332464c8bc5199988e317426b8beaa32713342718bf6a2f3302c2658c749f6f3edc09c8e5ea2d331342688bf2a2bf135455a515b89aa31ba8aac4db09de2fda2b8c5710aea432a8a7d0c90ae64332855d1571a1a3fb67f684c4a13f427c30a86171545427e564861d18853bf6855909f08123bf28a5c5511771450e30f8cb69c9f393c364514188b611fa89ec5531a2d44c62a98bbaa25f119427a847e8a234a8c7d487f9220a144485345238292148a7fcc4631ff11ede19d83fa8f631ec43db512d8a6a14a44e4512b93ae186c4a351298d2a1664338511b8aa6153c63a5119a23231fc29789d2a23314a429a89caa21319ac3309108a22f112c2bb510983f217a287ec34d1a0d43ee7be8ac49aab19cc6aa50ef8d2619c2872c6130c2e2512842c613210930de61b85330a6a26924bcc979174a14ec4c049798a6614d44bc4c37986e14ec4e650e18fc61efc2e550df80aa1212869c3052249431614191249a2718b456291d11a253ed67da821e9f5b188c7d650bf8c2e42e26b3c62b1acd341e3098d071b0d42e656291d1214d42d630d874ca16311746374fb58b2a3ed23dec7bd0ee942b602a8380a14f18b434186c69963117c658509d86b232a284bc1d12229421e29585370a6230b2842c617150d15f629f857c9b8f03ec6e35083995e3a72821d0430fa541f600f8734a0ef14dc3a250718b1619f488a50698d2a0bb2658c6771961419e1a680910845419633e869ea0bf18ac3254f2f80a202ca6d0c3471b4130fe3a2879915891e6e309879a958b163c316860895431ef47974a9f953e186c30c8aa0953f2b1430e8c3e8f37185c30a8a9e8477444411d44118f36104282ec5b90bf20df282dc0510159415e4dc853b1841414630a8613186d413e30a86131881413688986a2a093185430989a4a0871e8c23c503d887e192a812c3590c32210a811d0c921860ebc85e501d8b1a184c803c1c30b45400613e864a9b3f16343098d9e9fff1a4c2f44ff98aa614727fbc6850aa6491a7f9c1a113050dd62a1837509093fbe3f187bd1b0d23a608488e89183042446048e5821223927f6c0db02553fa60178031044a03746cb4fe581b2036c7f24fe786d611327c5c687060a1b2264bc4770c9f1e8c3e9464d992e1934327860d0f72148a64bc747192e1ecc7c540bb807e02ea7f2c2250066365a7d9cfb3103d3df633d8f7d0fc53f8e10285ca9fc303a405d4fdf8a9e15446224fbf89a613a45f448b588be22d433d8fbe9fbb11b43384fd793123f5c4c24fdb88da049c6504fd78c5a4672644cc930a9e3222687cd0f1cbd1a8608f86a09f7f45e434f4fb9804a035411246f18de243da307c58f0c5a183a7dac1bf0b71078e1bb81e30b713ece3fe92a29f5b))) (q (ReplayFast.packedGroup 6 0x429c5a44f4f96a22de45a18b77089618b48794e1987f6164c19d85b89a8719141948cb585c609f49284c19803e00cc82e437d9e2a2dea0dace19036a37fa19bc29904a5028630f808901421b5419b837d163601fc6c291270a1615742ad917324520ca478582f304fa0c4a19bc61f0a8a1afc3338669066e12121bec0a10c5e0df40f080510daa187c60c86bf0a1e1c4436a861f0d7e050436d4c198daa02242a383f9015e032406380cb01f248a43a5832886fb028460c861f0bd6028418a862f0a8e0ae415d866f0cc619b415582a71d9e16e42878053196a0df46a18339044e0a6492784c90abe04bc70c8f891f0210bc7a74e19826a04fc70c4c5d98ba30ec1a88c0a9ebb04fc7bd4f4f9e9e3d747c48f9100be09640bf80f1010e480278ac54f2365350e30f8d1d01f236b47854c7f8daa0a641268329189f09d41124c198c3e1b5431786bf0cca06e437185b9196a01d418f8705183205ba483d1c9120d306665a807523ba2f648b180a90446241a10cc60504312f66019802f2336477406d8b4f9b2e01d2050c61f255602842a28485090e199c2328b1b0a1922d656182fd116913a67df84e9259d1dc63b88c4e916b306461d8c0b18ba31fc30e91ac8ee34ac48e3451785fa45e2050c62f0c3e028458d86db0a8205bc8e181350dbd1416063923085c709f431f411988820e92050d2952116077428282e3255617ac30f85af0142151c028808908320f7c65d8d971e2a44fc06e843f228e4aa414f864b0d6622d415a851701ba0a7c08c4517899211b462782fa8233037406d8311039e18bc048816f0232052408886710cf22d3c28b927517b21dc41418a0e97b32abc5328ac323f62afa28bd2b10a1e145c93b4b4f8c5e350a28bc5170d8a464c8798e93077a437228bd0e924da43d2282d08b00a20b8c94a92ab0bd618bc044861f07f602bc06280c9018e032c07c87591b5a3ed41d285650c9601d435d85af1a32448c9548119056a05bc3388111211a2f6491585050d322d3c15e928f2296145a846c4c7097a13225ecc62f00ea2f6417d508ba55641b630f8fb78b72363633682b89a87143c93b90cd0d8a4232649c3bd0425313e1538d8c97b30a9c8c5850f0ce21a5c16e8567219a49dc362908d258d145e748906d2116145c82a42e38c3e4aac2f582e3098e132426e846b17b2151c20c8cbb07e2313c25d8d430cba4474321830d09ba0bec8cc9289220e42bc2b78f92989f32ec26484c70a9615940ca84c10d2e4a248cc4bd9a52a008430f80310bd6313a171c61f0c5e4a5401892ab0b2617ac89885471f6e10641ef83f1068e0b8c64988b5916a2a2c9378bdb217e2f62649c547083232ec6e18c92a1d33a4487490db21164a641d9828313fd324e0b7919b031a036431f922b0a0a43340d48c93211a1b147e181351ee53ede32486bf0a1e1c42171c30d232e0a9c287867105b20b8c7db50cda19a0c6c845522b8a1e12f26e1cdc302dd44c60108031189f02bc06380f91b5a466c32586bb02dd2d3e5a7926b229644c45e14b4f969e313c88d81a918fd313e60c91b2969f4a8c17b87fb189e1e9c5a781a91e362dca7bace6d027e3dd2883c67b2546441c36350b1a45642c462a508da11a0c6c67d4b4fa3260d445a7855116a54b5635d92d1a07a3432967caed15e6137c57c5277a4ee3dca965d2a905694b2634a92970ce149fe93a8b3a8ee30bf49649275063a1dc4882926d24fd4b2617e90f70ff620143a88777047a47ac30b8adca58f2e0c2a88b70a58b187411e4db3867236ca949c2a905714a2e94989eea4fb4a249455267a4ce49f28aac4ed22a94b0e2748b3ea57f0bb495ac1150ce1465e35991970c9501ce01d820700e54ac634b8fdca55716dc94352a985520aac01a5299a5320bda94fc3672519335e33d86a30606335a94bc2ad252d4a6e06d83a4a53329d43168a76894312b42508670a52f0abc01a529583c24a1a949c30513f92176084885ca3a309ec0fe50fba32e01d2328c65108e53f7e30a90fa989f3f7c6275199a332474462e5291a52213749458f0ca5234a248d9528f97a218b45e7528d9a5e0ae41548034a5170bdc59c862d166d4a269518d530ff20c148828add214e2b6a7c9cf93170149b65c7862d171942be85786c5212549960848e468d8f4a043634b1b8a822c6a786cc1924ca2f4a611c2f7232649b47868c230a9e2d4a765cf530aca157c0ca8ecaa50f0aec942c2b9054e0bea940cf8b15ae153c56a51939686154c5a05169a3262c3226ed16917422edc26e8bd2a2d345a427184df173149fe7c58adea4cf499c3515265a4de499293ecb2d0d461fec3d38f1b166149de93b8fc2989f311c2a98c4ea4ef04dc73551db89c2476a93ac30515bd46ce5b48b7b16b62e0c8d98b4ca4df2f2c2a78bd2a4d73064935526d96ba154c5af526b9f6649945e952698ec6207a933cf630ff61e9c5688f1b15a932b62a08cac859f2cc41678b2e8b0b151c2c2516783da459a932cbab17962edc8d98ba0a1b3315460290d91869498e08984c0a1b3112c86c4c9194a607b464848b596662cc445a8b2ca1b30d4426e90d89f673ecc68b4f63860a4672611cc2d1ec6308a5d6c5410fc92e4e5c984e524c52e4e5d684d9172544ee273913aa4c7133c5ca525d8032009c031806907060f7292dc67b1a0d495e2739256a277) (q (ReplayFast.packedGroup 6 0x32da0a9c54306e63a540a952bf8c2a14ec3a652b7a56e14bc2958966a56f25ac29c8b5ea5634ac45b9853512d54ac6297852912d944b612880f9015931f689689d10a5e31f2955c3010a6a1d3294fc5cd05921bbc3ef41f384b207ca0e1c613038531662768c58a5331a5417845cb8d16172a931d263249d4a460e88e8ca51f128c38d4347868e365a174c2e905da064c95f8d8f0259403e6548a289c5b38b41dc900e8e4b007c392528985520aca940c3bd210111fe2a1837308fd11de23b8034a4eb016c93a527d8d6a0934483527580ba01847094d178a9e345a937c54102b11e5619883eb0f2a0d728bbcb4f067601d246fc8df08ba45da936c7330e5a07527bbc4651eed3b260b48ec89d8b05a40b18ec49f1b10dc7c6526b82fa03cc387526784ee0892924c543090d48c633b85390e993b360b181691d993cb67968ea89db33b6474e4f3b804201da79aceaf02ca3cea799c1651e653cb60b28f349db3059479647ed9d4e3a747548437035e0cbc1d887ec9d93058c764428d83660a32473c60511cd3b4676881451db13ebe918814502723eba918ce0b0276394a915c02d06fd1f2e29687caa453072c10f5221887a369a6f5c13b1bd548760e2809ca3f7063c0ad51f58dae0ca28f1c5d30ce1471e0838296a0bb00748e34df3832a04c2167d05d059e37ca763c08501063b1a8e3c03106fd46fe0428257045246f28d9c9cf035226128a7c6cf0b0d15c62b8914ea35b256449481ed139d46860e2827303f5466606491369f1304447c4519788760d0411751938cbe347c2dc4769876a1da28c6c6230499461e13d8200a2f3064c0985169884e114a8b2c539023e11e28b1c45d099a47d28afc66f0cc612fa8a5caaf09c22b0a553c4ed154d44e62a18422a2631e4c410510785e6462a87ac2f3103543a614c90db8daa0ca286cd13f2341433602a8d42a17f325430c8c42a16b03d422950b380b64ada857d19103fd42362ef8816891f10a42478dbea117023413980dea0df10bc199838e9b2b04446ca474983121d2282ec13f02723c62744c0ed00e106de0328e89027e06da80cc5391a551bb622e86ed21ed182e30987cd239e332c30581cf042a0932173c2f305cd025e01f80969e9709747a5458581521612304c6130c11182e309860a9b0f150c9104b258dae36120f1c62903c510763098d8682a7189459240e7832e054a04dc0e70135106e20e86bd08351fb62e287ed08913fd60269186904719d485a45778aee208c3654fe18a5a1b827dcc53722c935b615582b49963073c2d548c18a9e460a210c089011e1082274c1270982046425f4477a52e4ac21bec52b19610b3e09f81351c150a6e22f8476852713a48b440a18c3e02841be82cf03c217ac12882531a420a6c7dc829306ee01dc0f0861f04a6151c1ff82510bd6089c7da8d6d005e230432486451976036c212843d223a466c55887130dc64c2490e83ab0e1a0a5c0c280411fc13ee6050861f059e07841288d3f052640647fa8fb920b30de494f501981420b3c0f082930c3e15142d68c191f693ff61fd80749feb0a4c30f8251011a094c2d6864918324b3435f45958116466c06980348527187c12882530b720a4c2ca82249fbb1a5c8df4fbf9b5a192a7dac25104a60a4c11243f38aa20fca7c9c1e525953b061538cea9beb457c56147378e6e3b046fa4f1580de0f12140c70505020eaa786c36708ce1212778c61d0c2e2d62775c6931fb9306630f8c18916b22d485e42cf81420b3c0ba4d43811e350a76ecedd20b23bc41188ffa9dbb3b7411482371dd53b7676e822d1fe934de1828a5a920f1c1403a89070dc5308e500853714052e8e06180cf053d230630f8d971a1a0d9421148b5a1b61b1486e46c781ba3c52264c04f23490b3e2a085451ef6151c1be85410a8a0b3c78688b50a8a15042a381a91e190b3e7c9861f0a82151c26485b70b5e0df435187f9220a4b542a285270d6e028433d8fb5059e1b1c153850f24ca05b4611808b0ee10b3e35187fb0f6a23040b6808b02922e8c1538771059d2e8e5969267174634dc5994fb58d76417a7c9c37d0bd63e4c2a285411ef53e4e2a085470a8a3e4c78681a911693e4e79285410d461fe488285470a8a0c3493e8f930d8a4a049338b2d1746153c5994f938a82151428782fb21293e260c6812c99eb41bc77982371ff91fce14182128993151c2a085450a4e0df4264918b1ef6143c2f58cf5212a1fcc85986c5252113261be8f911f121c5c2a285410d6e0284158816d233604442d782fb2562143c26481b49f2303648f14f8981420df47c4829f1e9f031c7a74f89814203647a7c16d19de0ae267ac75919e91fce6d687f29e2b032c14f437d8142170c050837d0fff15140ba4281a3920a0411686f68087010c3ff437d81420df40ba4c5d837e088a1becf7b0a8e149c1be86d5014207948d28f89064e0cac7a7850f0b6e3c5462e8c0b14a601bc73a4f159e2a43627a7c3030a1e17ac32286a3233a1fe4882918d1f26153c7a74f8985e605b42878e19862e06d2637cc6f249231e21bec0a106fa05d26a1c33b00690df615d85eb0daa0bcc6a1850f0c3e151c70c85270bd60df47bdd1990f771eec5a284e316c11eee26f92c286fb0df45a98b731f2640645c0437d86fa1a8c40187bb0ff244147a7854f1f6615dc89c844b1696) (ReplayFast.packedGroup 6 0x4c7c759935104b209ca9a8d31f1d663ab40798f3b0fda3a740bb931b041209ca9a6c4ab1d2d4d0e3228eb29e7716ec9a28ea9268637541e993451d52036c0638f3b07494d0e2dd93451d523ab43f68e9d00be05dc06d9343269a0e9465d83391d56021c67c814ca6871fb474e826526854d369a6933ca69f205c753534da68a0f3c75453459d5a1fb474e805f02ee4d1474b8193031a06547528e991d62099404180f3269637541db92dca6974d349a54039875e00e29a6cead268a3a5c0c68e99010605dc3f68e9d00be03cc0c98ea504ca065475883ad25b94d2e063807aa6873a940c99348a683072c11247eda6824c1c3f65341a6824d0c74b5221a4423a929a0d3411d664c7c6ea5341a682031c00f91371baa4d2609c8e96a68f3a7c74d8ea1049608a44ef491181b6031c1e8891100ed4d1699c9343818e04ec03d83db1d5d4d0606c809ca67b0514757531f82723a5c0c98ea5032a452a988c42d1d594be624a83948fdb036498881fa85c344dc6ea4201888608ba077c42904da03bc1db820125f200ec3f6420180c21bcc90991ed072216ec69081fd04023a7c01782e11d4a09840bb818325ff466c74c52f9876e03bc214806104da4c2c7c48e99010636fc2dd85d907223acc91192f905c23a941348183244d4be60fd802f025d36fe1368d1f04024c7c74d47ed9d363a8c16d91a6891f03cc1c383ad07b60f647578ea70fda4be4099c049065e03cc21480610f421dec911848f1b7e0e4474b8489091616ec7588d21032a3a7c04281b104c6005c38780ff267a04ca904c01f03f91db68a58eb28c771b1475242738c8a3a82092ceb3085a03d42dd825501ba12241ce92ff1d2e01740c380111d3a09cc74f8d1b0eda18ec30291571d5500460c3805d0586002c913920924c200440fb400b8016003409252ff873e4bfa99fc0771ba94cf60bd817d1d2e0b8475252b582264ad299dc0fb267304e46ea533782724cd60958e96a663122424a9312a65f12dc758532d809a3a6c10292cd1d414cae1e9807aa6530f4c2ef8ce507494c9600d808f01863aac03b8ead07a6130c754532380c603ec06f532182b23a62130c08504c2489a98fc20720df3a8c16d8e9c99db01e467644c3a632130a2b0c17702f605e474b8e99094e044409644c381e6018421380870ac23a8490e84c30f42489c0bf817b02f23ac474b8e9902224be43b4d2ed1d5d15862b08eb1088e33e475380fb01e6109c66c91371d5e00743b487a1244641bc24784891d2e06540964561888e33e407984270ae611443d0922320de122c66c8eae8987109c0798061010e48742b08eb102fe130a2b0d22320de12242b0817b02f23a5c7c48e988ac348740308087084e03cc3bc879d24461584079931da5f23aba2b0c427010e0f6c9398e9b21063aa498e856b1b6a01ec75380c701960ebc2b0906ea10733842dd85df21054c76213879d1b6a3a9c67c83af08a1487612a825704b2097474f8e9d243a3aca98cc3af1d4e013c1d691a4a62f0964214806101ea032c222843f1d623aac043817f0ae61de43ce9317075e100c7535317885211442018cf8a62b0c7c751531382663a5a988c1bd038e0ae2987c0630d82352474e88091d3d4c2e0778070a61303d422b42bf84520afa983c2db1d4541f683e80768e9f098c3a7530584d60a7c337823f0571488616a8ea29ba302146e847cf840a0cb674d8ead001f171421b80f51f1a37549398eaf25f20ed43d0922307220e541968333001e122c7558eb1087a1f3c1fb4f8d81ea099c1048d95876e3e3243cc3ff07ed20ae000800d10f11f3e0bd81791d2e3a644158d94801f0ccc755832f1d4e003c12e80f508520184387814d0ef60ffc3eb92211d6103ae21b85c5010a099c02f83910f12488c8eb87cf057a03ac9139303862e377e0bc8e9890134b341e98ea9088e3a9c07d808504ce017c2e28437065e3a8c4048ea500f60eb41c88ddf1d594bfe1d184b722971b147584d478b8a0cbc21b83968bab17546a34ec987963b4a163cec9058e39d2764c3af07663a2a62bc4e709da315a5d9cbcd09be2eca443cec9110d3e5e59a8eb9860a2b6256dcb37060a2b6a75ac4a9093e19c269bcd3714cd12d625784b5232108c62c585cc845b08b411882291d7108b675a822d1f2d2a9e553914aa5fb151c20c4f87a5fa3e1c2048eaca5fb10342008eaa8db303bc36c9168983300cc0e48c1907054bee2f485fea5f310a42ba83b508ad4bde01083a4a5e710048b4860525df1e7c6ad83eaa5d70af43e75169880245a2973cd211a3e0942009c013071d4b967cf81391c654b860c8815aa5b30c1456b52d7a5ae06a40d0891ea5af28640cf8928931f4b5c4d684e5131d4b5e26c84cf13194b561828acca59f0bfc4b1493985fa0bfc49c52cd81f601ea209c41324414b2e00f803307013cd629c853b183911d622f811f08e933163698cc49dab3b5479a52c389fa32628d7c36f1eed1ee627e8f428a3b0f8c30a87b90a393cfe118822d1e7d3cb633b91ae9b3f19d46cf4f2b8c524472722c1391f61390e09b8f5e9ad335a47954d77885e35da713c0cf019a0c426f0cd3f1745238e4718f2c997f32fc7138ddb04523782713c22d0462389a718ce310c0a390a712d2230721377e974926a997f377c71282371c8914062808cbe9d2b198c1594cb78c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d1c13481570e4647f468285a5042e10d41138eb103ce12e4071426983060054759827b1d3a09c4750809d00be03c41f081111d32020c13492df08523ab2134c183002a3acc138827d04ee3a9474f801d01923a8413d8e9d04aa4d1c0d9809d226e375406e8031005e48f43af8217043a089c0f38d970b3a16dc7558ea706660f8c1d9803d06b9095610482e0845f060c00a8eb304f63a7402f81111d3209c475080f107c20374041809d00624984913842f04a901ae00a8eb3022a044c66985d4802b0f840c181111d32020c08a8113013a334c00a8ea104da09a4035822f22923aa2117ce9d00be10dc25a92de80d709a43998183002a3a841368e9d00be044474c826b1d3e06cc1f08083013a09cc96f822f1d521124404806b1ba908be0c180151d4204441378ea502260374018822f22ba452a134c183002a3a841358e9f04da3a740d980dd013a00c491e821d0c0a09566cb8eaa802b005474e8ea30226045401782db04aa07fa00ac1830192007400a82090f9e37542308ea8802b03c41f0818301ba044474c8083013a00c41348eb1087200546ea832d1d5209d42dd83d3074909d602f80f1253a1d746e88e9f04ea1d22196c0f10b8a32bc196401587c2017c0888e99010602749139223253a475c05c879f1d52171422485c1002a0af41cb848902611e7e1f081111d32020c04e818301ba0454089803119a61e7c1d687dc8f3f4c6c85985bb007a4d3a134d31100be03c41f0818302223a64041811502260274018929d0eba475c13487498b923a92134c0dd04ea3a7c0d9844904d23aa21f0c1111bbd09a666984b7229208ba0c1c1831d4a02e418982d71d45080621e8eaa8307044474c80ff04d2060c8fe83e1088a10fc1008eb087c309a408a811319a6175431f82688403146475541fb896e08020c1c269096a044474c818303f63a7402f8083022a044c04e8cd30b4a1bac7588ead0852109c7548eab096e0f848cb46eb88563ab2134c269096b03cc75642738226044421c843708663ac47548eab22ba465a134ceb302223a640c181fb1d3a017c04e8031005e089474f81b304d208743028eab227e452a134c083013a48f498892de83f74c1c0fd425599a602e4098869323c507ee01781fa813b09cc12a802f03f609cc04e8eb304d248821cdc3b72632375204ec27304aa00bc04e42739d3a097c74f8255005e0892114c43f1b2d07260c5930305ae3a920e3c0b90259071602d856f085603cc3bc879d0fb609cc11441bf837e334c25a8eb1038e072475a8eaf0ade3acc0e28e9f0066007c1cd83a5211a0eb475391570aaf10b47558f870452181419892ee87373acc74f8263010a03cc065843b07363aac302933f07d715bc216805b0782300c22b85570dd506fe019822f232e08041d3842508823aac7598eb1037e3a740e28e9f0c0a0f3c1e983cb1d5e37547538cf90ade0cc497787da837f11047588425075a0f3c1e983cb1d5e37547538cf90ade0cc401e87db1b6e1e7c1038d5b1d360fac0df86051d3d158e15691092251158674e85d91a4111462168269244d0e5675281871d2e060c74c81110172466a1a3c2091d1104ce75483ad068e16ec2e28e9d07b6347c7578e9b02661f5a1a3cea9065e10a41d6839124461e843eb42df9d4e3aa4197842900c2023c1d680f3017210f43228eb305be018c07d93230d8235241378e9d1d3e3a942e2817d1c4a098216fc08f087a19147598ea91d4e0eb405c8cd31baa0f7407785bb0b8a3a7468f826d0d82015c7b481fd005e4cec1a382df1d2d03be197842900c20e4409c92e91d463a5c25380ef1be63e2474e82d71d32099c752808324d508a60798eab1f0e109c22841f7888602e413893230036349a0cac0f300be0f6c6da8ea7032a0ebc758885f25b9004e0bf83b701e610dc0308263010a16943bc870f229a1bcc97481f70452171474e8d1f1ed23a6c15e803b00e236fc74b849500261d22114c08504c610dc0fb806101e64a748eb870f25d20edc05c922525f20e5474b84891b7e3a74975813083ef0184079929d23ae1c3c97483b7017216ec2b192f9072a005474b848902620af40fb906e8433098c10c419589863aac21e808f0172065475080fb0d82191474e85c51d6506562dd819524e63a6c1028e9d00f646940649208832b15840ca921d0b76130c755842901e6018403182290fda3a7c6d68eb30b8a348474e4229887a023c21480f300c202e406f82291d3a171475981d704ee3a9474f831b237d08a605c908b04f63a7c75980850452444a3f6c085045246ea246c0f10ac2420c0cad2731d3502e605c934b1ba902e605c8ead268a3aa406d83bd1d4e205c2eb931f1d6502e675680b908563ac40ca8e9726723ab405c84271d5610ac75893451d52123475783d1251d123675680b908563ac40ca813b1d2d09ce1ff83f481733ab40798f3b04e637542468ea503263a5c05c8ead01e64d1475487ed1d3a05dc063813b1d5e0f4411092cd1d3632bc750448d9d5a03cc79d82731baa02e43f68e9d00be05dc132848d1d2e065496e8eb0891b1fb474e8ead01e609949a28ea900221224488818d82763aba05ccead01e64d1475487ed1d3a036c043808301723aac74c8341031a063c0c88e971d4a3ac40088489091a0e8c1e88eae84e709cc0418e99031a4d22139c7ed1d3a) (ReplayFast.packedGroup 6 0x488c3d080eb1d3e02343608e9d0c8a114c7598cf904ce080470682071d3503ae75480e30016375475680131d5648cc3c491d7031a065474e825f0ede03ac0a581c5857a4c0c74b419580263aac08880b903f61b047598605117506360098eab1d52002c6ea8ead076e044405c818d1d3a09b46cd81fb0d8217cc4738eb2831b038c0058dd524661e0c91e81b304be052c3228eb3072a086413792f481df0af4161931281d710a40058dd501e6016c751831f1d4a0e54161826124c21dba009c1110172023c3608e9d1d5a3aa4071800b1baa191475982670402081c74d8ea300260a648b9831f004a00640328ea503ce3a5c16185eb05e62262009c6451d663ab4323864919a61afc0058dd504ce08041038e9b02663a7c0098eb1076e038c2098ea7065e03ac0778652826709ac70f41119d52038c0058dd519a6109409986bd032a07dc3228eb31d5a063474e865f25ce07142ee85f30bd6085c755843d1d62004c74f9305022219c210bc00b1baa0edc079923324461e848b484531d4e0ffc1bd847d263906361138425001637541338201040e3a6c11f8e9f002606cc0c64201801637540798d9483ef0a640ca41c5a342469c128419581c61914759800b1baa3ab436380150172065474e81bf9d46085c99b4195801637541338ea3063e3a940be814b1d5610f48a5418d8e9e3ac430282008267334c40640e39d5a04cc3228eb301c63a742e28ea90b76063465d8eab0866021c03482670016375402d8015017203cc0ca826b1a920a7c220823f1d623a6c10381af02fe489c93081f1057a4cda0cac0f30266191475980e31d3a171475485bb031a32ec7558433010e099c0058dd51d3e06cc30281951d4e0ce440b83a702321b1c758822704320fac6828eaf1b464d320cac433077a0cc4979418d875a038c74e86451d66099c05c8069079e0f2c7568ea7031a35240df8e9f1d6202140ca41bf817201a46a48e9f0016375475785bb037e09548cb41bf9d5a15d42ab413381c63a742dd8645052a3acc2e28ea9037e04ca0c6c44108763ac47558087032904ce05c8133088206320dfc00b1baa0f3c99e419587963a9c1e78eaf075a002c6ea817f0389063675893150c7504ce03480df005a0e92071c5bb017209b46cd864701c64b9c36340e39a3e43d47b44045a32207f2008c07719ca4bda007c25d244d002e0058eb3001e3aa41e98ed300424692007c00b1d6604cc750921d1d5a03cc1398e9702f60174214813b1d5e0f6c26492731d4e3a6c1d7800f244e488c07182691d3a08140ca400f810a217c74f82050ac1002e0998ea104e63a5c005818d1d523ab40228e9d0f9e003a005cead085a18ac0998ea1243a03cc1398e9702f60f4c75181bf1d3a07dc042808701063a7c7558e990e3632ec24485bb0016004475282bd0d8507de1e98ead085a04cc75082731d2e07dc758813b091a3aba0fbcead01e610b41398e9700ba04cc750921d02f60f4c2b9829107fe07dc1fa8eaa83ef3ab42648cf8837f0f4c7568cd30bbe4ca46728ecf037e0d141d48fdd03fd04ce99281f702663aca0fbcead017207dc1688ea909863aaa099d2cd088e3a9c75683d31d5204cc2618eb105be3aaa139cead002a02e4139817925fd09ce05c82731d4203ec99282bf05a209d47598eb1087a4c3a15fceab09860afc75442758a9609cc75084471d4e4c9413a81c701720b4475982e107a612ac69383411d5e15fc99483bb14564cb474e42e184e63a842238ea701f604cc03d42d1887e09c499141c7802a071a15fc2731d4203ec9954273802a02e466982731d523a8c1e9807b199a04ac8d280cb09660b4c01087dc84e709cc753828b809e1fda13ac0150ae615d43b48eb084e710a490e80f3002a0ebc197827525da3ac42b9827284eb0cbc1d78429243a03cc757857504e73a8c0308015017204b48e684891d4a0e3c18d878724461c9c91381ab01060584990426988520ebc19e404587b6130c755842919b201ec6da91a501c63a840658ea70042488c1d787a110f242d2007cea904ba03cc0228e9d001e171474d8dbd24c21d6c14585c9057e089c75291c91d3d01161ed80450eb6488c071c42900f636d48d280c91d4e007c1d7832f03fa16ec1c840459e96172418a8ea51d460b543f5403b9d52032c74e80451d3600ec7598f8d1baa123c03d404584b2018407984250196005405c800f1d6610fc2228eab1d62021c199839b02fe4a743bc922723ae1bcc911838f2662122c15e8eaf01c601146ea403b84b210fc75584451d620e6c04380f3084a4c5c6ea803b02fe42ca12ac4b70ca508be7b482299d46085e16d934881ff096400a80b92426498407f8653057a04aa0abc20904b203c402d85bb1056055c3bc41fb84f617646cd418386723b22088c2d11d45005600a8e97003a04446ea813b22b23aba0abc42d0bae3aca088c0152691038e071807081ff08241a380e3800a07c204ec4a30ca501ae22084430ed9005604e80ff0062044474c808303060f8400a8eb304e209ec7508e9d01e2017c03580e31d5207ec75882291d561464218879681c7060c00a8eb304f63a7411782771d3e007406482711d4209541c982bd017204c40c180151d6609ec74e82771d3e06cc04e801d019209c4750825500be044474c827d1d4a03c408983e10106045407f802f19a6)) (q (ReplayFast.packedGroup 6 0x147a28cc537213913361ce869308ca12ea261c6731f5112e62a08580896b1ddc8f5448f8b16172a246c1d11bb5122e31187e488ff14e408f916288c31b4c29f858288a7391472a4451840a06bc11b804124d91126309861b1511110e2c7889e847b0c0404a853b222208f221dc6750cee2fb2209c59904490fae30e92aa87d317e405043e189de136c2738be88737476c8e98beb09b2311a161c08524f108b6161822d1d6d09e62c890ee840709e4101439785ea206a1cac2f907270acc33186a886bb0a9c3b843498f7e172a1a3c42908a50cf68b990da865b0cb40ba43318a66445a196c5411ea50c6e3099254863324d417e896085c30c0417f8a8485bf0c0453c41c5887a0712168ce73080e39c2147cd7b1f8d073614781cd146d0b0e048822d1f2a08dc7d342bf92ba0e8a0e6c1cd051e0d44516428f9e62073213ac43107d109ce0438d7684e30a9c760921e84d722dc0f0812484d30aac097426192ba0e9a12ac6bd20b23eda11fd2a9169e19c211dc61d0c322ae2117c4df1a5508a6017801d03cd087602691a484330d241fd42178a864792100c6210da644320fdc6190c2630ca0fbc68d099a1bb20e4c35910d1071e0e8861b0506168c82687d50e86051410941c58676365a0dfc2ff12d506566b8819509ce13b462341b389ce31620cacd7118ea35c42708c4c831b2b142c790e0830f3a4474986c51cd5004e033801282af119423f414b8602187404a853b047504ce1b49248824b189c2dc4111860a145a07fc6630cc2244c15c80eb869a32c205ec34d089902e62868480813b11741ac853708e5023e17e882280d7077c15c405b81f20144057923f0a8e27a495d403b882a1eda007c0f1001d005635d8174801703cc40a4007800e3a5c0059338802706f46764007800e03840058dd500b6005405c81c709123ab400991ed00764cdc0a282291d463abc74e82d709563a94754817d04ca0edc7ab403b9d5a071c214842b265e3aa2009c79d0016375499e8ead038e002c6ea84ab094e3aa475883b70fad001e0358dd9038e01ac0038ea9001637540098e970312027475840139d5a00ec0038ea9011e3a74009800b1baa12ac25b8eaf1d620f042b780ff0f424c22035cead0076001c75480690026023c74e82590016375410480f1002a02e40888e9f00d63a9c01e83bd017a42cc3798087001a47dc75581f108760af4679818c80d7044474f808d1d5a00ec0038ea900d2004c0478e9d04b2002c6ea820901e2016c05c833900d6489c0438eab087633cc06f8ea504ee03ac2dd812510560eb438d40eb800e3aa40438eab0876205a035c1111d3e023475680071d5201a400980b901d601ac1d28cf301be0e8c7528277024901ae0058dd500b6004c078808f1d3a09640038ea908763aac10484411d6234543ab828f062a044474f80b900d62ac4752406b800e01ac75441119d5a00ec0038ea90026023c74e82590016375410480f100b602140d98dd11a36489c2dd8d05242602f4753833901d632ec6d78eab1d66181410e40eb80163754009808f1d3a08247569213017a3a9c0038ea9075a0f2407f40bd807a0ef4985403b8016375407586530076001c7548f7f09463a9c05e8eac81df175c68540bd8016375401e80bd000e3aa4009808f1d3a082421383bd26163aac3798157232d03ae0038ea9002a02e409684b700771bac75840079d5a0e1c009808f1d3a09640058dd5041203c405c8f8d00760edc2148eb3000e3a7c046827701be019474b817b104e016c91390b306324984002812303e1001e0478e9d00163754009820904b210a407883b70bca16ec7c68eb3070e00ec00382e31d49001e0478e9d03660214214800b1baa0edc0098259041203c402d80150172001c913831924c2122407781f0800f10a40058dd5076e004c0478e9d04b2082400a80b9030e3a5c07581f10e7647dc3798347000e04b4244891881d7061c0e240e3856233b2047c00b1baa005405c81be8027002c6ea8ea10026023c74e85df045d023e7568ea1002601a405c813301c610b42138eb31d5609c404780de81c73a849a18ea101c603ac74f825f1d5a03cc0058dd500b6052c042922724c21dbc15e8133002601a400a80b902223aac04780df04de063675282c32669044675080e301d63a7c12f8ead01e6002c6ea805b0222052e09980eb1d3e06cc7518ea1002601a407180b9017a0e54137831f01be191414f808f1d66089c75586050e9d04ce0758e9f04be002c6ea8ea31d5a03cc750801301c6016c21284410876110c7588eab1d6604440e481891d2d044630280851ad503ae0058dd501d63a8c1038e9b1d5a03cc750801300d2016c05c8d4902663834220843b08860c7c7538eb11d563acc75283bd010e099c97840eb9d5a03cc750801300d2038c05c8ea3022235240758425088210ec2218e9b1d623aac75981af010e36f413391d7031a1fa2088cea31d5a03cc750801300d2038c0058dd500b602e474f808504be371493091d70296044406f842508824a74758818d8392368c74b41119d3e023c43881111d55052e74f808501e6002c6ea805b04e209bc7598ea5072a1142088c5d71d66181443940eb9d5a3a8400980690016375405c8d491c1a10ec7538eab007a0ef436c401382223aa4071800b1baa02e475680f3076e10a40098eab2466) (q (ReplayFast.packedGroup 6 0x1b5465240259cc215cc72e4023840a3942006c00d1152008c012802700b2019403181351c2d01662b981b6804f04fc012c02300ca00344548063004a06dc2b98e2a804b38042b98dfc8047003475e40198c4227a2006c00d000203540699107062643a2006c5f9004e008c02c853f0a7a2ff427b8579098e00642a080d707ee0fe4069926f0a4e000401281e7070643d43cd807112220314441887d001a06da062c30103a2355448b407190a220bc42288312436213202cc0010dae01fc00c8025040232940f3805924ba001600282b880b301fc00086d70d7e08046528647003200940f380d5043e0314057807109ee13f402c803d028e20bc08f8880828f01940318cbf026e08b202cc019004a079c06a821f018a02bc02c888910ee220c440887d0a6e07da038c0010dae01fc00c802500e243d2085c06500c606d2038cca503cd00f603f80c50032170c1728201015d0036034806511c6125414740058cde3d0a000c891000a1a9c01e80010be623a2000c0011136224400286a7007a2ae418184c70d4620143bb8517001a17cc43d400d807a17cc006403d91220014353889b00fe00f42ff8071033e06a445484fd05ca080441f885110922114812883880e3224400286a7007a006401281e7250d01660328063045a04e465f403d913601fc2fc861f033e499458d8fa2801b226c03f819f24ca0b947d14005800a00342fc8c99154214fc92e400d8212391c0068109113601fc172819f106d0036000889b01aa03140328063053e21ec1418fae80032174435800509ee2194435885d000a13f44318001026a21ac2638c1d105a217400284f7001a1fec3d3807f1aa214dc1008860801b43dc33f867d120500165fa889a8003019c03280630002381c09f8f1680033074436882d10ba21ac263806900ca018c33e90f710061c640008e13028e171470e83d51c2e38442148047065e21ac42e889b035222a427e84f7033a069c41684c721ee1fe4339806500c60164413886510c6191408e845d059e042c12c86e68003226c0d4819d034e04fc000886b105a131c42d84350925000645480010b8611fa000c8a910d6217427e882d098e226c33e90f7100a1ddc3fd87a7001a0004002803d00e2099412c831d0d5e11e44314071905a1a6c4488059244e498456381f0801b21ac42d85c5105a131c44d810900e21bcc37a86f923ee1cb43bd81d5216600347b181f083ab21ac41684c7113619f487b88050eee042406a806504ca09640f7831d05fa075422b8f9d25763c6242dc06900ca3c82416c87510ba21ac281885a88ff2174435889b08fe13dc45481a5105911fe4168c5910ba21ac63188a90a06219443a847f10c5318e0d2889a98b321ac42e84fd10b5311e3378484987b02bc0b6486b90d621b460ec5f310b921ae43588750bfa2172435cc1d10ba17e44354c1d983a01a403183dd10b930762c5889120ca1fec3e6869b069a169c0e7928497ff19bc15c44df8c32137a5fec5f924b9147e295851e858f01a40338065058e32825fac1a911512fb66ba891297d31b4c3254ac7857a0bea55cc06700ca0bec15392989563082c71f4aa18a7a4b0a516c05505dd274652d83011295267e2a2848692c3032c05749198c7a45da1c2c3850c1124464888d6882cb05940b18006922305a40b18ec2886710b421c843321d921c6438821c91ff14142bf4871837a17cc43848e78cea19dc63148c589fa22ee29e8486913f43fc24244779fba11da2e4c66b0b910a3e6bd828f1d7e10347e848998c5244d2374c99d1356267c7a286e890f30214043906a90e710a4216842721c521c60268870888b11142b44871a33207f2425c673255d00461e993290bbe00cc00880c903f9180e01c860302a920ae5f18c1d06aa30f240cd0570a7214dc4d54815860229b2406cf3f000d064e0c988191f2120268ee816c8fef462c18647ed810a095c91347db8912455426a8c0a8faf45545fe84eb18e91f3e0c8843d233600c46cb479f883e364c20c479d8f3a310430e8ac68f3b186c30c8aa28f2f47fc563861719290afe15f85e88f131a0c2a786ca838719d40e14787932614bc5ff4779867204623b8c01b24551dbe0a281411bd51db6044824a84df0c4413790008ed3049c08d4767836206bc80f475f88ca330a2e4c11b0b2d102e0d4819f12d910167af81351f6101ce2e48bd1033e2742001c61d0c321854001840b080a3ba47828de71dca3b6c1328072822f045c0ae449988c6154c24c475d8a8645f228cc6190a3111d6295847488871a0c221475789fa1d9a25cc6d7097100e621480388e9f03ec83e47498a864862140d1b7050114062a185008e77188447f47278532463219bc623066d1c8e0408ec68a2319cc28846ed80c63fd2375c62318fd1ba633b884a8db3111476546c58c322a82361c6cf24711b06342916a8d1b13b48ad4285886e0a121f0c3e11f91197e3098fee855b0ab4894465386720d0c242463b97ea15445ff405b848a016a20ac053067610541bf42c78cc21ba2160c2c1058e0ee41da83b11ce50b06160863b077e0eec73d463ba1a20f0473745e5918a428a2bec6d30af90e5636883948bbb4ae42d545c9834206a44c344df8a660d6426f900e8aef15442bb45c18c460fb22d2c763059515be2a28f768ac307b410845578dae43c228fc45f210e) (ReplayFast.packedGroup 6 0x2ff60ee82d0952315147868071090211a41734a8d95222a3430a8a949523185c30e8be483df07bc5488617181921962ae886497f30a041944bf795d206a458f4bf5938a14b44d24a8786022a1a5f5c52f185d2f8608f800697bb4a2c3644b6b85fa29ca5a1c30d1f2e425258bc52b162d2bb62418001158f14f428643078b620c1a55cc05102e9299e23684e891230d9c4484a29946214ec49249458a6e248a448c59106f2224249cc52f0a7630c248bc19721ad13a634b84e89207067c8d9430788f619c20c7c18f060d23a682d824e91cb0b9c2c9835c91c3136c2738c4891bb0bf417f894491b714dc4d348898c2a0f8c61f4319863222241808a6691b300cc01081e691af14ec60d48c188ca1312445c88b05d922de2958537146522a629689ae905b01ac416489f8ce21adc240489b8b8e0a02448c2d10925223e17f92be88df08a4237488b854e0b5c15a487789b613bc5a0428f90ee0a3c606488985fe0c62441c52b0a622dca440d2bf1fc226ba43bc28f0c2a2f8211ec61d047921d629c852b138921467c58d6723d520fe4a7853b15d520de17f92308b9711ac2e5422d845a21d44c644b985fa130a0f8cb4d01ab03540f88acd10a220fc25c887701aa07c45668851107e1a0441b487d8a96219241bc4c7168e21f441b867319561d343098b4a90fb14f41808a691696188c3f286671ef2341a43bc0d512c5219629e8864907f258c35187f9220a1fec5a38877168a20fc4358a691686230443dc30321d121de35187f90f5a1fec3e68b431696184c2c686c10b422d041a6875f89e21d7a432c4f10b012146432885090eb08b429a8bea90a303544b186a30ff61e9c4288b3e90d70c04411485188ea2d0a149c6d305251bc65948963034a2d120f8c0d503e10a4e29f858683e32ca40cf896281ab07c406a8293097313b45a24293959a1a045a3887706062d1435187f9220a23045a140d583e21b542a080d5052621ac263858685271a0418190e910ea2d1a06ac1f101aa2bd457b867b09720c0c4288292897343a452f909713e50a4e378854b097213c4577855315e103560f882930d022d1c06a830310ef43a443aca6913fe425c5a540d581aa21ae378854b16490a4e0f88af50cf60a4c18190e914be27cc84b8af6852719ec5768d530526152c0fb846115d518ee31d854f0aa62fda3a7c6f51e8507c64318acd03e20c345a3874f168a13b443b474f8a8a1d3c43a84db10d521d633991010de21ff42a58461167a18647f08b428e9f1b4c356874f0e5907c61868863159a2d1c43a81f1168a21de378854f168521d62a086d30d022d2c309874f14d2425c4ff474f9696188c35f865d0cca01d40fa83df22ae344c5a4910b25b621c43a7824c90db1bd424048518a8a2142435cd01168121462638c0110a121962738b3e8f77139c57640d5898e03543dd4293898e0a4c06ac0d51aa505ce2a3817290c74b5459448618396088a42ec6751a81216e4ae87dc90af0154168485195f2136c577484d88ca172a424c2d1090121164cd84ed132520fe4b18535168920e608d8375006920de4b1852f168520c624280d308d2119c0ef81db006917669678b2885d317642e782e8848f05d40298246905f20bc2dfc5bf080e100477a45bfa132103477c400d801a16fc200840d1bc920be77d90a90812426a413c485104e267a416c1db05a1209e232850c8fe31514038899f1e8601546c547db981e136c5fc47d789b62f723eacf8902dd1cb659482fd14d11c6618b816e8df3035c17842bf8cd619bc15f46f58cde47c2379c0f9016119fe0e88f6f05061f543a190f88003000444f45c98002172223bc00108ed09ae000826a8b2f00042cb45cb80023c4a12ac00104a908fe000823e84e30004138433d80020cf2291c00119d9038e00080e2892b0004866449380024b2223fc001116d11e60008d4288bb00047c9435d80020d7222bc00125510fe6000905887db000494643eb80024a5a1c1c0011115075e00081d686b700048b942e78002448a06fc00101bd00d6000803485a3000487f42c78fb2172a162c93912ee0c0453d429f86b2262a147c6190c262f92116c5390a62264a10fc2d722f107de28c8a28828f139c0a341f18f762d320b9c0a90b0a05cc1ef852283df186c3098a9483ab18a40548250836f1a0442541478a322daa085c7db0fad0426310913481af4ad4096400d85a2378a000c001001a0be4448407f8d52198c15a4069865e0d6a033c53d0a150036006885680cb189416240638c323f8201ec6d70655003600688e9001a0424031888f00ca236427391010ff61e9c03388a911b2042401e8fa308ea2372033c00d00ca2364273856b0a1e042a032c109001a018c4478673000201fc03388a922421fec034887b00ca1b544f487f10a8a235c1f58fa280d3019c3118001001a22a403f86d507da06847d14067800201fc36b853d0d7e32e4032c109001a018c447887b0212187c470921b11c9018e00680630212236c26d800100ce0194173810906061bc42a988dc80c70034031806900ca119434b84c11942131c2a58cd700ca000403382e680c70004033806511b2018c17384e700020c0c378854b05e60b1a031c50b0002019403182f31da103562a584b881a7311c15c40c5857219bc4894071857219bc2404059a02e3a441039054804f)))) (q (q (ReplayFast.packedGroup 6 0xbec075861919aa2ea2075d0f70ff61f340758bb5098614ac5e440bd8d0243dc3fd87cd0d5a1abc0758bb50a3232a405e8ba881d703ac15d422f929a1a8c4028777045e25f44c2869b05f6246c1cc88371a82145a41bc22f12fa26144f8894c8733187c35187fb1502277430b89f9073220da48dca61123627c46b08b4293e3067c499491b9502246a4a6c22f12fa26144a68d9b13e2297430b8dc515ce1a6c17d8d6115d2355430f8399164526164be822f0d360bec4c289f70d36296c1f48a6094b71a6c1f48df314b60bf46b08b171aa927de34d89dd05fa185c6aa83e91be627d429589f6930b25f411789f114ba1a6c6b083e915d125f634d929512f9246e6aa891b0a5e27da4bec22f130a25f44a58a7f160a35543098b43833e256a53fc62312fa2614117869b05f60e6453f483793ea20dc48d4a7f833e2f324fcc9f91b8a246a4c2c69b07d226124f0cfe701412616117869b05f6188c6f586a30ff61f3415d81cf1d1a2fda4bec22f0d3625f494a8ae892fb1634309869b1baa41324bcc21d250d11765f688a506ce11723fbc45b1ab90d2e3178174845f0d2c5a1822f033e1a0487b891d100a1ddc088869b252a24d2117c68121ee1fec3d3869b06962d0c94a88010f2625e411787f70c2e0c64340901916591fde53f8475150508be34d82fb06962d0c3fb9295045e187c1cc4979923e08d42f58984846b07b4221422f8d0243dc40087410ff61a6c17d897d12f2143c2f5822f03422ec408f8f66845f1a044c0893712ee25ec4c2861700de07b42b0822f046a083a4bcc9e10d0243dc3fd897d10021d0450c8617060237145cc806f16d625e46aa4b6b82a6073c2f5820f03da2f3a50cc1a11509278634d85eb0b7a3f5a4bec673123e28644be89e088af0d9c22b4b4386961a6c05087f78bf20d2a37acf69230e192a1a5cdd906962cd40cf896e873314f46628d151ba236621a5c69b1bb20bec6f1834b1be60e6437a86691bca366237aca63163608043088b6b036d0e660d48b7c86971a6c17d834b1b6e379c172434b9bb21bd434d82fb250e077c3fb834b0a8e2d0a1a5cdd90d361bd494387f703be0bec15a866f0cc60aac8558d4b0cda198c337869b183a0d2c61f8ce3073e17fa1a5c69b0a1e0e641ea834a96870ad433686630cde353438c8b43183a143c1ea83cf0696370c26247f78d360bec2848b428deb1a6c17d854523e22fb437a84810fee0a846da8f971caa390c69c4df3857628b45f64deb963636dc6f3c6691bcb06e493992349bc7376459a4ddf83a229aa6edc1a10b793766340869b21ee1fec3e68e8d1bab073c9434dd19b6a06e26e2c5351aa936fe1ed81b89b6f36641724d15998a199c2424ce597d606da671c663187e0e6422b4c3d839e0d340ea4bbd85fe0bf449e4bb98262338c0638c3c92970bfc4a54a8185fe0bf4499497d8c2e4aaa435ca8112fa2ef4435852f177131667788a76983333944d04bcd9b6e2532135c30d03e90496697826b024a19b403549cd939a067c7f98bcc97eb19bc68a40d58d36035224cc685093118360de860c87f30fe4548c8a517e9239e4528c588e93229454840718a8a01c2362c67311cd14c6233874880971adc025817484e70184139418d8c5a0632117c531045d002e0bf800a8c1b007c60c451d8a5a14722c2c5370d8909ae69f826a88bb117415d41d583aa18342c249cd930606a44e64db78352256240ac81512cd36be6b6812e9b4729dc18089729b3725341808a5c85c30b844c04d9583522e021fcc8a507f12a2659c898785fa29da4a3c94715120c044c3494785fa0bfc4a34b5d89ce136c5ae4d9385fe136c4b44d8b96720bfc4b94d7b8c4633126bbc35f22693526349866d1a92115a6b5c693073a1194279924e9ad31ee46ae40eb81d62fb26b3c8a51ab7031462382b89a930e7c2f44d43839e48326a0c19f0b79349e03a9157038a1312582cb050a7214ac4ab4b05960a14bc4a94d218cde1d2468a4d1b836e2c7a68ac37508ad0656263858703292d7e5af852916c1342e68589c90a5a26a2685c52f0a7630ca3dcc37105a21ee24efc91d0602277a0b9c34d02e534164b7830114e533e64b782ff166933ce29e920698e313b46384ced8a8a481a60fc4db18292ff61b4883097eb031448981e517f918ce1228632899b13cc2664beb97ea14ec5f54b0789da2c1a374cf450dd214ec60bc52f182d2a1e5438c1f1245339629489a2983f14b44934a878a7614bc51948db950e3cd446d48a9915226dc29b89a8915314e429d8c1e8dd31abc7a288a90dd1335e495853b146d2c4e26d8b1299a73ec409e8e54998713cc64e4cb185ca0bec6c848e98c4623a43934b37966e0bf453a4caf897e0f242624ca19d8a3b6258bcb1716112dae5b1853716a9298e5b58b3491af298c46b4b0789ce2c1a63fc6d309fa43c246bc8d713652a1e79a89b491bb2374543898292e329d4180897098c7248c30a892e98b32fb4624c2b5188f0dc41b08456987f19bc9314c1d88ae0ad219ec0c9018e032c189833c98372b2c17e8a5a9647253429c8ae294c714e429b89a4896b440425a880494c32c8c530861314c52c8e30b861b16451126224908517a9303e27389b0955b43948954aa989b62db2514caad1552185c6304945945214e44a24c0d925a14ec51c4be1812a2f82600c8e90499) (q (ReplayFast.packedGroup 6 0x27dc39b4a819c7e411c1de905294ff16dc5284a6194c238f41da8e3894c30ee41e0904a94bb07b45f1426584be099c132906294b7368c6aa4a51a4220e024fcc4231a1927de8c58dae93e3175c16049dd892a0cec0ee8380870b0e14746441786f644cc20b88aa939f392474986051d0926fe7188e3a936f0ef41d98fcc9367015415d49b189b22ad24d6c4d9148d228617988a09347291c4fd87b11499264e10e84c901a51c1e3868707075e1c224c3ca3d1546254e0378cbe91fb0d9c1bc85b7130117962f2895311fa397206ac36301a9261627584d918e9260617988a107d925f64be8e5d076a39624bec3b91bd925ee10e82ba92ef0874264888b857219bc241430985f243d4153869106123464445496d947a0f8c52649698a72047c1aa90431b1125660918b2092ab14e429589ca92a73bbc1d78e56929b0374928431b8cea0c6a23fc47f07d6363a288c51114651ee6299852d0a76270a357c6af0f72305c4ce494b89b6309a494c9290a7614b44a04929927614bc54d491b923614ec296896a92372d44297896491bb29bc2958a6c918b249c2958924911f25ec2978bae8c131f348e7841d236a182243ac87518a214bc4d948818c6a15f243bc52f0a5a268a436c9cf0a5e31ea435c9290a5e2922249cceb0b2e124a428c4ed09ce2ec2422c94b159505ce0b98f1a907f02340448250906f3c6c1a68fb6896b14e425a47bb8b1a341c61e8e8c8f73185444046e98d561ba23a7c61516a91cc633682ab055216e41b283770069196e30a8a6a8b433c34069837907d915be317844704a512d6295897e87bb465c1ee42e183b60fb20a9c58d0b42450432d40eb918a1ee40ed800481ab2fd415a40bd81aa02f427380eb02a6055e5da819f136d054e0758153017a13b427780d502ae01cc679819f1331055e06a8b9f19e62f42075c0d5017a139c07584ed05c2316a0a9c0bd09ce136c06a869b177e312c0a9819f137d054e263873081ab035405e84ef09ce15bc0a98ae30f76055c30985f91611055e4a982ff160a130a0a9c56f017a13b427784db01aa131c0a9874f106e055c422853d235e253c41f8aeb05fe12d2422cc9f15e520de27784db0bf22bba3a7cae515c22b9c29e91ae82a715bc05e84ed09de136c06a84c70e9e20dc0a9875f069a211492d8af4908b1d7c1a686730fde19ec34f8d070ff6256c4478afc82a72c7c4ac815305fe149c0e1834d193920de26d8955106e14bc587483785fe2c4c30984c28e9f2b945708cf315cd15be07580d5017a2c1c170c4c710a1054e588920715e5035606a81530d0202f427784e7106e0b8434f87f9220a21144a6856f0e9e185c59f8bbd0d02212c293923a908b139c26d819f13591d3e5478f8b0c5a17bc555456f817a1a040a980d509ce29b45b1909714050b8605e84e701aa2cb20dbc4c70e9103ae05e84c70d361cc206ac153017a131c34d84db09de13b406a80eb0e9e131c5b68157153a2d141b791af0ade149c0db82ff05fa250a117c86d137903ae06a80bd09da13bc26d81530d0203ac29e822f235e2ca2117c5f9172903ae542822f0c2e149c2a282e11095035605e84ef02a61a04263869b0ce61a7c3fd87cd0e622114075875f069a107406a88dd0fde1e6c5f5874c81d702f426d8b6f10ee1a6c422868101d5211634d80bd098e1cc4340886b0d3e1fec27684ef09b6054c48d8969033e21124b4c7ef0f3625a446e8c371a3525a6340869f0ff6341c1a68f770a4e023c0db82ff1285246e05e8ab318e226f4047886d8a5e31a2435c0bd09da13bc26d81530d02131c34d86730d3e1fec3e6886d0e6221ac3af834d083a33cc5cd486d97322eec3f79181174a0b8495f89808fef0bec6594153817a1fdc0a984e7106e067c4b347f782a61fdc05e4153923602f4263815303c200120a9c0bd09de03540a9819f10d903ae309858d01d64454150924490db1a0434f87fb0f9a02f448d84db106e21b44b4875f0fde0d34824841d19c921b6340869f0ff61f3448d883710da1d7c1a6841d12dd21b60a980bd106e364a0a9c0bd09de20dc34086730d3e1fec4b681e102a621b45c889770bb24afa4b6c681017a136c48d869f0ff61f34597875f069a107459a491b817a13b4273883712362ec44a6c4e709da067c4d8491b817a13b427784db106e1a04339891b0d3e1fec4a681e102a621b45ef888f132525364a6819f13252536340894d16da1fbc82881b70a4e30dc87e8f76929b0bfc4b6491b817a13b4599486d83c20dbc09248518a82326241bc69b07d21a0441b80bd09ce13bc34f87f9220a1a6c263873103e23e2c31685f316c920de34d80bd098e1cc43fbc4e716591cc62a2886c896b1854261422f977646bc5cc40eb8d3e1fec339858d1a0e4c9c1a687f6817b08bc56e822f017a03ac1178b3881d7067c4b940bd845e1a6c17d80bd01d620dc6ca40eb8d360bec117868121ee1fec4028777017a03ac4a689870ff24414310830d10a21cc458d84b5050606a456047318e623642428c62112361b4c428494d87322d9c5c3851916b1246e0d48a5081d71a6c17d822f01d6365405e40eb85ca1cc41868d90817b1a04117869b05f602f4544869b07d203aa41bc61f163602846df8d9881d72f5422480ea873311746f940bd845e1a6c05e83e917a902f6117869b05f602f411786810d36) (ReplayFast.packedGroup 6 0x143c15c866f090a1af419482ab239a198c00a85ff0c96175c0de420385720aac8e688a11302198c6a4839f037b3d4c460418185f20ae415581811ef6436c0c3d1cd0369060600a82b9055619bc24086bb0652198c33791cd122e457a06ac61f0b71009e27784eb14a500560138181234a01ec317801d01f600544048328807b088c1bd87710e4a01c442b8480804f009c0c381bd0bee009c0c08187037a0be44d985f101aa141c1bd8381007a2c648f480330676171c184820281ab088c17c88a50576035415a92150cd232da0dec1810a1614342e180a100a608fc1bf8339037908fe2a2816f114a1b543ae836301aa33545ec81e7130106f62a2816f014241740de921523ba43a20dec0a10b86014c1bf833f220e1b543928735057219a433188fb1989061e0de8186844715142a3837a837b1b5417c807e830f009c36a8181030e02840de8071057e12020dec1810142009c36a83e106f61c448be4187804e06042a2854701420dea013c181037a009c0c3822305f217c45f68cdb164a141a111c71b0302142c28688a5018a194c39d88310b862ae44b083a2830f009c36a81bd0302061c17c85f117da141c01e8b19061236a40cb91e71215061e36a81810a16028445280c5122620c433086670cd62ae435f814f11f5009e11f86d5030e06f40c08bed0aae0e6c38886bf0c8e0c9465c80270446462c46c8a9c847f1b540c381bd03022fb42ab839b0e22009c03f82c1220e07c20c3c2230daa06f40c082f305f202844cf85ff07c21c4435f8cb90c8e190431088d903e20b042ef83a3150211044a68187150a08240e688b484471b540de8181062a031487a839507c2028438886bf0c8e190431081f101db0b042ff85bb0bbe23d454081cd201a39d486e90811b7a099c0769152837b06042a285410a0e06f40c085f7014106f60de81810a8a15041cd86d523160ad433186a9044506f60de81810a8a1adc17c82b10bfe1c9c16085d10bb6175c338895d1f5a11ba111cd0f03e106f687a81810a8a15041cd8adc8303088c11f82f9030225dc563899283031b5411f88a105f2088c23d81bd0302131c085853d1e86121c15fc66708ce015410fc75d06fd06f60ee85b703ca25f20c0c23f08f60ac436a88a105f20bcc11185ff037a015415f818103b60a6465c82d1020e097c1b1883924e2087c48c425f8f6e01d48db91a920b50606111823f05e60be4450847b037a0afc02a85ff0daa08a490a814f1e5204bc2cb83ff0c421d7404986e50dee057439c82970e221b7c12f81810a1a15ac24687090e361a74065879e891b1c3432e8387085217a4148864523b21c1215fc54308fa417434c41bd844608fc23d82f90daa0bcc2468485090e199c35f86d5037a1904286866b0cce19842ff88fb057e11042c1448d847e088c17c853d0a1a0bcc24184690d3106f60de873488f712341118d2f047e228423d837906ce2bb401a447b88f608fc393c2f905e607c2246c47b047e0be4179906d03e111ee11186d5047e0be41798ae508f6042c4d6853d091a0a643938cb90e0a468492f86e4891b1b54085853d135a131c3d88ca509191ec63d8833b0f6e44fc2be47b1920e0c7c03a448d8eba22bc27789b100de136461589c118ee0254246447b95ca0d34111823f05e61b5445082f915de11f423d88fd057219a43318d21156232e445786470c22218449489871346254c55f8a65156a1ec456449a393462962494c67b21ee1fec3e68af5160a24a42618a5b1a0e3412582c89717d634142614af593be130c5068d0717d52bbe11f82f315b92bb600f803313012b9611f82f904462ffc572850d09052b96111853d01a5248651189e3145e248429d89118602130a103c911040e3282558c23f05f2088c286847d0fc928b6037800c930b39941d78e6892fb0b44576423f92f608fa28dc97d0a3523ee32092fa847f08fc36b832b044608fc47d82b30a7a19a432387e4866f0cdc71948fb9982088c11f853d0dae261447d49b78a7a161a4c2ca2d056a19a465248fb847e088c29e8ae485df3f144db82ee91031884440423f847e0aea177c8fb1c2508fe11f89850b6e0bba4c2c2230daa08fc286810b0e221d7466088d9130a01541bf4985847e0bbe111850d156108fe2f88cc10bee23641d38cc10bee088c51689850abe18ec17785f711b21c4c10b83fb03ce014462e8aef0c8a08fa577cf0f1dfa2f92573c5c517c50bbe00f82ee930b17dc51685e48217261408549ad89de26b2572cd75090926168aa8984956335d4241413da06604f47cf4aab955638f41df904495570f041dd8e368da31b5410e807b21ea0324063829d1abd146e8528def1cbd0cde81683b7206108fe17c86d10655088e11f8aab0c5e0cdc949897b00f60be415c80c7053a142c1f0851b04463b5476e89348e6b1cd4678832891eb2ac447a8e2f04123fea558d02715623fc2571ce2f202a0edc8084aab95560be428583e1047e43d456ec2b915970aac34c4ac19cee081c1de900c955708fc15d4a9d929a0e8a11fc21d047d2a3e2db82c093ef0b040f8423f93ee0be428583e1047e1b54194821f03692a169409088882f1b540f88c4f082e0b042eb8fac847f27dc17c88a1220e0a6418f850b07c208fc00e8699825e06d211fc3e10a1606d40978131022a00c411480db0bd616bc34c823e93ef))) (q (ReplayFast.packedGroup 6 0x156c1ad406d8006005401385b7193a00342da854910dd009e00682f30006469c158832105f200542ff82990c8e19144f4822900da1d74100850f1ef6009c3358fff096606d2036c299045219142ff8693234e48fc90a806d051a17a40f884c7242a149c114821902ba0ddc1678a2d134a26a449d89ab24362542036cc9d004e19ac0c08ffe804f1a4c33885d1249d000e00688a105f20bcc00a80270572080c00180650a1e01b2001c2f9002a0bcc006831f004e228410182b90cde198c15582a906421cd4184850f01aa16cc43785270af2045c1a6850f0ad6131c13f83150bd60a6432288af1a121edc0018d7d066206f433d90f710021e2c0bb8387078a258a0bbc4c5025605dc132400380060c941038962800701bc00142658e4635f419881bd0cf643dc400874104ca265c2b0894e837b27644ed81bd12bd099633d90f71d06200403087410f1608441e380f304ca21cc8dc433193be0f0c49840d58cda0352184c00d05e60ae4013801500db198c61f82ab0bd601b419c88170232036c095915e850b304457c8c0504371a2c0f6830882bf25b452c400393be057c0018d55141d06f60f689be82bf277c51c8a3b13ca28f430b851080db191c7db4027801a0c7c19088a105f20bcc00a85ff0b761a4c14c82950c8e19144f4829d0a4e0ae4337866d05560aa468481f11b4a17a46a483a106b605dc01382010eba143c7bd811722ae040c03680531daa2ab40de406d90f22a041328ac1141a404c3b381b500da203c3f4821b0866109c87941039bfe388473589cf1c9238bc08181b102c6057a013c5ff0d2619b42f4852701621e6c1fa805706f6219423e8117050a0cc4037802686633b540dec06f13be06f2142cd7d050a13ac27789d2850b273c14242efa1920ef485e428d8ba23ad20c0c549095e15fa07ec05514a100360c082f301fa07940f0800d0d660ca41ca91a901550a166ff8e211c7e39246f4828d1cd5003607e800d05f200544508181056207940ee84090daa01942db88950b6a07841948f0b04fa3d4c6d680ab083632ec81e8813097903f645082f905e600542ff86d501fa1c143338693065246a493d85d704fa075c0c3d283098903f617c86d506520034100875d1ef6143c2ff818105e6061c0178417045102ce059898507660ef486040b3a176398c1db90b6801b00544508181056203f40f281dd03c202cc1ca840905e6003436b83290b6a32d4785425f94ba2baa07ec181002a003467f837b0562228417c82f30bfe03f40ed81df0c463c2c2e785d7067e1c1c0f840fd85f20bcc0f881811e5e003407e82f90dae0ca411491cd098e17fc00a82b119fe0dec0e791dd04be160c2518377050a01bc19882ee850b07344958925125e47bc493425f84be127c15f40fd85f217fc00a81810562003445080fd03b6077c893828481fb060400686d70652228479785870afe03f435e81d71e1510262c8833e859f277c16783c398c635521cac6b317f10b3e517837712610a167d685cf067d097e35e86b70baa3c2a006c2f904be00342878f7b0e221b542a48ca4801b060412f81e103ca02cc2da85b70b5e07742ce82b111420be41798015091211940008c9d0d761adc2638eb506521cd4338830322c2129425692d1057e0c9416782850c5646740068be6850b0a1471b8e411c7637744df8df1008e10c4204879486130f8c0c642858612386c0bf8284861305ec184425f83020be436a832904be143c7bd8711072a152465c43958452061a12fc01505f217fc349818105622284179839520ba4854392825f0a450e5600a846503020be436a85ff0562121435e86b70baa192a142ce131c16385470e82851c110dde4718d7d07660d8e7668f33000d0cfe77585cb00690afe17782bf066304d44498dfc859f04fc167813904123c5a192c9e3124218745114309859e0c9409a8e1b1c26381c7088e1d1bae10d41844325800e37c47018df71bf210dc184cd4725d237ea15fc13f02723c7c1d98f20837b35544984181837a060415f86d7002a187c15c866f0cd2198c33682ab194a16e4785857903060ca48e684c4857f06f40c086d705e6005430f8d8d0b720ae433182bf187d06f60c081bd254208020ded293030206f415c866f0cd2198c33682ab05f217fc36b82f3002a0ca439a91cd06121af447d84a30b050c263f28f0b0af24a9a0dec2f3002a0ae43318c3f055606f41bd92930302228417c85ff0bae177c6a480570dae0ca48e6915f0aba0c4c06486eb016106f60c08cff002906060c081bd0c4a22846c685b906ca0ddc1f641bd8daa0bcc00a82b90cc60be40c088a11a42143c61f81bd0c420afe0c1864a837b0be40c088a105723484179850f037909560188380837b18842ff81f113e2192a0c0c2f91142060428782030daa06f2101c2550b4106f615c832905e60aa439a82f90302143c263866d0cc619a400a81f1037a0d3423e86bf057e17fc47d820319720e1c029871f1e2a131c3c6878b0f9a1f1440083092206261c198854f1912107464143098f1a1f341848987191a48b456143098f16200495142bf837a0be40c0850f05e60ae4154873508fa19a435f834d0cda198c65c89df0c2207c426388fb070e283415f841d0fa61e143c8880107860c2422586a314790c2643584c314a50afe4958a571b8a293a0dec2f90302) (q (ReplayFast.packedGroup 6 0x2f42a687350f3616cc3a188db128a41c40e884408e8719ec4258743102916ce68288d711c235522a6c54d0e6a02f22a6c2b90eba02f4001866f055235a4623867b01a6120c29384c70b66355468289df12e243dc83887f903a21eb42a645b384be16ca3aec5db01791d0e4ef8971108641c41ac8dde8e6b17cc00147279542000a183c54505720c1c391c2290e3f05bc0ba8051064d1c0603c86988dd72d6c1f18b7a8b2f165c6fa46d191ee38e41028e4c8d5f310464183e319291aa65d58bdb07c62f2a34cc1c10e011a4e452883106e20d8433ec2e1006902e62a280b90b2205d433e80c70d03466c0b7467d815e347433e463380a218ca08ecf6f154d005e08e80168cfb01440624591845234ba26fc59114690fe663f80028173000c1fc85450e9213cc05c445d93de282434084de860f0fe422e874915220ac418344df9406281c26f8a008cf3413c85f466d8d423202331c4ed181d19860f68b768ca70814165453b8a76272c29689aa8a7714ec2978c348c8313b455445c98cda1722305c1d10325176e2fc80028b9707fc7ac9288858f163430582c68b6b45e487445b396fa06844b745a189da16822d2c06b1839168626d89bc8b2f13b426d8ab28a9b29c40d089411266153449f45918a5214cc5194539918a14bc29c8a3e8ac31bcc325455789b631ca05cc1dd03ca0004168836f0171115e0ba845702dd15266978d6a896b12d459d4511989a31941c58bf2847319d411c44eb89e611946248482896b0bfc4ba44af895e19f446d44af8ce634ac87b88a91e8a1fec3fe86ae895b203479e44a5815603e420d448d86323552243c19704dd11ee30d893a88df1a6c27787da88cf1e043a34437835210da220c4410a7214bc55243dd87ba106222bc053064d110649e852b128110de0cf8942886718643584409a5b22cca11fc23f081206a44e9441b9b5a2fa220bd0a70c5a182c40e42cf847630ba123c2471516091c1674409847e26221e3c62106d244e21e2c359192e07221e1c1450276383a1d8c975033e2cea1cec663073a30fa192c32514f10e5631d8f74853f263414f899486eb131c453810a830f0e541ba8186872b42dc73183b921790e361bc845686eb0efc1d88e648433142c10c433f959e0c145954331a0460cc485d83b5216d0cc61d883bb21810c9e0ba80af018e466a192c2fd16750c86633862d18c90c2634386c90b4a207a177cad3165d0b7e16f83b507823a0216fce8f0772439a167c2ff12910a5e896824c852b255462a852f13710a3625a888e850b2cb41828ad084cb23c443f425f8c361864535424b99a64252123c30105fa262211fc1a1033e2f4a10cc3e12129083686390610c0a433a103c535185906f61778e6a832719d480341879cd60ecc861418189ce307a0bcc4db09da30920bbc66902d7087415c40038da2000a08bd3410495040e34381ed0319035627889b680b71adc35a807522ee27e2013c2df12e900562db85fe8007441c00a86d50006016c06d802680b70054001829d0532216414a80df0326000c39b4027999e0c9a00ac6d500060caa006c00d1556082472e83bb1cad00360068015077e0f0483f40159ca20eec725400d950a394a001c01505e60be44508003001a009c06a805a81db05e40bd829723861b7a06ac0a105260cf423081f1094615742ad870706b645dc0eb927080b7009c006800305f2005402d850f0cce244c1ba82f9014208fa02dd1811ef61c42013c00d0006228417c82f3002a016c680805b0cce19740138075063e1c148d480a103e20dec06a8b2509461c1a06ac6b70d6616040eb927a80b7199c32e802700ea0c7c32e86b50cce028478585ff04fa3d4c2eb8186801b000c00680578a8e0062006c00305f20284006800300ae088c123886e80af003400188a1002a015c06a8b2480af003417982f9002a000c036850f1ef6015c14a864700b638640b64057801a0bcc17c8015000601b42878f7b052a0a6418f88a1057207c433786631b4a30fc9148a810bfe191c322886f1a920fd402b816b02062b040e68f5c801b000c00682f901410036001800d0446228417986d5197205d419e8d1c801b000c00682f9002a01b428791f50dae15042c18197175a0b946c091dd19de4752036c4651225003636a832905f21b542ff8015000646042ab8f7b05e60c5400685d70c963eb435e81f101da08a4032d1dd02dd003617c82f313ed000e17c82f3002a0034190831f0006199c32e86b700ea009c032806d022e07141b985830a1d045e33286b50b7248fc084889480db01d48ab81f503e21c1c8bb81c5087e0e32032d157249e00c486c4027a15600c41fd4003801a0c8445082f905e6005400182b1247e009c0f281dd0b6e1024036875d00ca106c2878f7b19760b040da83171daa258a036c00d05f2005445080030562009c0ee81e5081216d443785af0b6e0784179923f039e09fc03684c71d6a045c67f84a1057e0c940bb8997129e3e644cd417782ee1a8c5f38bf317c22a5a0bbc7fb10021d443a0820d0302097c18080952589045e2d78eb5098e16dc0f081cf04fe143c23286710cf212b415f8325022e08340bb899703da253a0c0ca9303da297a0bbc1e1064a131c2938b3d14d218741808b4b1a560a1208bc743100a43dc60581a1133501b60068015114201b42bf80d58aba) (ReplayFast.packedGroup 6 0x59400182fb000a132402c400580060bec353800302ca00143ca83270fea11a418543279116000c82e830b825e06d418683c309b20bba0b2c00500060bec3ca816523d21ee41bd830b0736141c00182fb15961ec2185c79502ca000c17d91e906f61ee400286a705ca15048f487b105560c9c1604165800a000c2b3807b199a180426491a5003a031c0ac80c906160bec35381650b7a0cc22b3c5670a0e000c15c82ab0b3f04bc3c6456780060bec35380050f2a000c100837b030f061c1caccdb0afd001600282b9045a000c155812f061a218c17d86a7024508b631185b282470f0c93b40598d4e222a002c79500060bec02c800523d21a9c01e400580b21e5400182fb000a095409786a7000613243c6400580b2000c186886309920bec3538005018b157c1ca405980060bec353879500060bec11691e90f72031415c82ab1d9e04bc09182c507360162162c541229d016600188f51f221b1c2b3863b00b1048e51289f3144e073409184cf1f9508b60018795111610ec1868863058a0ae41558ecf025e1f941cd822d0eda3f0c8059041217a493410289cd0b3e44923f2c2b9055604bc3f288ff00f51f96001878c8f87151441847b98c023d3c03d4255803a0952276c4ed143516ce30085b300f50c9e1d38021064e05ba0c3c30d030d1ec616086a504c1061e0c385bd15b60a14177838b023e13947c04795800617dc17d478d836a2e4c3c5c19f131d1db651581a914210abe157916e80030b4400083d709011da6816843520691cbe4cd8a9706c70a0c11e416586c6238c1d781651a5a3ce2394cf711ed6001c3018f6c8c6b0fac01a8477020e0922308c54f0f8615ea306cf910d8e15a20fec61f232618340fe4249855e092228ec58f0a3914d68ba857a89db28541aa8a1089cf3efc03d44d3800e203411b8f5088b336841fd436d958606844a4433d8fea0dfc24142978b3a20ac1ac87b08397072c14b42078f72081a183c5350a52134c4dd42078f2a1e34103424988da1da20fbd1d11a3e192a0d5c0a706da226206cc0d901b618fa0b0c08d0ed903fe00c80bc81732254924401980061a6c10c81610daa00642a083f9248219ec592819521ee1fec3fc87cd0f4e1eb405c811d039e3a340fb40b9800615ac1d6831507fe188410086350c021c340dd80ed03561ca422c40198daa000c10c869b0032131c07f88a50a8a359c19e84810ffe02e4333824881ff139c00cc6d5000608642ce801911ce359c0e7867b21ee1fec3fc87cd220a3a3419e80ff0c2218643cd8c3918660a6428c40ff839e0ac42a288a50b56350c07f834d0cce20c4183433d8daa18841b4872e80331a6c2ce8219003204740e786d5000619ec951920b0ff2441419e82990c4613b430c81fb0a3230e2276c59d0d36086400c86d5000604740e7867b24160cf414c862325461fe488287fb0f9a332c3f2433da5461fec3e6867b241616743cd8ccb0be62e2a00cc6d50006151c3108019223e32f4446833d25421e2c38881b90a1220241e785f307aa08a446c84ed25fa2d3c89f8fec83ef20e40fb8b0118521b0461948399616312c3608c529033151c4528bfc902b0da44cf480987aa1132276c6d50c42253418f82e30c95139e27684e716c11fc6702816e8c17186c3054219817a086440487f10005204e55084408fe34a8c40087930fe2368c18089df13a208d42f98a74901319ec4b98935212e24723f8d2a30ff619ec3f8852f1046130c402c61314ed1fc65378b79212e28123f4c7e90a5214bc4a147e9956e14d44a047e58be6321428c8c8e8fb70d3492d47c59e4a1f123ebc09511611f1608e80bc8f630d4c5f747958f723062170c01f05c11e460188a668f1b14a443b412583c204923c5d137009a4a823c0c53110710ba634a82e88ebb0a644744651862a240a323c7490fe115de3428576831b1a0c0c644638b1e118c28e455789da155a08ec2190239146682f8d1688bb17cc4ea42199f5a18ac43d8cfa83ef14dc1ac865103ed047687a80030be604720d9c3590b55047608e869b000621646ad8218823b191c08e83b108b9047695187fb0f9a191c1d8869b0a32315c08e81b28a334a8c3fd875d0a321f345b28f6f14d9146695187fb0a321f345ab8f6f14d51d761d892a310021e4c5c28ad9046a2e1a323c8590f0215046d4854b1aa60c0c8fa875d03220d6c21e80750c8e2eb23c0c8590d3608623b3c25d05211b462968c1489d303748ca447f91ee1b44714437988ca0d9c274837906ce11fa3aec54102dd1d0e27787d68cb70f542c3461d96e63c6c5b045b381f6094a2b0c2ef10c60e2c56d426784ce3c9a2a6c6970ce2130416b8074816302c46d685608a9314f46d443b18eba43d434d9286843308643ae80bd076215342d992a30ff61f342a488150c3a29ac27385188c3b0c0444b835912c9152635692a30ff61f3400184650a9225c47b78e87126a0d346ae81a114e116ce33d879b1236212a2a6c67b1a0a2fac3cd884a8763277c1d880030d56149c4a28cd71eee0d342a4884318190ec633d92a310961fec2d988230c322792154cc591de2196a10cc54d04320aa401386c50f3a20643a987a312ea2da46bf8b708553153415c82a90cde0ec40018d6912ea06845c143b18a9a0ec210cc54d0406176c18682fb24fe17e410c45b393da187451b454d8eba))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef47b740a391062d7a046c4cb0d11010603a889b110a06e201dc6b70c4e043401d85b70486108a01dc10d25b60cb408387390cd2199432e866707fe189c113828b06d60d942b791c70dc61b9402f803b04a60eac2e38041270620a43868715030a099a01dd2db0dca017c04683ff0076028c12080750e161c34382842701ea096482f87151da6075c3848713066609d40c283ee821b19940f1832d0c4e089c0f0825119d20f9401d844700ea171c37b870b0dc606ec07683031a6a19140d8810d1b561b7c302826300ba0b0a196c5f713c10c9e7f2919a85bb17ec00142cb8a521d4c3d5920e855f0bcc660428b8b721ad43384289875a16e416085931da5083633985f925462a349564205a0a642241048e8a83e716dc1bd41ad98aa30d41a88c0482ab134c25640e583ae022419640d78042016c06b80e5004200c4019915708f21c1a072c11500e9035e062802100b600cc06b81f10be207fc07286e4822b000c18640e5959a27fc0f68b4880b718bc03b80cb2352016a06bc5f71699031600180bc816f000c57040598d0e0b2c9349182809b07841d8404785ea001201bcae31c5a0f041da8e28805f1854562401780060bea008cc110c5a304a003c60101ca016415e803701e20a2c00b802f07b6372c8d280c7003a001c09a80111dae3c1477f8ebb05b64bb46e08ee11e123c0402f8259040a01340bf8435075e217c8e54011800e18040728059006e005c01783db234a008400e8dcb0196031c14580f1057a05a4008804705b604b424480b72012400c1ce9004816f08dc04b86ff24c2013481f903b0c0640e2026c259040a3c0a023c0e5006e005c3008059005e372c06380cb07b6469400e8021000e04d4008828b01e218ec1988fbd1f82025c20680c480230f6c0088dc1074a141c19885bb03e5001e30080e500b200dc00b802f07b64694010801d1b96032c063828b01e209fc0038f411ed63dc411b840d02aa03147b68011074a16ec2cf8dc10a0d00be15e832707860b6c2288259040a3c0c39992610dfa1d6c05b8f070282001a00bc28b00b203941a38601009a21c410e9273226e0f4c193863d0ca2114406180c701960b4c16e805f00b600bc335811501ae327425884770ae215fc0d6919b02da348c4e986631ee6011c00b402f8c02013489b80cb00b601640729273064e0b7416980c30ca20a2c31e821d07a600bc24481270ce21bb42d788d9044e1ca40a084571e0d00be939828b0906180402691370196016c02c80e5064e0b7416980c7019200dc13f8347025a3e24017803102da19c42d781e705e60a2420985d5049e22ac35c86290b0e06541fb820d00e50a26072804d226e031c9398327025a016416e82d30c02032c02d86710b5e0aba05bc0f1046e02dc0cf8288873b103402180c5a582031201bc28b073a11a407d83e700f644dc01b8651a19206be0a08f70806f18f40728059064e0b6c22883c3035e017c01b860107a6005c0038f6d14963dca00bc1411e0e020420680170dfe34f231ed0bd02823daa234c39d20f605047aa439d87b636d430092cd00f6469483c8eed20e63d54063801d081a04d469e8fab0dfe04b46e09223091200e483a405981ca0d1c17d90db01ca0d1c17d80030c0203ec1f38dc7226e0ae400e863d064e11a4228831700b2203c691839d0afe15c48d6463d81ca0d1c17d83db000503963008ef301ca19446da9093211e10342028f5f1a7a1c0c3bd863d00f6469410e80c701f6007467a86768c7b0f440629090868f0d1c31e8651a12a05047af463d868e36d484786512126180431e80fb19ea031c77984050cee00742fe91a48cef04b46e084890c064242328c3471ebe05046e590948c7b08741a3860124e60f4c14590951de6424c8478a4b212118ee7dd81351ed5167e0038f5503e63d02228d04102823d220f9c1af08a208140f943478d4e0d1a2b3c21d0f71141e7a481351f410d1e17a834688d30c9c18b816c88af180c86143c3a01605047a043319e8204d47cd40178efe42f419890c300d20cbc00b439ba36619440d08bce868f17f403d91a5018e00740958327864e04d409d8f72864f3c740a08fc286170bf4862405380aa014c7da429f8a8a45fc4cf846908ad09863219170842f18f42f441d58a8a05ba0c3cc87163a07b4526416b8c2619d40e1901d0e8a0d340e7879903a905962968888826719dc83b4131861a01d2091c4fd0265038e3b8905d0e4a038a062c3af068d01660978131003a031c89b401b8ede06d2002c00305f617c400180050cd205ac186807507be07d42b0871c800b00146a58005000600a4097801b234a022404582fb0d4e06d40a28d7d1069001600182fb0f2a1b34002805923d203142e085450e45031600182fb0d4e001400182fb00b247a43ca837b056208743d880030f2a0c34431800505f601648f4837b056208747ac86a504c20b141cd876d217a39ac82090c3041241ec31986451e0e4324867840d15cd016600182fb0d4e0014158821d00060bec3ca8059018a085c82e87250d4a148a062c2550b3d016600282b1043a000c17d805911761ec4431830d0189016600282b1043a000c17d805907361ec4431830d1cd604fc7b94059800a087400187950402061c431830d02460c5c09880c720b60164691898e8247218c186812280b342f469d829e800b) (q (ReplayFast.packedGroup 6 0x3b4c2c1857f095212ac1a2846b0d6e19c42dc82b10e6d0356006857f0bf217dc05980230a1603540798697002e374a079c0b30bee17e428580d5001a1314236846b1cfa1b4c2f5861f00060ae415a82e71c4e1fac0ee81f705e1035605985f70bf2142c01180d501bf000c94340d58e1216bc25080d51cb204fc7b040d585a6005a059c00d0a910236169812e80fb276c4e583e31355019e2c180670afd00fe04488eb06ee215201bc0bd171a00fc00540238bf2187c36985eb00234b34273400d8076470436980370046065c03a800d0af23732006c0230bd6036430f86d30c9617dc01183e9006e065c87485eb01b200342fc8cdb011a004401d854b0da607145c68587016603e429e90b101aa0e2c3c590ea804700342f585f919b617dc04680110a9600ec30f86d30a0a111401181c5171a03e406f853d0af242c406a838b21ce43ac0d883bb00fa435206fc00d088a00dc7d6856901ba1b4c01d91c1062201d46e640d5971a304c5f3851d180902ce5ed8bcb1782118c5d540378bb6003430f86d30c1a17ac01180d90c95008e222864a801b176c006808d01be00ec00885f70bd60fa40e2853b0da6035401d85f7213e0fa41238b8d0a962da43418f2c801b187c2f585f9083601ec369861f0c9600ec8e085eb0ab618fc13d90fb0bee17e400683b1141e05cc011857904c1008e2fc861f11ea0a2428a847f006e29841dc83b5004500362ad803b011a037c2f586d30c3e192c2fb83e9016217e42ae85af0b6e073c31f827b238243ec1718189017a49fc0c18a0f01663b4c2518d03037a0ac400640df8ab6157430f838301be17ac20d40df8bee156c2ae838307d200ec30f86d301be300413b864a811b34fc2fc80030c3e1b4c5d185eb030a192a008c0110c56187c369864b0bf2000c6f040118da6023400885eb0c3e462c37a401182d200ec008855b0aba0e0c0e285db0bee17e405086f3011a17ac5c691c10ad603cc08c8817006220bc0ac8887135503ce315800b0b8a428c85088730d52021c07986f31dee101c62188f3135618c40cd829080231b4c2f585f919b602340b481c503c617dc5c6803b0a96004407c838b194a14f42bc832109964292046c169038a078c2ed85f70da6187c2f58b8d0bf2152c01d8b1b0a76087c66d868301f202342bc8ca4811b2e34008838b0b0e07bc29e8321011a132c46f87af035a1e9c41b421f8da603542ae861f0da617ac2fc803b03fa0bec1538697043e129c13782f0843f1e44472928683fb09b40fe41ef8e2e2a3a0f1c5f90076470430f86d300ea065c001826e838b17e401d91c1076207143198717008107161d881e10762000c36380bd1f2216bc0c4c35d0ad105a6369862b0c3e192a07cc18918f100ee2fb83e908c214fc30f86d302d217ac35f8cbd0cce1994334803b0516071407c41698a7e187c36986bf007605a20ddc6831c9d06c616f90ea8313163c3418c2b18de185431687e0830b033c068863e830728bc5f38a9713362e8404a828319be1cba0b9c3b1169905a631085b70bd6481402884a482c72ab41bb81ee8283429c898844281f3188420f879f01f23efa09ec1ed001503ee1a692fc81ef117c0b940e1843e42b204dc5cb0015026610e85b2812f17f400140438b16182a01fc82f147a07b4581403989c20a12005c00b1f3e04d47a3400b830a38cc01c9031007e002c201902b1f12122469983db24e63364816862f1fd6408476f82370c0500fe0d8903280730614719800b1e8e050481988071b6a40ac7ec8f4702c64bb481a8039075a0f44818876901e615cc02186011dbd00e603d800b801603ec76f400b9e8e40c401c90350ae610ac00580e1007e05a4021902b012e47e404c4097a062032c1ff84071b4e40ba021c40d23f2010a01cc505027a00e481684a3096e026c8194039812e40ac07b8edf2062103424480390f061bf40c1413d812e40ac8188e33027a40b497284a72066292c0c48ede827b128c25b813c812f025c71981b11b6a40ca0d8c1411e8d062607b8e33012f025c0f1418381ee090476f40fb81ee06c204bc4a71dcd013e1e784a9093e216a005d0310196355c1d6800b20660f041dd83b51c6640ac81680fb01ee0ce40c190211dbe0e8c81b857504ba062481a804f02fe1f7404b84b300ba3e7a0c4d031001640cc1da902d077640ac1d68233013704ec7cf404fa062002c81983bb20560f04719804f076a40b419c80c307d615d407d857f04ea0c8c2049028812f40c4215808101c20a441ff840707ea40ba005c251075a40c40658097030603bc2eb84ab094606ec65d8f9f206a03ec07b85bf1dc601748108edf01361bec005825707fa406a04bc251075a032c81b8263206a099c815869d09563e7c02e8189012e4b9213ac0c70192030c1f58312812f40c421680e101f603dc8108edf04ba0204971809684cf098c81a9031085a03841de8e3301f603dc8108edf081a026c2b9845484c740c42168251075a038406580c71efe4a3c251902b205e0e8c1de8087080200c471980fb01ee37048108edf1f3e026c12e805d02f64b8a128c3ad20620cdc81683af099240aa04bc04f0136101c817833b012e3d1a04dc09b24e63faa04bc251012e16dc7f5425186fe0ffc120cd3d1e8d078e0a29032837738cc8188337077a205c81541b19c66061609f8f46821b) (ReplayFast.packedGroup 6 0x11941cf848508ca3c9435b90df0d6a06341bf8d6308ca3c9435b90df031a0dfc8ab866503b6132402080a90c69072e0dc91cd00e906361538ca280ef06e48cf807680a70a9c23284f5045e014c1b9836706de063435986650e4217b43db80750a9a0b5c3e3418d80a6189c11784f5054e11946c782790b6220fc0c64053a30a08bc27a82a70d2e119435e86b70a8615146c7807903960ab42fa80530679072e2cd8699003e072a117c4f5225e1aec8c4422d824e11b4124869725c232ba10fca21043724c40d28a52841b006462b41b7a3423da41264181825e16d400e8bb88227044c106905d0e4a06da089c465249e13040898180836f06dc6d9418188da00c400e8181193908362328c9d09821de425f41fd8b6e33f20dbc01d00424a6c0954181913e16b419e41798c02144c12941538d6e0d2c388404b8dca012c02d40238046131c34d8b5d02a606040bc8c710e9201342d085970c2e24420bcc17916b906060c08b5c82a72d740a981818aae05e62778aa10301054e3208b5d24b6131c550829303020d4c3a14023841a05e40a9852d0046131c0fe84db18521f6c4cf418189b62d020bcc023098e05e40fe81810eae1d2423741818046131c0fe874902a614b44a541538302131c33d869f0ff61f343fc80230a4e19cc0db81531d1a0a8495c41b789b631b20c0c02303fa06dc26d8c6a804744ec2968181043605e429384c70d3623841f0862506d617bc011421ba4ae086c238925a8437083426d86d1188908360bc84c7052507f60bc84c703fa1a6c14986e883fb136c0bc84ef15422d020bcc1fd22aa028c10684c709b631a4296881502f1083634d85290d1907f60fe8307045e135c3c38fb318fa18b42f9886c83fb15b405841f7892e39720f7c1e1056507ae21b8a19126d07a626883f283cb22943e141e38bbe3d620eec1d10ee61dd43e6873f1926225a0e4c6190f9a0d642ee41c583b6094a086c10d0a2d06f62fe84ff0c8e2a1a075c4fd01d5002695280088363189439841ad8a8a1a4a046c1130119066e01582e0832f44dc6d685f32349054e3098152831b0dbc1bc418987b215ba0c2c5370789060e1ba8f7a82e713944b4416980aa29fa0b3c05513b9059627081c906b2193a0acc30d02b10576366872b0b8200141cc415981ae3ff209ec5f7168d04ce30987ba823332445904009996a0022082c21d045902e67b78cc9046902ce31784c9084502c60588b3301722e0c0598b7d0207441c00c40f38b9604f2058c0b101722e0a058c0b1062a1a6c07940b181622df4059c5f9016502c615392b901722e0c95180b10ff502e62fe80b3817202cc0018b330142102a07ccf650d4e3e3a05cc5f701672df405c917b016502e65a28b7d170613bc35187fb01f2040c1a6835301722d4a081cb830cf6341c5c040f989de1e9c5be8b6106aa1872059c0ff170602cc2fe8b448167281c1d68ad701fe2e0c0018b33016617c45bf40f3817a2e0a060cd2f249d02ce0778b8081631f347468b8080fb256463a40678b1a08e2032c2fb11cd00ee1b4854309e6359c0a782291e461f540328f10806f123c6648e86804744d430083dc801b00ec2fc80b300fa0ec406a800d1a16008c0f0803717f60aa46aa40378076187c36980d50bd601f41d885f9016616bc00680230bb6078405880bd1a1649646aa826506ba041c95e4023800607844a3400d80ce035401d807d076216dc01b8387016617ac01185f90c3e1b4c00181e101620c6407980c1041a0034045837681e71aac257400d8da600ec2fc85eb00fa0ec42d780d5000602f4153861f03c202c40ee81e5006e0e1c00680c101e63f6c23b815d13cd03ce01d807d0bf2000c1d881e101aa019c18c820d018219cc01b867b0d4603cc3fd8d2b07164afc30b8a9880cf003403340f380fa17ac01d884b0c2a2d5a06ac5f707d1030603e80b30bd617dc01d83e9018226744da80f3135d03062fb83e9007601f401b85eb0bf2003406087a310064a8a060c3b1039e030406a83511322265c079c3e31fbd0356197867300c220ec33d89a11316248c4d3862d08be138c1c4918f06ae0ecc2c7857b233a0bdc3fd880103164c9c3a08793020a110c0f581e90dce03c410940c181aa25aa03ec0b30bd617dc2fc800d00762e341f480c113b626ac4cd89b9139601f41a8802f0fc61ea406a40c18bee00ec2fc85eb01662e3407980c1171e185407c8c55148a086c58640f98c2a48bc07c81ad06a20f8c517810315f103e630a80f90232061c58e818d01de000c35440f98c2a18b42c7815f149a00bc8f080f90fce059c20840c181e602cc01d85f7245e17ac5c685f9018229145178a4d14b20d4408cc11f01f1030607985f70bd600dc05980230bf200ec00180c081f30f8c14d8cf7005d0306060819f17b503065c680c10d522e845e58bb7005e1f8c3d484e508e9030617f8b8d054e03e462a8bf30a220f8c0b28697018211640378cc681f3185409987990dd600ba079c5f70bf200ec001819f175503be316823522623e2a06acf1b00cf131c2bf403781aa03bc2fc85f70bd600dc01883a500064a54363403781aa1b4c00685f901de17dc03385eb1976008c01d80b303fa171c6c2857f0c3e000c94a928701621b1c5d185b7009e2394158803681df03bc30f8be881df17e42f58023001a187c369851501de))) (q (ReplayFast.packedGroup 6 0x2732009cf2500260bd401086950029008600982f5002a0154264801b054e000c15e85bb0b6e008412a838106f603f41e68167005a18a435987090dbe1b6c03a80410e161d6408082450c96075c2f08712804316dc009805505ea006c2649275054e00ac019822700a6076c0528021092a105419d905d02360cf41ff913f0a1a011494c82010db62d3c0fa83ab0e1a4b6c212843f061e4c3407480ba808b18a40018c4f25a6093a019c055054e000c0a781e711b2485417885990a8617a4322826105022f643ac81288043004c2db802b09920a9c00181db0042417429186b700ea01048ee875902de416a010c2a7014a006c001878100660b540108665031e17a2010c2f500a600843fa403385ea014c3fa850d00ea0802015c05500561dc40f385430c52358a009c2a7000600cc34a906905d6389c15981f90d2a13240dc82a7002607f41538891005100ce153803305d61a4400a8e9480670a9c0198015056d00ce153869105da468c1cb40218402143200dc01b00620d1401082a7005a00cc1a0804500ea11dc1a184930752036c09680cb00f6257434885ff001a143408581b4808b006c1a28343004200c40168033054e000c8d2804500ee11dc24984e90751011615382d905ae08ac4ae401b8006011400d875900f5006e00d8003008a13a48c582d5054e034402783a281a30e1c38e80bf0e0a3b4c93d401ba3160bd40228003250e087400d40459e6e0a9c022871b07460e9c03a80db0bbe174437c40459e6e0a9c06884ab093e0bc402283a1169e0582022ccbb074a01d406e804481a3462c17a800302be03441d085ff0f22028400682e7076208fa0afc3a5169e057a0b0c2a709563ad42f1929882bf0a9c8a484b30bbe4a6200dc2d7003504a60cd816f0155049e7ac81b6820f07ec665810706a630c2083c5a919963212052c06b05a1026e17c85f10135021e88391a8810b13dc2be408385fa010a040c34d03c9006600c8081014a22e200cc01901062454006890d034a0354427408381023df404188b30bd622b2041c087010a183a00cc0830bb6020488380191159020e041800d119a020446780a5a5462044405408391960204041808725461fec3da815e810307040408161014a067c4654081824e1b3c0b08083010e021404087e70f5604a400688a30a5e1f2465385210a96041c17f864d1f0a185423088ec820f049c05288c30396231a040c1270d9e020408381298106021c484852f0f92329c29088f910fa2412083c087010a041a040c127010e02143d5800d0102041e30781288103020408380a5119e242448a82ff0a5e19d43a98619040223ba0e5c53d230907060d08160831b19d42194161810220ca093c0a511a602040cf8852810322f40528081024d057e57f88c8825317c44594127816206a444e40818a8204a465b80870102021439c815f19ba049c673415f8e722f64054815f189e089403a80dd1a19057e39c91c3010e02146888d730fa21f3c6bc41298d9e021c04281290e72485c6b987cf1b0904a665685fd0c42150416284f9008e0aec15a82ab0e3d049e7f48326820f041c39c40a5812e22f2014c0290062169411440658432006434d80648077040c093861b044e1a6c094815f25461fec3e681610a8a167494381cf02ea16ac052834d133e00ec4134161824e04a42a282270b3a1a6c391928682bf04a409382270d360bec1cc41298c3619ec11383192562212a093c103024e0bf4428812705fa27f409481270d461fec3e682271ede17cc59b41298146186c34d812909721372094c0a30c361a8c3fd812705fa04a46b08b290ff6028c30d8d83176904a64ff8d831429049e33d80a30c36212a067c6210c9503364d58bab034a30ea061c1d5006e000c02980370a8a461417d831702ea18bc39b403799860dc4279805308ca00dc01480c3019a44dc095888d024e0334014812b05f63b4201bc5f3006d022e64581a113ad00de0678cc306c2481c35d86bd09d6119462381cf19da0dbc1a6808b0fde014c34c868f05f60a64325862b1b5a1d7410a8329060600dc67d815f14b20e1452b403799f62e3433c80370d5e344c64a40378cbe00dc59340cf99860dc41b0805307da030c0678161107e22346dc41278d1e33cc86b408b89e619742328669024d014e2328697054e014c279808b024f199444f408b9e4a0a9c0c6805319861a5c23281c109e61c0436e812700aa0d848a384cd025233fc2b240898daa1702029c18d0112014c2ff40899e4a077c15381cb1b1e1a5c044808b0442049c1788cd5005247ec2e4408b839602243148543054e358c426408988ca0a9c0e58ceb031a0dfc24281cb0d2e0a9c2a2852708ca33ac0c6837f19fe08846c785891e4a073c64e8003234a0224117884d0116389c17884ab04660ddc41a4233968e0a3c2ec8192845f1a5c093824923f60bc2044c08920b609c48a891491fb508860e582a70ba6363a0e5cf2508ca1adc11781cb044212120e5cf2508ca1adc10e81b903960b548bb848483973c9423286b7045e0a9c0c682330062087401986650d6a1a5c2f4864524ce093c67f8485082a1b640e588c08467119435b90df0cca08dc1108b4f1b2e08cc278854d00ed08863328697019608840dc821705aa0b6c69342378d6e1272119c697169e365c7a68fdb118208740e5422f8d6e) (q (ReplayFast.packedGroup 6 0x38429c412d9282067c541411ba20e042e10c8b75020317e406e40e18d5601b4026867b04324a8c00987fb020200ec84b8123025901b607087c5039e042c103800d17d641c403685f30265042e070809b0985038606e804d0bf20382026c11b02160abc02686131392067c5e4410b8236004c085809b09862a8495b41339272271a096c09b139248c4629404d809a271408d82af0253067c5e2411b809a046a085c04d0216046e10c8b748217042c18a8199021b06a44e1410b855e25fc0d08bc28203204c3f4409b837e2814598810116f645ec04d85f10cc22b52080c10d16ea06fc598810b043243d40808b78821b06fc086804d16620b745bd410d94de042e180896a82034a8c3fd87cd039e3a345ba804d14dd03f674681cf0f8903ae33d869f0ff61f3474681cf0c261f1407f867b0d3e1fec3e68e8d039e43d42c691cf01d604cc53791df038e2812075c96b01fe19ec34f87fb0f9a3a340e790f501ba1f14075852709860bfc59840eb8c421f3474681cf21ea182431685f3033e2f1a071c47b13490386167823b0c362a6a068c0f102fe00aa05fd27f061a32c205bc0a910122202000caa117a600040d089888003235400084fd01d6048c14f400199da2f043428d670a8a23545e98551016e2eac29980bf03b6077c00084d502de05245e5855f093604e473c40bf816e359c2a285f90e4502de5e98ced178215142fc8bd70cea20641928a8b1796186c165404b802a004c4bd806f24fe0c3472a401581a217c40258003002a2e740cf8996810707441b1404b8026000c02580e101a232b4431830d0ace07d2025c0e3002a000c5ce81a9180d010e33a861b06150056001804b002a010a025c04b13fe1f6400982351599012e00a85d901a217dc5a38675002a02dc3a68613008726640cf8b9e802b004c068804b15e200542a5854f0aa62bcc3618b40802b0344070804300962bc4041862d0b7617dc5a3858b024e005435686830fc2105c1f180bf23d22baa025c0830c5a03442dd804313fe17dc5a380e1024e07b416380ef0096050414c8b97195a153c5cc408381a216ec02189ff0bee2d1c2c580e1024e1b3457b8c0303da012c65691e90b8230245f2816517e1005600a8af70c5a163c02180b701a217dc5a38af11b3e0f8c0b58aea802b000c07085bb0086049c4ff80d103da012c0058cad002a03842dd8043024e27fc0f6804b016e03443168047018617dc8f48b47051e10ec233848e808703442fb89ff016e2d1c02180830026297c0778a948087000c07e8b4714f602dc4ff872d008503f62fb80d0816f149c06880b701fa000c0098a5f10c601ae18686cd1972016e33481f500d6016a07ec2bd0a4e038406886cd00061afc431830d01d305dc0fa40b781d227fc06885f7168e02dc086801325a902de00980b681d327fc068813d0cfe000c59440e38be20342070c0e101a21ad435e8cb681c3000c5948a69169627fc0708b4703a21af435a80d123ca19d4001872d22f62cf41b1858512c6057459f40e18d7a1ad48a180d081bb000c00980bc81a3004c06280d0807f096c07a803e81a303740688a9681bf1b4c31580ce81bb3014001801313fe2e8457c81f1236200342a78c0a81a301e400981f0817714fc6b140ad8a5e1d32050c00d01aa086a04cc54f016101e60f085f90bee176c3138079107e06c400982fb03dd01e62fc80130bee176c17d86270bd606dc03c81890bf217dc05085f9001a0ec42fb85eb0016046404c800b171a07b457c8b03089607da04cc3b1001a17dc2ed821e80f317dc2ed87f6803f3004933801f015a0712036c01301fd01562f98012809f17e4009401980321d9a007c019001d011600c876a807f00640a6403380321c3a016c01925bd00ae00c91ba805300649004021803246f200dc5390882145c1464015973e06a4604401380262d2c79281cf002600545a3858d0c26462c17a8fa5169900562f5801323160bd400185ff0042028437840138036004c019802b005200b400a8055009e0bd41538cc50a1600fc2e784a1057d00fe00d8015005a01540158029008a1b4c35f857905ea33142858fdb009e0a9c90185271636080400680330026192c2b1923f00da077c01a8595007e0ddc4238841028e20f2036d23f098e000c7c8815b02c60ddc246897480ab011400d8013002a00cc00686bd0d72188c114802d0b064bb415f404f8052005417a8020808b00a417a80de806700a417a800312f100b601482f5000625e4009801b058100ae0bb801300361c1a00ac02905ea004c00a86670d6e00ac242850e8057004c01482f5002a1adc0c1801b1b7636c41d78dc8802b004c00d802b002a087416040158056004c00d80150ace0b0200ac02905ea00ac009801b000608fc00a87c50c520264160402b80520bd400982a700061434287806d00a6363c0158015847e0ec400a402b80061434287806d0b5e0052014c0130036179410e881a804300342ff4013804217ac153801b0026008415c869500520b5c16d802b0cca085c8bb402b80520bd402a8695054e01e40fe80e3006600ac2a182010c86158c0f3802d109100a602a869509920a9c0dc807903fa0ba40148563005600d2016c0530a190086001802d0b6e17dc01040418bce0ae2019c05501c100b68bd85fe80430ec400680a1047d005611f81eb0076) (ReplayFast.packedGroup 6 0x359c034406580920374018803500ca01a662b86a3170e20043c985f300622b6411a8b8480cb08a42a280450e3d012606e80490a8a359c02287228093012495187fb006219cc051874d220e298a024c03100772e1c30b8a72806b00c40808a088063040c95187fb0f9a00c401a87c5039e3a343fe8009009219cc6c58062806b00d40e78064806b0124951803500761fec3e68619010216aa032cbff006a01a403280c480d300d4024861925461fec3e680dd00d2024401887c5039e16ac1a68d5d0b46162466582a71a861adc3388695073501a62a28d431acd00860108088809300c45ac92a30ff61f3401880fc806b03fc95187fb0f9a3c940e7803501963a340188b58806b4a8c3fd87cd1e4a073c7468b66806303fc95187fb0f9a00ec31480dd054e00d40248f2500d2441c039835f006235dc10082930e7648fc32e84f707e22fa42f9930105c603646ce406986be113201ac0ff054e4a8c3fd87cd006a012695c8e8c806b0374054853f0076011407f806919aa01ac04780a7006a18a40248419227e365c7f4843f015a48fc5f440ad8a7e0f9432485828093002406e92a30ff61e9c01d834d0092008c78d8b66815300ec07f8cd50151023e06e8045007618a407f806919aa01ac7da808f226a02a60398091855e00ea047c03b03be073c06e92a30ff61e9c3e6834d0092169c2d580230caa1aac157847302ad01a601d92a30ff61f34314883f0176073c746890f0352441c4684049845a19f201dc103015a00ec0758cab015219cc06d88dd0e9900ee0758cab0ea21f34054803b01ba0eb402480ed011e308c45880910b85012601d861b04020024024841d112e035c521404987fe00ec2b5861b069a042439d860107be1c3438e8429065e113c3d092230efe0e44665804901ae01a2075c0e501d603c400440eb8b3a03ac01d40f1a5461ff4054867300c629aa077c5450e460ae2076c59d01ba02f495182a70ff61f340718b2d0392284c53e9291175103ae06e80e3914a027a06dc6130c3629da056c0a901ba03ac02280db04be4a8c3fd8673015a002206dc0dd01d601142ce80db0c32038a06dc67301524a8c3fe80eb01ba011406d896481d702a42ce800901d614bc0768449098503b629792a30ff602a4339808f100a02b2075d2a30ff602a495b8823126903a6315827f17d1039602280dc81b73f8400440d78a56130a054c0a925461fec15387cd0572073c7468a88815302a460d40d395420372065c619036502a615e80fe813f13f401e402986a20052010c0290d6a0a64129860100521ad414c824d25b6089c18a87050dca017c12c925f01da03c493d810f004100a601480938d6e18040ba402983720c5404981f500ea00a435b824502e900a61ef871d00c2089c382825b23b2027c68691c1084a0c3c014409f8d6e3342049c6b70d661ad4113831502ea0c7c44287f101da027c05482430e0a024c6a2927b01e2039438992d1005210c438540ab815618042e140ab8a820a6424591f505021c1404f927b01ca2c92038c2bd01e62e3201ec99f00e245fc14f803d188e20b2052c10b017d01ae0ed929280a319ec3508008808b0114314854306d2108441840458a860f1c6c385f90a62365c06580db008a0da406940458452014434080aa808719bc052402b81e200aa00dc6d50532188c28c800980360024598401b8036000a004c0eb0bee2dd40048ad522f603aa00dc5fd01d50026021801b01d6002418a82bd060a01140d48a48808b1504172830d0bfa0d2c0fa40098086188c00d8305057a01142dd81ed024e002c03582e500123562035c0430c460af400d80450b76049c07580ef03da1b340358c530e5617042af92b31ac901ae0758045008607b415e85bb0c46006c09383050b3a0c542fe801500d6088c082835500de38da022c045008603ac18282bd062a006c2fe80d7035231ea06bc54105ca04c406b80e907f501162f880ea808703ac02189eb02522af2021c043060a0af418a8045022207443b987cd0a4e03ac2f880e901d6041c2fe8014808b010c29380eb060a0af418a804501d222dc0de8a3e81d3479418685fd01d1011602180eb0036028c1cc872b09be14040234043835203ac36683050d0e19d400d812d05fa186c021924721a61b846928a4910ce069c0ce854b04ba1ea421c854108c248dc2c080451466005427f8fb9147d04b64f58abd01d604a62f880ef157503ae5bc812901d62dea094c01b07d22dd2091c0610b99046e1a98aa1002904360098004821702dc009404d86aa005200dc04d0bfa006a070cfad0532065c382404d809a2dea00dc04d0026000c00d8a4d002e012a04dc1d10fe501b633a8619031a449442e91450dde195c329401b800601b400d81291389006e0708003002a006c4bf8b2d02e62f2200dc0130036067c4ab401b81c2042c0018013002a0c140d4819f138626bc367835509ca026c2938f45003618a489980b304d5006e220801b0506077454f409b81360c6c4e4410b8006249c0cf8a1681c3000c08580e1002633fc002410b8be21b3400a872112f6042c27f83950a35042e00180e18332000c086897e80db01e402685f7157e29342fc80150026000c58e8bcb02220a0c3ba873f0bd6061c0378210809b042c00985f902164a8c3fd801300da013404d811b16ea04b401d88230246)))) (q (q (ReplayFast.packedGroup 6 0x44148538022802f009c00b807902621b1403980d7005e001408180510ea61e8c02a83590112047c004857b098e069414980b080ab009c3a287850e9a2074743810b00ce015404040678c4606948698f8b01d202c2017c0170156188c36982e5014a36148e0848700e9005e04280ab001a1b1401780d701ee009c00480170a5601ca00bc00d026214fc31087450c0e01240e888b120ce005a029c30b033e02da027c52b001100be013804900a60014080806702621b140178083017a013c047409983a2005a041c05300ef067c028406d8d621d5403b88b0805f033c0538b2d010600ba033c053001a0472029c0d500e61b14098802700a60af4078868701ee0124033874d0ee6035c28b80c506b201b2029c05301aa1b12029c0f700e6014c033c5370111014e01380af0ea61e8c04480d70102004c0d480b1001a1b4c91d8131032a027406e404f83a20d6400b40418c3204f2013c027006f04c43098022804f00342fc8003002601e400480a101ae021404080992361005e0338022801700dc0278cff0016030c08e400b80a6073c027800b0262009c0208003002e0e640028101203a008a029c027009e010400182fb0575004672a813f1ebd002e027800b0b6e043c101400b8bd6187c013804f0082119424286bb00160044099400b8082013c0138cff0bd63274232848500a61adc00b8ce1095242bc00581190012005c4bd854f1ccd014e2328485193a009c02780410956014c0638dcb0265014e00b8d6d025500de00180278bf217cc027803709e64604013804f09e6460400281310216162c022803701e602a442e804f09e6460401b834d0ebe014c0e8810880a7014c05b40a9809e13cc8c080050262042c2c58045006e03cc0c94053834202a2027c0530be2013a029d1850d6e13d464e85f70d1e010423280370796179c060404f89ea388c64e85f70d1e044c020c04f0d2e014c23282a70026481c66186b7008102be2a080ab81ae06a40584087833e2cb203bc085012a022200ec01d012e1c9c039401d812e007408f8050803b15040b781d90322466c0ec854102de1b5c03b85c3015647d40738201003a021c05740e78322003435a919b242e1f3c114927d01ce192a03bc54102de064405581710b861b5c14e835b087a057c8cd8075003a0c7c057873b0cb601da0afc54102de064414e80ab0b86080492980ae817714a429680ba814317dc050415d875a0e420adc3ad071d00561db801482af0ee400a414f877e0052037c06f0029041e272801481ff0f0400a40f589b2005201ec7490079038e2fc80e2803303d400c40638cea018a00cc42d003103ae2958610803f004c0784005820e007c07580ff008a02dc0018013000a012a075c0ff01d6041c2788292829b0d4c00a40a1814200d20a3c4f7052505062258014827b01e40984133802a005c28d847d0bc903660018fad0be60a6436a90e904fa0cac06c874a80e307a400a401b803601c2098c01b1711029600d80a480fb006c03e404b8036012a05fc01b017d000600d80008143006c050412d80364b1a094c01b043d033600d80cc8233006c08c411d803608fa087c01b117d042e00d8b8c8213006c1b64107803614ea081c01b0969040600d824681ff006c14a40fd80361e5a07bc01b0649009e00d802681e7006c3ce40f1803649fa076c01b223503ae00d911881cb006c46a40e180362c5206ec01b16e1036e00d8c7481af006c59d40d380362f4a067c01b1841032e00d8b02818b006c55140bd80362eaa05dc01b187502de00d8930816b006c4e940ad80362522054c01b14a5029e00d8aae8123006c561408f80362a2a045c01b1641022600d8b5a810b006c53c408180362b7a039c01b16d101a600d8a6480cb006c4c44051803625d2024c01b141d00fe00d8ab48077006c523403580362882018c01b13f500be00d89b88047006c5c740218bf2236200dc1010035007e2978008803703740118021003e006c01880450f362fac2614023803e006c0188d048043007c00d80311a0a006c010803110ea130a010c01f00362ab40288a28803f006c00f80210062022a010c031003e034c630801b13ae19ec336401f8c46008c95187f9220a19ec00d803100121554010829901ba0eb45f485f30c56106c7d98cfb227a007c0bc854b03160ffc100853f0356326c070870d09ee240401f40218046006c01080dd0f8a002433d8031008a25bc3508b628043006c0188cf9001200d40e780dd005e2fac01084c2805f1b4c95187f9220a20043a08031040202d4109827f019e18ac7d9913d0a9602145b740238162068495188010f26006c01a8031004603144ad823508b9008e00d8031055e06a44c1401b80624a8c3fd91cf00122e1c00d8b5507c600bc06e85f31709006e00d8009004600ec05b80dc80774a8c3fe80310ce6298c01d8fe101ae2d540728b628047441c0048031017a006c95187fb0f6a2c942a583f90a82147c5b1401b81ba012466a80b10036012408e92a30ff61ed43d380310352359c5d980650011006e00d80b080431d3c5c3401b8092006c157800925461fec3da87a703b6077c0108023035201962948031165a2f5407b91ab174d008e45281e50a8a0f5442440218062131c011918118ad006e05e8021041a02f435187f9220a006c058404980920374018803500ca) (q (ReplayFast.packedGroup 6 0x74008801f007600e401b928b005e00f409f8f5a807b0004037801f0006082c35385f5040a3d6480a40398002004400f803d007241e4734820b0412402481f8f5903c617d40ab90c080770044020803b0073007400f803880830074008801f0ad6028c0208037050a0074000801f062e000c0d085bd0e3205b400485470a9e03ac8b68633067e04fc15c80291d1613ec0464037800200dc00140418002000c35380f9005e04dc7e940118002007c008403f80021a9c001403d803a007c186928b035d00ee73481431ee100d6002801d0002007c0018115000e00d42048e6900de1a9c01840378d4e432201ac001004e001c00f811509f200c400e806f005e39a4083828480630074003801f022a4a2c7348145219100be00080030d4e3a2a013c10d0005009600e8115020e0dec94590bc8047041c735402180060014086401fa2f6000200dc0010bee290200bc01d010d004e00084f90525000e000917b0002000c008c5fd0229000e0018005000e0042001c001012e00048bd80010bee00040098001000a001c0dc8f972516000c20486cd002e002c142804d00de395c1bd8621223a376a00bc5bb000a001c94580030812006c0378cdb0049004e2f88ada800700042fe8001002e007400980031a621b3c00382ef251606e407a806f1cbe13fc142800d1f2e013472b8169221e07ca00bc017003b025c000401780260c3400b801380021b3c8c485030025005e0008d31056a09a4202400380021b3c00185030725000e00085f1000500562f88000800700040098003061a001c698801709fe00541ca824b0037001c0098003251615840378e58802f00040038013000634c400b8285251615840378e592496395c02685f71f2d005e0008003000e004c1868d31056e0aac0978452800f25ec000862f0026000c186810d043a159c03d8177259a002c34780c9057219bc08b9229000e0a142de8d37023e055200ac015238a120200ac0010bfa0004005804700021aec03f400d8bee0002002c5fd0003005c0058001000a34fc2fc8125071a04340f74005800200340108017000217e401740018036007c00280f7006e0024000801d004600540988675002e002c07180bb053e1d1c26381a90f5a126406d4005803e00dc0008023026219d400d800502020124042806d00a1007e00e8017003e2a84010401f803a008c00b80e3002e2294005800901da157c2a2801d004600540f2803d07920f5c7c187d51cfe04dc7e7401d802e005400d800b0026007c186810d2122333472a806f0091000600b801b026219d40058b2f004602f430c8031000a009c0818001003a034c29e86230da6004c0ac86be8063005c018802301c6006c00b800b021a012c01a40318036008c05e801700162cbc069853300021f040a0801f0aed000600d8001002d009e098801b004602f430c801700162cbc33a80f7004e034c29980010039009e013801b0046039400b809f005d009e00d808f0262008c05e8619002e00140808027006a046c04c4027803601940d080d28047008c00b80450a86006c0058013021a1884059801f061a395403780268047005c022800b114a348408682b4803b05040384015803a0054098801b010a008c00980bf002e2294035804322fe002c2864023802e07941a68545001601146b380e30112073c096816f029200243e58022803b005c00a82270732002c00e810c805f0e64005810c803b005c6b382290039005600281310cea006c00b800b002a00bc08180dd011201043a387b300123fe4011402f810a01440178015003600c405e83050196005c00d80cd1542004a018c02f002a03cc00d8101000a04c433a8017012a00c408d814d069e1d143c286070f1e00fc2078429007500fe098867500360404002801501e6005c018811b0e8a181c3c2834f029a00bc217803b8036018433a817d02521f5c7b781d101a605740a5823d0346488c3f640318036040400281310386008a017c015005e03cc00d8101000a04c433a8017001600c45978ff7001100c60798005026219d4029402f8036023c0cf80ac802b00bc00d8015020200140988675002e002c07e8031011e00fc05691250d0a069413f8d2501be0242018c015004604c42c6801b02020014305802780ee00d200fc01b003d0056017801b002e01140058013061a00c46bd803b0012009c2a9855f1cda0054865403b808a0412018c01300b500be00d8017008a007a013c0170016037200dc01700062a84001801b003a008602881a10161007600b85f9008a359c0d688e7056203ba00dc0030bf203642c84017803a005c8838017000617cc024801b01010076039801705e60084017801d0116036c6b8850900fa0024076855f00aa3f546e7802700ae060200ec017000617cc0068131002e007417980d9021600ec034803101c23dbc3e987a3009e354201dc0d9021600340988067007600fc05c802280cf00740048055899e14d4360402f802e000c01180b1001a007409880090b1a117c0c281470111009e00e811f01690086017811f00a2008c00b84e100060364013862100ae17e400492a1012604c42a781cf004220a407d91ee804f009c02a8131001217ac2a7810b21720f8c0444055802e036417980550216020404280b90091015639a8016805f005c00185f30012042c2a78d4f0f4a) (ReplayFast.packedGroup 5 0x1bc0148e62804b003400f8049007e009200bca0b003e01440348007006200340378017007601747314031803e01440348007001a00ec018806f1cc500c601480588017002c01840538016014a020c00b008100be005802e8037002c00d40258016009200ec00b00390176005829680b3002c415404980160732023c00b009101160228f2a8087011488e403b80160dea01cc00b008500de0058a308067002c57d402d801600ea004c00b001100ae0058b088047002c4fa4021800607b41828f8b0612207c32b83488033225c39e809a802f002c62f4011800e0042005c00b0041000e00f80032665003e01b8027022a002c75c800f1611002600b8966800718b40018005007e00340138007057a045401c800b00860af42dd81ed0032014c03781071cea002471f40198016003c021401180de041c01f8e6a80134b2c0ff4003800a000c00882fd004e002c00c861b1406041c026837d0011006631680030022003452a4011822207b414187750e7e0844002806e800718b400180650c5a0c1415e85bb0c4600140938115000e28340f6806f1c69000e0068002801f01bc01140038006003c0f6803f057a16ec0028027000e002c5398b630c46041c03781271c7d003e0068a08800718b4506858b060a1a0c0f6800300ba018494f4003800607b418280110592008433a858b001e0a9415181ed007e0c1431b86390d06122400580190b9a1f643ef87930f4e1ddc410831d1a520a1c0bf854b006604d409d81a90efa15642bd857f16c10066090803f070e12f42a580091cb634a40bd8287103a207c0cf8139005a1ed439f820f23e6074c0a882730a49004618286ef0ec620943ba8d29063a05fc010800b0012018c3c480190021003e34193270ec2459a001c58b000600fc18286370c721a0c22d8659005607b48b380590eca1d8c2a5817f0f261dd4118831d070e018419a8491001e12ec911815b004d00ae32c83050d0600ac1668765008e1e4c02f81228057001422d8003007e0174090802b0a9612fc013402b9cb605ec01540478dde1d8c41287750d96034418e4003808e000a034c01f022900ee00b89b4806300c401d806f1ce500ee00f803b00a643240a78e6880a7012402680528083010c02680290081007600e84ec80cf00744224065803a2a2202dc01d17b9015e00e928a80ab00742de4053803a3e5a028c01d15b5013e00e8d368097007496b4049803a0a12000d1e90001011e3528000808b1b340004043803a2cb2020c01d174d00f600e891e807700741864039803a287a01bc01d15d100d600e8a1c805f00042fb8b090c262c2a008c035002200042fe80068023))) (q (ReplayFast.packedGroup 3 0x1a4003801f0c42003c02b81f50086004c025401180d20042007c00d000e007c0108017007e003a00bc621003e013400b806f020e0064027819f00aa011400dc03f02a5005e2c5802100061a0c0348007003e07d43648043103a207c03387cd0f7e06ec7f185a6801301a4003801f008e07d431080430011002e00f801700160034014801b0046012401b858b0d16000c434924300b500a600f80470d06000c3648021103a00ac019802f0f9a0534743400b802e001c00f800d0076002c02b805300de041c012c03f1ce9002e006803b00d2001c0128029009a398c01f90bd01fe002a014c021007601a4003801f15fa) (q (ReplayFast.packedGroup 2 0xec020803f2179000e01c8107002a002c0068011007a00d400e91650d06000c6b7400b801a001c00f805700a6041c03780250076002c02a811f007e37fa005c01b0001002600a8069000e007c005800900a207d400780010059003e0348007003e002c004805103ea18840218011033e24b2004c009004e) (ReplayFast.packedGroup 0 0x2800900d2001c01c800b03ea003408380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38623 : (runProg 6 (evenMask 217) (s38623,get4 s38623 0) p38623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h29 h63 h64 h74 h76 h80 h84 h90 h93 h94 h104 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38623 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R (R Z7526 u28 28) u104 104),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5104 u29 29) u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,(R Z5681 u109 109),Z1925,Z1925⟩,⟨Z2723,(R Z6745 u74 74),Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4214,Z7708,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,Z5238,Z1187,Z1187⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z5824 u109 109) u117 117),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z3022 57),Z6868,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4597,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1520 62),(R Z5460 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2282,(R Z6148 u74 74),Z2282,Z2282⟩,⟨Z3378,Z7002,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),Z4984,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1762,Z1762⟩,⟨(R Z2503 u80 80),Z6504,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3642,(R Z7154 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7578 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5125 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1975,Z5715,Z1975,Z1975⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6775,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z288,(R (R Z4384 u29 29) u93 93),(R Z7748 u28 28),Z288⟩,⟨Z1235,(R Z5264 u117 117),Z1235,Z1235⟩,⟨Z2219,Z5910,Z2219,Z2219⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6890 u74 74),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R Z4909 u84 84),Z493,Z493⟩,⟨Z1650,Z5492,Z1650,Z1650⟩,⟨(R Z2319 u61 61),Z6224,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3446,(R Z7046 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5004 u109 109),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1808,Z5596,Z1808,Z1808⟩,⟨(R Z2581 u52 52),Z6576,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3691,Z7218,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,Z7601,(R u1 Z41 1)⟩,⟨Z1105,(R Z5151 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z5741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6815,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4422,(R Z7777 u104 104),(R u7 Z317 7)⟩,⟨Z1355,(R Z5294 u117 117),Z1355,Z1355⟩,⟨Z2239,Z5996,Z2239,Z2239⟩,⟨(R u63 Z3229 63),(R Z6912 u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z4929 u109 109),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R u65 Z1698 65),(R (R Z5523 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),Z6356,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,(R Z7086 u74 74),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z5623,Z1836,Z1836⟩,⟨Z2630,(R Z6656 u104 104),Z2630,Z2630⟩,⟨Z3757,(R Z7260 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4146 u84 84),Z7656,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5216,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),(R Z5775 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R Z6845 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4490,Z7820,Z334⟩,⟨Z1384,Z5431,Z1384,Z1384⟩,⟨(R u12 Z2255 12),Z6060,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3321,Z6962,Z3321,Z3321⟩⟩,⟨⟨Z652,(R (R Z4966 u29 29) u93 93),Z652,Z652⟩,⟨Z1740,(R (R Z5544 u29 29) u93 93),Z1740,Z1740⟩,⟨(R Z2449 u109 109),(R Z6432 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3574,(R (R Z7130 u28 28) u74 74),Z3574,Z3574⟩⟩,⟨⟨(R u90 Z908 90),(R Z5060 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1876,Z5657,Z1876,Z1876⟩,⟨Z2651,Z6720,Z2651,Z2651⟩,⟨Z3803,(R Z7356 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R Z7534 u104 104),(R u1 Z11 1)⟩,⟨Z976,(R (R (R Z5109 u29 29) u84 84) u93 93),Z976,Z976⟩,⟨Z1931,(R Z5689 u117 117),Z1931,Z1931⟩,⟨(R Z2740 u61 61),Z6752,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4246,(R Z7723 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R Z5243 u117 117),Z1203,Z1203⟩,⟨Z2189,(R (R Z5833 u109 109) u117 117),Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z6873,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4635 u109 109) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1584,Z5467,Z1584,Z1584⟩,⟨(R Z2291 u76 76),(R Z6168 u74 74),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3385,Z7006,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4989,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,(R (R Z5575 u29 29) u93 93),Z1771,Z1771⟩,⟨Z2507,(R Z6516 u104 104),Z2507,Z2507⟩,⟨Z3649,(R Z7159 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5130 u84 84) u109 109),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z5721 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z6799,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,(R (R Z4394 u29 29) u93 93),(R (R Z7754 u28 28) u104 104),Z293⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5271,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2223,(R Z5934 u104 104),Z2223,Z2223⟩,⟨(R Z3120 u122 122),(R Z6894 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z538,(R Z4914 u84 84),Z538,Z538⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5509 u29 29) u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2351 62),Z6248,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3475,(R Z7050 u74 74),Z3475,Z3475⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z5008 u117 117),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1816,(R Z5604 u117 117),Z1816,Z1816⟩,⟨Z2585,Z6592,Z2585,Z2585⟩,⟨Z3710,Z7232,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,Z7612,(R u1 Z45 1)⟩,⟨Z1121,(R (R Z5165 u84 84) u109 109),Z1121,Z1121⟩,⟨Z2035,Z5755,Z2035,Z2035⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6825,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4439 u109 109),(R Z7787 u104 104),(R u71 Z321 71)⟩,⟨(R Z1362 u28 28),(R Z5308 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2243,Z6008,Z2243,Z2243⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6922 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨(R u65 Z1704 65),(R (R Z5527 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2396 u109 109),Z6376,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3521,(R Z7098 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5032 u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,(R (R Z5628 u109 109) u117 117),Z1846,Z1846⟩,⟨(R Z2634 u52 52),(R Z6676 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,(R Z7267 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4162 u84 84),(R Z7673 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5223 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z5789 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),(R Z6851 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4506,Z7827,(R u7 Z338 7)⟩,⟨Z1389,Z5437,Z1389,Z1389⟩,⟨Z2259,(R Z6084 u104 104),Z2259,Z2259⟩,⟨Z3326,(R Z6977 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4970 u29 29) u93 93),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1749,(R (R Z5549 u29 29) u93 93),Z1749,Z1749⟩,⟨(R (R Z2453 u109 109) u127 127),Z6452,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3608,(R (R Z7134 u28 28) u74 74),Z3608,Z3608⟩⟩,⟨⟨Z921,(R Z5064 u84 84),Z921,Z921⟩,⟨Z1893,Z5663,Z1893,Z1893⟩,⟨Z2665,Z6727,Z2665,Z2665⟩,⟨Z3820,(R Z7383 u104 104),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,Z7548,(R u1 Z15 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5115 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1949,Z5700,Z1949,Z1949⟩,⟨Z2772,Z6756,Z2772,Z2772⟩⟩,⟨⟨Z247,Z4330,(R Z7734 u28 28),Z247⟩,⟨(R Z1208 u56 56),Z5252,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2200,Z5845,Z2200,Z2200⟩,⟨(R u121 Z3048 121),Z6878,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5474,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2297,Z6188,Z2297,Z2297⟩,⟨Z3425,(R Z7022 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4994 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5587,Z1788,Z1788⟩,⟨(R u121 Z2535 121),(R Z6536 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,(R Z7167 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4062,(R (R Z7592 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z1082,(R Z5138 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5727 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,Z6806,Z2838,Z2838⟩⟩,⟨⟨Z297,(R (R Z4402 u29 29) u93 93),(R Z7763 u28 28),Z297⟩,⟨(R u90 Z1316 90),(R Z5277 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2228,(R Z5960 u74 74),Z2228,Z2228⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6898 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4919 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5513 u29 29) u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2360 62),Z6264,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,(R Z7059 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),Z5014,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨Z2596,Z6616,Z2596,Z2596⟩,⟨Z3719,(R Z7248 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,Z7620,(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R (R Z5174 u84 84) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,(R Z5762 u109 109),Z2052,Z2052⟩,⟨(R u57 Z2940 57),(R Z6834 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4456 u117 117),(R Z7798 u104 104),(R u71 Z326 71)⟩,⟨Z1369,(R (R Z5421 u29 29) u93 93),Z1369,Z1369⟩,⟨Z2247,Z6028,Z2247,Z2247⟩,⟨(R u126 Z3303 126),Z6926,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z620 u29 29),Z4955,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1723,(R (R (R Z5534 u29 29) u93 93) u109 109),Z1723,Z1723⟩,⟨(R u63 Z2407 63),Z6400,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3528,(R Z7107 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z877,(R Z5038 u117 117),Z877,Z877⟩,⟨Z1853,(R Z5634 u117 117),Z1853,Z1853⟩,⟨(R u116 Z2642 116),Z6700,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3780,(R Z7278 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z164,(R Z4172 u84 84),(R Z7691 u28 28),Z164⟩,⟨(R u71 Z1165 71),(R (R Z5228 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,Z5796,Z2147,Z2147⟩,⟨(R (R u121 Z2964 121) u122 122),Z6857,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4540 u117 117),Z7839,(R u16 (R u7 Z342 7) 16)⟩,⟨Z1393,(R Z5446 u109 109),Z1393,Z1393⟩,⟨Z2269,(R Z6108 u74 74),Z2269,Z2269⟩,⟨Z3341,Z6988,Z3341,Z3341⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4974 u29 29) u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1753,(R (R Z5557 u29 29) u93 93),Z1753,Z1753⟩,⟨(R u16 Z2461 16),Z6468,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3614,(R (R Z7140 u74 74) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z938,(R Z5089 u84 84),Z938,Z938⟩,⟨Z1898,(R Z5668 u117 117),Z1898,Z1898⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6735 u74 74),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3830,Z7497,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z7563,(R u65 Z19 65)⟩,⟨Z1046,(R Z5120 u84 84),Z1046,Z1046⟩,⟨(R Z1971 u104 104),Z5710,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2789 62),Z6760,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,Z4350,(R Z7742 u28 28),Z269⟩,⟨(R u120 Z1223 120),Z5259,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2210,Z5878,Z2210,Z2210⟩,⟨(R Z3069 u127 127),(R Z6885 u74 74),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4904 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u16 Z1609 16),(R Z5483 u109 109),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2310,Z6204,Z2310,Z2310⟩,⟨Z3437,(R Z7042 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R Z754 u80 80),(R Z4998 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1793,Z5591,Z1793,Z1793⟩,⟨(R u121 Z2548 121),(R Z6556 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z7205 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4078,Z7597,(R u1 Z36 1)⟩,⟨Z1089,(R Z5143 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1997 7),(R Z5734 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2843 63),Z6811,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4407 u29 29) u93 93) u117 117),Z7770,(R u7 Z309 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5286 u109 109),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2234,Z5980,Z2234,Z2234⟩,⟨(R u126 Z3201 126),Z6906,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4925,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u65 Z1689 65),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2367 62),Z6280,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,(R (R Z7063 u74 74) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z828 1),Z5019,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1827,(R Z5617 u109 109),Z1827,Z1827⟩,⟨(R Z2611 u122 122),(R Z6636 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3738,(R Z7254 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4136 u29 29) u84 84) u93 93),Z7639,Z88⟩,⟨(R u7 Z1135 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u56 56),Z5769,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2947 57),(R Z6841 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4474,(R Z7808 u104 104),(R u71 Z330 71)⟩,⟨Z1374,(R (R Z5425 u29 29) u93 93),Z1374,Z1374⟩,⟨(R u12 Z2251 12),Z6048,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨(R Z646 u93 93),Z4959,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1729,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1729,Z1729⟩,⟨Z2423,Z6416,Z2423,Z2423⟩,⟨Z3546,(R Z7122 u74 74),Z3546,Z3546⟩⟩,⟨⟨(R Z888 u26 26),Z5049,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u116 Z1860 116),Z5645,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2646 116),Z6715,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3786,(R Z7322 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4200 u29 29) u93 93),(R Z7700 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5233 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2162,(R Z5812 u117 117),Z2162,Z2162⟩,⟨Z3018,Z6863,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4575 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1433 90),Z5452,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2274,(R Z6128 u74 74),Z2274,Z2274⟩,⟨Z3359,(R Z6995 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4980,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1758,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z1758,Z1758⟩,⟨Z2481,Z6484,Z2481,Z2481⟩,⟨Z3620,(R Z7146 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z958,(R Z5095 u84 84),Z958,Z958⟩,⟨(R (R Z1921 u109 109) u117 117),Z5674,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6741 u74 74),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3858,Z7516,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7531,(R u1 Z5 1)⟩,⟨Z969,(R (R (R Z5105 u29 29) u84 84) u93 93),Z969,Z969⟩,⟨Z1926,(R (R Z5683 u109 109) u117 117),Z1926,Z1926⟩,⟨Z2729,(R Z6747 u74 74),Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4218,Z7712,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z5239 u109 109),Z1193,Z1193⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z5826 u109 109),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6869 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4602,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2285,(R (R Z6152 u74 74) u104 104),Z2285,Z2285⟩,⟨Z3380,Z7003,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4985,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R (R Z5570 u29 29) u93 93),Z1763,Z1763⟩,⟨(R (R Z2504 u80 80) u104 104),Z6508,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3644,(R Z7155 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,Z7581,(R u65 Z25 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5127 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1976 u104 104),(R Z5717 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6776,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z289,(R (R (R Z4391 u29 29) u93 93) u109 109),(R (R Z7749 u28 28) u104 104),Z289⟩,⟨(R u57 Z1250 57),Z5266,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,Z5922,Z2220,Z2220⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6891 u28 28) u74 74),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4910 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5495 u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2320 u61 61),Z6232,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3447,(R Z7047 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u16 Z773 16),Z5005,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1813,(R Z5600 u109 109),Z1813,Z1813⟩,⟨(R Z2582 u52 52),Z6580,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3696,Z7221,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,Z7606,(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5153 u84 84) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5748 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6817,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4431,Z7778,(R u71 Z318 71)⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨Z2240,Z6000,Z2240,Z2240⟩,⟨(R u63 Z3230 63),Z6918,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u12 Z561 12),Z4930,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1700 65),(R (R (R Z5524 u29 29) u93 93) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),Z6360,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3515,(R Z7088 u74 74),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z847 65),(R Z5029 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1839 u52 52),(R Z5625 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2631,Z6660,Z2631,Z2631⟩,⟨Z3759,Z7261,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4150 u84 84),Z7659,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5218 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5777,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z6848,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4494,Z7822,(R u7 Z335 7)⟩,⟨Z1386,Z5433,Z1386,Z1386⟩,⟨Z2256,Z6068,Z2256,Z2256⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4967 u29 29) u93 93),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1743,(R (R Z5545 u29 29) u93 93),Z1743,Z1743⟩,⟨(R (R Z2450 u109 109) u127 127),Z6436,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3575,(R (R Z7131 u28 28) u74 74),Z3575,Z3575⟩⟩,⟨⟨Z909,(R Z5061 u84 84),Z909,Z909⟩,⟨Z1879,Z5658,Z1879,Z1879⟩,⟨Z2655,Z6723,Z2655,Z2655⟩,⟨Z3805,Z7364,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,Z7535,(R u1 Z12 1)⟩,⟨Z982,(R (R (R Z5110 u29 29) u84 84) u93 93),Z982,Z982⟩,⟨Z1934,Z5691,Z1934,Z1934⟩,⟨(R Z2741 u61 61),Z6753,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4313 u29 29) u93 93),Z7727,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),Z5245,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2194,(R Z5839 u117 117),Z2194,Z2194⟩,⟨(R u57 Z3033 57),(R Z6874 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4654,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1600 u93 93),(R Z5469 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2292 u76 76),Z6172,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3386,Z7010,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4991,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1773,Z1773⟩,⟨(R u57 Z2509 57),Z6520,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7160 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3947,(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨Z1078,(R Z5131 u84 84),Z1078,Z1078⟩,⟨(R u7 Z1986 7),Z5723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6800,Z2825,Z2825⟩⟩,⟨⟨Z294,(R (R Z4396 u29 29) u93 93),(R Z7756 u28 28),Z294⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5272,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2224,Z5942,Z2224,Z2224⟩,⟨(R u62 Z3191 62),(R Z6895 u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4915 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5510 u29 29) u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2354 62),Z6252,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3488,(R Z7054 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u16 Z782 16),Z5010,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨(R Z2586 u52 52),Z6600,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3713,Z7239,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4105 u117 117),(R Z7613 u104 104),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2041,(R Z5757 u117 117),Z2041,Z2041⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6831,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4443,(R Z7788 u104 104),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R Z5418 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,(R Z6012 u104 104),Z2244,Z2244⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6923,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4952 u29 29) u93 93),Z603,Z603⟩,⟨Z1706,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1706,Z1706⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,⟨Z3522,(R Z7100 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z854 65),(R Z5034 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1847 116),(R Z5630 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2635 u52 52),(R Z6680 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3775,Z7268,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4166 u84 84),Z7674,(R u12 Z158 12)⟩,⟨(R u71 Z1158 71),(R (R Z5224 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z5790 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6852,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4508,Z7829,(R u16 (R u7 Z339 7) 16)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R u12 Z2260 12),Z6092,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3328,Z6978,Z3328,Z3328⟩⟩,⟨⟨Z687,(R (R (R Z4971 u29 29) u93 93) u109 109),Z687,Z687⟩,⟨Z1750,(R (R (R Z5551 u29 29) u93 93) u109 109),Z1750,Z1750⟩,⟨Z2454,(R Z6456 u28 28),Z2454,Z2454⟩,⟨Z3609,(R Z7137 u74 74),Z3609,Z3609⟩⟩,⟨⟨Z924,(R (R Z5065 u84 84) u109 109),Z924,Z924⟩,⟨Z1894,Z5665,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6731 u74 74),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3823,(R Z7491 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,Z7553,(R u1 Z16 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5116 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1955,(R Z5703 u117 117),Z1955,Z1955⟩,⟨(R u62 Z2777 62),Z6757,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z259,Z4334,(R (R Z7736 u28 28) u104 104),Z259⟩,⟨(R u120 Z1212 120),Z5253,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,(R Z5848 u117 117),Z2204,Z2204⟩,⟨(R u121 Z3058 121),Z6880,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4674,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5475,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2299,Z6192,Z2299,Z2299⟩,⟨Z3427,Z7023,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),Z4995,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1789,Z5588,Z1789,Z1789⟩,⟨(R u121 Z2541 121),(R Z6544 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7182,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4067 u29 29) u93 93),(R Z7593 u28 28),(R u65 Z33 65)⟩,⟨Z1086,(R (R Z5140 u84 84) u109 109),Z1086,Z1086⟩,⟨(R u7 Z1993 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2839 63),(R Z6808 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z298,(R (R Z4403 u29 29) u93 93),(R Z7765 u28 28),Z298⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5278,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2230,Z5964,Z2230,Z2230⟩,⟨(R u126 Z3195 126),(R Z6900 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z545,Z4922,Z545,Z545⟩,⟨(R u1 Z1672 1),(R (R Z5514 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2362 62),Z6268,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,(R Z7060 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨(R u116 Z2598 116),Z6620,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3733,(R Z7250 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R Z7623 u104 104),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z5176 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u56 56),(R (R Z5764 u109 109) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2941 57),Z6835,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4463,Z7799,(R u71 Z327 71)⟩,⟨Z1370,(R (R Z5422 u29 29) u93 93),Z1370,Z1370⟩,⟨Z2248,(R Z6032 u74 74),Z2248,Z2248⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6927 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z621,Z4956,Z621,Z621⟩,⟨Z1724,(R (R Z5535 u29 29) u93 93),Z1724,Z1724⟩,⟨(R u63 Z2413 63),Z6404,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3531,(R Z7112 u74 74),Z3531,Z3531⟩⟩,⟨⟨Z880,Z5040,Z880,Z880⟩,⟨(R u116 Z1854 116),Z5636,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2643 116),Z6708,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3782,(R Z7283 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4176 u84 84) u117 117),Z7697,(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5229 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,(R Z5798 u117 117),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6858 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4545,(R Z7845 u104 104),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u90 Z1421 90),Z5447,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2270,(R Z6116 u74 74),Z2270,Z2270⟩,⟨Z3351,(R Z6992 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R Z4975 u29 29) u93 93) u117 117),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1755,(R (R (R Z5559 u29 29) u93 93) u109 109),Z1755,Z1755⟩,⟨(R u16 Z2463 16),Z6472,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3615,(R Z7141 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z940,(R Z5090 u84 84),Z940,Z940⟩,⟨(R (R Z1918 u109 109) u117 117),Z5670,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6737 u74 74),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3833,Z7506,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨(R Z1047 u29 29),(R Z5121 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1972 u104 104),Z5711,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2790 62),Z6761,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,(R (R Z4370 u29 29) u93 93),(R (R Z7743 u28 28) u104 104),Z270⟩,⟨(R u120 Z1224 120),(R Z5260 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2212,Z5890,Z2212,Z2212⟩,⟨Z3071,(R Z6887 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R Z436 u74 74),(R Z4906 u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u16 Z1614 16),(R (R Z5484 u109 109) u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2313,Z6208,Z2313,Z2313⟩,⟨Z3441,(R (R Z7043 u28 28) u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u16 Z761 16),Z5000,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1796,Z5592,Z1796,Z1796⟩,⟨(R Z2556 u117 117),(R Z6560 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,Z7206,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4079,Z7598,(R u1 Z38 1)⟩,⟨Z1101,(R (R Z5144 u84 84) u117 117),Z1101,Z1101⟩,⟨(R u71 Z2016 71),Z5736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2848 u56 56),Z6812,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z7771 u104 104),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5287 u109 109),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2236,Z5984,Z2236,Z2236⟩,⟨(R u126 Z3202 126),Z6908,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z4926,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u65 Z1692 65),(R (R Z5519 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2368 62),Z6284,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3506,(R Z7064 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z830 1),(R Z5021 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1829,Z5618,Z1829,Z1829⟩,⟨Z2613,Z6640,Z2613,Z2613⟩,⟨Z3739,Z7257,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4138 u84 84),(R Z7646 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5208 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5770 u117 117),Z2083,Z2083⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6842 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4478,Z7812,(R u71 Z331 71)⟩,⟨Z1375,(R (R Z5426 u29 29) u93 93),Z1375,Z1375⟩,⟨(R u12 Z2252 12),Z6052,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3318,(R Z6954 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4960,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1734,(R (R Z5540 u29 29) u93 93),Z1734,Z1734⟩,⟨Z2432,Z6420,Z2432,Z2432⟩,⟨Z3547,(R (R Z7123 u74 74) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z895 90),(R Z5052 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u116 Z1864 116),(R Z5648 u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2647 116),Z6717,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3787,Z7326,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4206,Z7701,(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),Z5235,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R Z5818 u109 109),Z2164,Z2164⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6864 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4590 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5454,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2276,(R (R Z6132 u28 28) u74 74),Z2276,Z2276⟩,⟨Z3372,(R (R Z6996 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4981,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1759,(R (R (R Z5564 u29 29) u93 93) u109 109),Z1759,Z1759⟩,⟨Z2486,Z6492,Z2486,Z2486⟩,⟨Z3632,(R Z7148 u74 74),Z3632,Z3632⟩⟩,⟨⟨(R Z964 u84 84),(R Z5100 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5676 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 Z2706 116),(R Z6742 u74 74),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3859,Z7518,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7532,(R u1 Z6 1)⟩,⟨Z971,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),Z971,Z971⟩,⟨Z1927,(R Z5685 u109 109),Z1927,Z1927⟩,⟨Z2735,Z6750,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4221 u109 109),(R Z7718 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1194,Z5240,Z1194,Z1194⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5828 u109 109) u117 117),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6870,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4607 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u63 Z1560 63),(R Z5465 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2289,(R Z6156 u74 74),Z2289,Z2289⟩,⟨Z3382,(R Z7004 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4986,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,(R (R Z5572 u29 29) u93 93),Z1764,Z1764⟩,⟨(R (R Z2505 u80 80) u104 104),Z6509,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3645,(R Z7157 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,Z7582,(R u65 Z26 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5128 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,Z5718,Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z6794,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,(R (R (R Z4392 u29 29) u93 93) u109 109),(R Z7750 u28 28),Z291⟩,⟨(R u57 Z1251 57),(R Z5269 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2221,Z5926,Z2221,Z2221⟩,⟨(R u116 Z3106 116),(R Z6892 u74 74),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z519,(R Z4911 u84 84),Z519,Z519⟩,⟨(R Z1654 u94 94),(R Z5499 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2321 u61 61),Z6240,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3469,(R (R Z7048 u74 74) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z774 16),Z5006,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1814,Z5601,Z1814,Z1814⟩,⟨(R Z2583 u52 52),(R Z6584 u104 104),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3707,Z7224,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4098,(R Z7607 u104 104),(R u1 Z43 1)⟩,⟨Z1114,(R Z5155 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5753 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6818,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4434,(R Z7782 u104 104),(R u71 Z319 71)⟩,⟨Z1359,(R Z5299 u117 117),Z1359,Z1359⟩,⟨Z2241,Z6004,Z2241,Z2241⟩,⟨(R u63 Z3231 63),Z6919,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z4931,(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R u65 Z1701 65),(R (R Z5525 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),(R Z6364 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,(R Z7089 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z849 65),(R Z5030 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1842 u52 52),(R Z5626 u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2632,Z6664,Z2632,Z2632⟩,⟨Z3761,Z7265,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4154 u84 84),Z7661,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z5781,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),Z6849,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4498 u117 117),(R Z7823 u104 104),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1387,Z5434,Z1387,Z1387⟩,⟨(R u12 Z2257 12),Z6076,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3323,(R Z6966 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4968 u29 29) u93 93),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1744,(R (R Z5546 u29 29) u93 93),Z1744,Z1744⟩,⟨(R (R Z2451 u109 109) u127 127),Z6440,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3577,(R (R (R Z7132 u28 28) u74 74) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u90 Z910 90),(R Z5062 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1885,(R Z5659 u117 117),Z1885,Z1885⟩,⟨Z2656,Z6725,Z2656,Z2656⟩,⟨Z3806,Z7366,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,Z7542,(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1937,(R Z5694 u117 117),Z1937,Z1937⟩,⟨(R Z2744 u61 61),(R Z6754 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4316 u29 29) u93 93),Z7729,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),Z5247,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2196,Z5841,Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R Z6875 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4659 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5471,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),Z6180,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3388,Z7012,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),Z4992,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,(R (R Z5579 u29 29) u93 93),Z1779,Z1779⟩,⟨(R u57 Z2512 57),Z6524,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R Z7162 u74 74),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4050 u84 84),(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨Z1079,(R Z5132 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5725 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2836 63),(R Z6801 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z295,(R (R Z4399 u29 29) u93 93),(R (R Z7759 u28 28) u104 104),Z295⟩,⟨(R u121 Z1276 121),(R Z5273 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,Z5956,Z2225,Z2225⟩,⟨(R u62 Z3192 62),(R (R Z6896 u74 74) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4916 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1659,(R (R Z5511 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u62 Z2356 62),(R Z6256 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3489,(R Z7055 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z811,Z5012,Z811,Z811⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u116 Z2589 116),Z6604,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3716,Z7242,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4106 u117 117),(R Z7618 u104 104),(R u65 Z64 65)⟩,⟨(R Z1124 u94 94),(R (R Z5170 u84 84) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2048,Z5759,Z2048,Z2048⟩,⟨(R u57 Z2935 57),Z6832,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4447,Z7791,(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R (R Z5419 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z6016,Z2245,Z2245⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6924,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z606,Z4953,Z606,Z606⟩,⟨Z1712,(R (R Z5530 u29 29) u93 93),Z1712,Z1712⟩,⟨Z2402,(R Z6384 u104 104),Z2402,Z2402⟩,⟨Z3524,(R Z7101 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),Z5036,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z5632,Z1848,Z1848⟩,⟨(R Z2637 u52 52),(R Z6688 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3776,(R Z7273 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4170 u84 84),Z7682,(R u12 Z159 12)⟩,⟨(R u71 Z1161 71),(R (R Z5225 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R (R Z5792 u109 109) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6853,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4531,(R Z7834 u104 104),(R u7 Z340 7)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨(R u12 Z2261 12),Z6100,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3337,Z6983,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z4972 u29 29) u93 93),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1751,(R (R Z5552 u29 29) u93 93),Z1751,Z1751⟩,⟨Z2455,Z6460,Z2455,Z2455⟩,⟨Z3610,(R Z7138 u74 74),Z3610,Z3610⟩⟩,⟨⟨Z926,(R Z5067 u84 84),Z926,Z926⟩,⟨Z1895,Z5666,Z1895,Z1895⟩,⟨(R u116 Z2694 116),(R Z6732 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3824,Z7494,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R Z7557 u104 104),(R u1 Z17 1)⟩,⟨Z1023,(R Z5117 u84 84),Z1023,Z1023⟩,⟨Z1957,Z5708,Z1957,Z1957⟩,⟨(R u62 Z2780 62),Z6758,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z267,Z4342,(R Z7737 u28 28),Z267⟩,⟨(R u120 Z1217 120),(R Z5254 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2207,(R Z5858 u117 117),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6882,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4679 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨Z2304,(R Z6196 u28 28),Z2304,Z2304⟩,⟨Z3428,Z7024,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),Z4996,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,Z5589,Z1790,Z1790⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7203,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4068 u29 29) u93 93),(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨Z1087,(R Z5141 u84 84),Z1087,Z1087⟩,⟨(R u7 Z1995 7),(R Z5730 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2840 63),Z6809,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4404 u29 29) u93 93),(R Z7767 u28 28),(R u7 Z304 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5283,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2232,Z5968,Z2232,Z2232⟩,⟨(R u126 Z3197 126),Z6903,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R Z4923 u29 29) u93 93),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u1 Z1674 1),(R (R Z5515 u29 29) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2364 62),Z6272,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,(R Z7061 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),Z5016,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1823,(R Z5613 u117 117),Z1823,Z1823⟩,⟨(R u116 Z2599 116),Z6628,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3735,(R (R Z7252 u28 28) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,Z7627,(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5179 u84 84) u117 117),Z1129,Z1129⟩,⟨(R Z2054 u56 56),(R Z5766 u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2945 57),(R Z6839 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4464,Z7802,(R u71 Z328 71)⟩,⟨Z1372,(R (R (R Z5423 u29 29) u93 93) u109 109),Z1372,Z1372⟩,⟨(R u12 Z2249 12),Z6036,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6928,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z623 u29 29),Z4957,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1726,(R (R Z5536 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u63 Z2415 63),Z6408,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3534,(R Z7119 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R Z885 u26 26),Z5042,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1858 116),(R Z5639 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2644 116),(R Z6713 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3783,Z7287,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4182 u84 84),Z7698,(R Z189 u76 76)⟩,⟨(R u71 Z1169 71),(R (R Z5230 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,Z5800,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6859,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4562,Z7850,(R u7 Z344 7)⟩,⟨(R u90 Z1424 90),Z5448,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2271,(R Z6120 u74 74),Z2271,Z2271⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z4977 u29 29) u93 93),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1756,(R (R (R Z5560 u29 29) u93 93) u109 109),Z1756,Z1756⟩,⟨(R u16 Z2472 16),(R Z6476 u104 104),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3616,(R Z7142 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z942,(R Z5092 u84 84),Z942,Z942⟩,⟨(R Z1919 u109 109),(R Z5672 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2700 116),(R (R Z6738 u28 28) u74 74),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3835,Z7508,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,Z7572,(R u65 Z21 65)⟩,⟨(R Z1049 u29 29),(R Z5122 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1973 u104 104),Z5712,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2792 62),Z6763,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z273,(R (R Z4371 u29 29) u93 93),(R Z7744 u28 28),Z273⟩,⟨(R u120 Z1228 120),Z5261,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2216,Z5898,Z2216,Z2216⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6888 u74 74),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z444 12),(R (R (R Z4907 u29 29) u84 84) u93 93),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5486 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2316 u61 61),Z6212,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3443,(R Z7044 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z5002,(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1799,Z5593,Z1799,Z1799⟩,⟨Z2560,(R Z6568 u28 28),Z2560,Z2560⟩,⟨Z3689,(R Z7210 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,Z7599,(R u1 Z39 1)⟩,⟨Z1102,(R Z5146 u84 84),Z1102,Z1102⟩,⟨(R u71 Z2018 71),Z5738,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2857 120),(R Z6813 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4415 u29 29) u93 93),Z7772,(R u7 Z315 7)⟩,⟨Z1341,(R (R Z5288 u109 109) u117 117),Z1341,Z1341⟩,⟨Z2237,Z5988,Z2237,Z2237⟩,⟨(R u126 Z3207 126),Z6909,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4927,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),(R (R Z5521 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z6292,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3509,(R Z7083 u74 74),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z840 65),Z5022,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z5619,Z1831,Z1831⟩,⟨Z2626,Z6644,Z2626,Z2626⟩,⟨Z3754,Z7258,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4142 u84 84),(R Z7649 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5209,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4482 u109 109),Z7814,(R u71 Z332 71)⟩,⟨Z1377,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1377,Z1377⟩,⟨Z2253,Z6056,Z2253,Z2253⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4962 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1735,(R (R Z5542 u29 29) u93 93),Z1735,Z1735⟩,⟨Z2434,Z6424,Z2434,Z2434⟩,⟨Z3550,(R Z7124 u74 74),Z3550,Z3550⟩⟩,⟨⟨(R u90 Z899 90),(R Z5058 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1866 u104 104),Z5654,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2648 116),Z6718,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3789,Z7337,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4210,Z7706,(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5236,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,(R (R Z5819 u109 109) u117 117),Z2173,Z2173⟩,⟨(R u57 Z3020 57),Z6865,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4594,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u62 Z1515 62),Z5458,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2279,(R Z6136 u74 74),Z2279,Z2279⟩,⟨Z3373,(R Z6998 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4982,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1760,(R (R Z5566 u29 29) u93 93),Z1760,Z1760⟩,⟨(R Z2501 u104 104),(R Z6496 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3633,(R Z7152 u74 74),Z3633,Z3633⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5678,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6743 u74 74) u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3860,(R Z7522 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7533,(R u1 Z7 1)⟩,⟨Z973,(R (R (R Z5108 u29 29) u84 84) u93 93),Z973,Z973⟩,⟨Z1928,Z5688,Z1928,Z1928⟩,⟨Z2738,Z6751,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),Z7719,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,Z5241,Z1199,Z1199⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5830 u109 109),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6871,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4614,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1574 u29 29),Z5466,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2290 u76 76),(R Z6160 u74 74),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3384,Z7005,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4987 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1765,Z1765⟩,⟨(R (R Z2506 u80 80) u104 104),Z6512,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3647,(R (R Z7158 u74 74) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),Z7584,(R u65 Z27 65)⟩,⟨Z1076,(R Z5129 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5719,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z6795,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,(R (R Z4393 u29 29) u93 93),(R Z7751 u28 28),Z292⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5270,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2222,Z5930,Z2222,Z2222⟩,⟨(R u116 Z3117 116),(R Z6893 u74 74),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z535,(R (R Z4913 u84 84) u109 109),Z535,Z535⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5504 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨Z3472,(R Z7049 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z5007,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1815,Z5602,Z1815,Z1815⟩,⟨(R Z2584 u52 52),Z6588,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3708,Z7227,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,Z7608,(R u1 Z44 1)⟩,⟨Z1118,(R Z5163 u84 84),Z1118,Z1118⟩,⟨(R Z2024 u104 104),Z5754,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6823,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4435,Z7783,(R u71 Z320 71)⟩,⟨Z1361,Z5301,Z1361,Z1361⟩,⟨Z2242,Z6005,Z2242,Z2242⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6920,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4933 u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1703 65),(R (R Z5526 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),Z6368,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,(R (R Z7097 u28 28) u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z851 65),(R Z5031 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u52 52),(R Z5627 u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2633,Z6672,Z2633,Z2633⟩,⟨Z3762,Z7266,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4157 u84 84) u109 109),Z7667,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5222 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5784 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),Z6850,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4500 u117 117),(R Z7826 u104 104),(R u7 Z337 7)⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨(R u12 Z2258 12),Z6080,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3324,Z6976,Z3324,Z3324⟩⟩,⟨⟨Z657,(R (R Z4969 u29 29) u93 93),Z657,Z657⟩,⟨Z1746,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1746,Z1746⟩,⟨(R Z2452 u127 127),Z6448,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3579,(R (R Z7133 u28 28) u74 74),Z3579,Z3579⟩⟩,⟨⟨(R Z913 u84 84),(R Z5063 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,Z5661,Z1888,Z1888⟩,⟨Z2658,(R Z6726 u104 104),Z2658,Z2658⟩,⟨Z3808,Z7377,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R Z7547 u104 104),(R u1 Z14 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5113 u29 29) u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1948,Z5696,Z1948,Z1948⟩,⟨(R Z2745 u61 61),Z6755,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R Z7733 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),Z5248,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2198,(R Z5843 u117 117),Z2198,Z2198⟩,⟨(R u121 Z3047 121),(R Z6877 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4660 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5473 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2294 u76 76),Z6184,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),Z4993,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z6532,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,(R (R Z7163 u74 74) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4054,(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨Z1080,(R Z5136 u84 84),Z1080,Z1080⟩,⟨(R u7 Z1990 7),(R Z5726 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2837,Z6802,Z2837,Z2837⟩⟩,⟨⟨Z296,(R (R Z4400 u29 29) u93 93),(R (R Z7762 u28 28) u104 104),Z296⟩,⟨(R u121 Z1277 121),Z5275,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,(R Z5957 u74 74),Z2226,Z2226⟩,⟨(R u62 Z3193 62),(R Z6897 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4917 u84 84) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5512 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2358 62),Z6260,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3491,(R (R Z7058 u28 28) u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R Z5013 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5609 u109 109),Z1819,Z1819⟩,⟨(R u116 Z2590 116),(R Z6612 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3718,Z7244,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4107 u117 117),Z7619,(R u65 Z65 65)⟩,⟨(R Z1126 u94 94),(R Z5172 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2051 u56 56),(R Z5761 u109 109),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2936 57),Z6833,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4455 u117 117),Z7793,(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R (R Z5420 u29 29) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2246 12),Z6020,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3302 126),Z6925,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z612,Z4954,Z612,Z612⟩,⟨Z1718,(R (R Z5533 u29 29) u93 93),Z1718,Z1718⟩,⟨(R u63 Z2404 63),Z6392,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3525,(R Z7103 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z864,Z5037,Z864,Z864⟩,⟨(R u116 Z1852 116),Z5633,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2640 116),Z6692,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3778,Z7275,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4171 u84 84),(R Z7688 u28 28),(R u12 Z161 12)⟩,⟨(R u71 Z1163 71),(R (R (R Z5227 u29 29) u93 93) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u109 109),(R Z5794 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2963 121),Z6856,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4539 u117 117),Z7837,(R u7 Z341 7)⟩,⟨Z1392,Z5445,Z1392,Z1392⟩,⟨(R u12 Z2262 12),(R Z6104 u74 74),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3339,Z6986,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z4973 u29 29) u93 93),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1752,(R (R Z5553 u29 29) u93 93),Z1752,Z1752⟩,⟨Z2459,Z6464,Z2459,Z2459⟩,⟨Z3613,(R Z7139 u74 74),Z3613,Z3613⟩⟩,⟨⟨Z930,(R (R (R Z5088 u29 29) u84 84) u93 93),Z930,Z930⟩,⟨Z1897,Z5667,Z1897,Z1897⟩,⟨(R u116 Z2695 116),(R Z6734 u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3825,Z7495,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,Z7561,(R u1 Z18 1)⟩,⟨(R Z1044 u29 29),(R (R Z5119 u84 84) u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1968,(R Z5709 u109 109),Z1968,Z1968⟩,⟨(R u62 Z2781 62),(R Z6759 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z268,Z4346,(R Z7741 u28 28),Z268⟩,⟨Z1222,Z5256,Z1222,Z1222⟩,⟨Z2209,Z5874,Z2209,Z2209⟩,⟨(R u121 Z3060 121),(R Z6884 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4686,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1608,(R Z5482 u109 109),Z1608,Z1608⟩,⟨Z2308,Z6200,Z2308,Z2308⟩,⟨Z3430,(R Z7040 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),Z4997,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R Z5590 u109 109),Z1791,Z1791⟩,⟨(R u121 Z2547 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,Z7204,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z4074,(R Z7596 u28 28),Z35⟩,⟨Z1088,(R Z5142 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2842 63),Z6810,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4405 u29 29) u93 93) u117 117),Z7769,(R u7 Z306 7)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z5285 u109 109),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2233,Z5976,Z2233,Z2233⟩,⟨(R u126 Z3198 126),Z6905,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4924,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1675 1),(R (R Z5516 u29 29) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2365 62),(R Z6276 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R Z7062 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),(R Z5017 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨(R u116 Z2602 116),Z6632,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3737,(R Z7253 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4134 u29 29) u84 84) u93 93),Z7637,(R Z87 u74 74)⟩,⟨(R u7 Z1132 7),(R Z5181 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),Z5768,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),(R Z6840 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4470,Z7804,(R u71 Z329 71)⟩,⟨Z1373,(R (R Z5424 u29 29) u93 93),Z1373,Z1373⟩,⟨Z2250,Z6040,Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z6950,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4958 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1727,(R (R Z5537 u29 29) u93 93),Z1727,Z1727⟩,⟨(R u63 Z2417 63),(R Z6412 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3545,(R Z7121 u74 74),Z3545,Z3545⟩⟩,⟨⟨Z887,(R Z5043 u117 117),Z887,Z887⟩,⟨Z1859,Z5641,Z1859,Z1859⟩,⟨(R u116 Z2645 116),Z6714,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3784,Z7314,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4194,Z7699,(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,Z5805,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6860,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4570,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R Z5450 u117 117),Z1427,Z1427⟩,⟨Z2273,(R Z6124 u74 74),Z2273,Z2273⟩,⟨Z3353,(R Z6994 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z705,Z4979,Z705,Z705⟩,⟨Z1757,(R (R (R Z5561 u29 29) u93 93) u109 109),Z1757,Z1757⟩,⟨(R Z2475 u64 64),Z6480,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3619,(R Z7145 u74 74),Z3619,Z3619⟩⟩,⟨⟨Z943,(R (R Z5094 u84 84) u109 109),Z943,Z943⟩,⟨(R Z1920 u117 117),Z5673,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6740 u74 74),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3854,Z7515,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,Z7574,(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R (R Z5123 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1974 u104 104),(R Z5713 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6773,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z287,(R (R Z4380 u29 29) u93 93),(R Z7745 u28 28),Z287⟩,⟨(R Z1229 u84 84),Z5262,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2217,Z5902,Z2217,Z2217⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6889 u74 74),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4908 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1637,Z5488,Z1637,Z1637⟩,⟨(R Z2318 u61 61),(R Z6216 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3445,(R Z7045 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z5003,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1805,(R Z5594 u117 117),Z1805,Z1805⟩,⟨Z2579,Z6572,Z2579,Z2579⟩,⟨Z3690,(R Z7217 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R Z7600 u104 104),(R u1 Z40 1)⟩,⟨Z1103,(R (R Z5149 u84 84) u109 109),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5739 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6814,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4416 u29 29) u93 93),Z7776,(R u7 Z316 7)⟩,⟨Z1352,(R Z5290 u109 109),Z1352,Z1352⟩,⟨Z2238,(R Z5992 u28 28),Z2238,Z2238⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6911,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4928,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u65 Z1695 65),(R (R Z5522 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z6352,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3510,(R Z7084 u74 74),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z843 65),(R Z5025 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5621 u117 117),Z1833,Z1833⟩,⟨Z2629,Z6652,Z2629,Z2629⟩,⟨Z3756,Z7259,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4143 u84 84),Z7654,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5210,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),(R Z6844 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4486,(R Z7818 u104 104),(R u71 Z333 71)⟩,⟨Z1381,(R (R Z5429 u29 29) u93 93),Z1381,Z1381⟩,⟨Z2254,Z6057,Z2254,Z2254⟩,⟨Z3320,(R Z6961 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4964,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1739,(R (R (R Z5543 u29 29) u93 93) u109 109),Z1739,Z1739⟩,⟨(R (R Z2448 u109 109) u127 127),Z6428,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3551,(R (R Z7128 u28 28) u74 74),Z3551,Z3551⟩⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,⟨(R u116 Z2649 116),Z6719,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3792,Z7347,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z194,Z4212,(R Z7707 u104 104),Z194⟩,⟨Z1182,Z5237,Z1182,Z1182⟩,⟨(R Z2183 u122 122),(R Z5821 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,Z4595,Z387,Z387⟩,⟨(R u62 Z1516 62),Z5459,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2280,(R Z6144 u74 74),Z2280,Z2280⟩,⟨Z3375,Z7001,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4983 u109 109),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1761,(R (R Z5567 u29 29) u93 93),Z1761,Z1761⟩,⟨(R (R Z2502 u80 80) u104 104),Z6500,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3635,(R (R Z7153 u74 74) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5103 u29 29) u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z5680 u109 109),Z1924,Z1924⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6744 u74 74),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3861,(R Z7525 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38623 ok38623)
