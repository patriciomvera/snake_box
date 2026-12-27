import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21065 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 810740295796162600) (lf 155659) (lf 155659)) (node (lf 92919941079177) (lf 14362034262) (lf 92919941079177) (lf 92919941079177)) (lf 14295916739) (lf 136905708437736)) (node (node (lf 7527046280383705464964) (lf 7527091331768779194412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 7969714090555602108424) (lf 132503030849709) (lf 132503030849709)) (lf 991321) (lf 3457357)) (node (node (lf 117659959222406) (lf 8855392017465150701620) (lf 117659959222406) (lf 117659959222406)) (node (lf 4094124085) (lf 6051252713483388846100) (lf 4094124085) (lf 4094124085)) (lf 135805726957799) (lf 11274616839)) (node (node (lf 2617548835) (lf 105559827677242) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 7969849220534656024624) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13503521126143398363182) (lf 16644104312))) (node (node (node (lf 1335443) (lf 8855256902879259574312) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 9150621011627589025888) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 9003002018649834406084) (lf 3211535)) (node (node (lf 927837190414745734) (lf 864785693166534700) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8855301943827497320592) (lf 8560081958509419560968) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738461) (lf 3391845)) (node (node (lf 85232590831888008332066826) (lf 1080962874132430900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886466742) (lf 8560262109091584475156) (lf 12886466742) (lf 12886466742)) (lf 9076870068535266164902) (lf 98965107015732)) (node (node (lf 99517145063587) (lf 15435874362) (lf 99517145063587) (lf 99517145063587)) (lf 1477237858288304136) (lf 16175194345) (lf 6715425576528734748700))) (node (node (node (lf 13221798021) (lf 9150503887250951602216) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 666609718919331852) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 119311441649815) (lf 3227943)) (node (node (lf 1812127763) (lf 9150404814656219037748) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 6051198665889813790732) (lf 3691307031) (lf 3691307031)) (lf 15101321433) (lf 3506547)) (node (node (lf 990879889489084564) (lf 8855301946572114755638) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 8560172038198548529174) (lf 5033730115) (lf 5033730115)) (lf 8121032745) (lf 1116992772206690358)) (node (node (lf 88859811120685952352403462) (lf 123158187999296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1695823) (lf 679987) (lf 8486322014807327686684))) (node (node (node (lf 92368641532036) (lf 11275108392) (lf 92368641532036) (lf 92368641532036)) (node (lf 16040468655) (lf 6493920521460625080328) (lf 16040468655) (lf 16040468655)) (lf 5973401685) (lf 3244351)) (node (node (lf 117108525670533) (lf 8486367063997741006900) (lf 117108525670533) (lf 117108525670533)) (node (lf 450601) (lf 7010456379322219577356) (lf 450601) (lf 450601)) (lf 57731139018789) (lf 819740903416971292)) (node (node (lf 2214830097) (lf 9150548930943806783542) (lf 2214830097) (lf 2214830097)) (node (lf 55531042086981) (lf 8560262115688654241824) (lf 55531042086981) (lf 55531042086981)) (lf 16040681643) (lf 1117010364661170262)) (node (node (lf 3288670247) (lf 9150666036628746534988) (lf 3288670247) (lf 3288670247)) (lf 15101190349) (lf 2023543) (lf 1035913683048022044)))) (node (node (node (node (lf 548899) (lf 810740297943646248) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 9150621006130030886998) (lf 128104447402121) (lf 128104447402121)) (lf 1744981) (lf 1007707)) (node (node (lf 647185) (lf 9150404810258172526636) (lf 647185) (lf 647185)) (node (lf 106114751766697) (lf 6493992579054663139336) (lf 106114751766697) (lf 106114751766697)) (lf 136904298930389) (lf 3473749)) (node (node (lf 270359) (lf 8265105214304626065460) (lf 270359) (lf 270359)) (node (lf 4362575917) (lf 7969714097152671875092) (lf 4362575917) (lf 4362575917)) (lf 128108608413863) (lf 810742500255236140)) (node (node (lf 11476967587) (lf 12885426234) (lf 11476967587) (lf 11476967587)) (node (lf 7047012421) (lf 8560172060188781084734) (lf 7047012421) (lf 7047012421)) (lf 16175194287) (lf 6715371533333206204444))) (node (node (node (lf 1089541) (lf 11274764328) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 9003002018649834291348) (lf 3326223)) (node (node (lf 3288473609) (lf 9150503889449974857772) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 8560172030501967134728) (lf 3959873587) (lf 3959873587)) (lf 12913153249393488019486) (lf 3359079)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7010483406417541988374) (lf 1581121) (lf 1581121)) (lf 66527500755045) (lf 12080701492)) (node (node (lf 99517145063557) (lf 9150503900445091135552) (lf 99517145063557) (lf 99517145063557)) (lf 12175256455500754599946) (lf 132507057856689) (lf 7822230220953321111580))) (node (node (node (lf 581639) (lf 116559507521576) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 1103509461987557396) (lf 3288719399) (lf 3288719399)) (lf 122609976533143) (lf 3424553)) (node (node (lf 10403111059) (lf 98962086772788) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 7010429357724455305228) (lf 135802505322647) (lf 135802505322647)) (lf 123709890961569) (lf 3449251)) (node (node (lf 2214846491) (lf 7896125297933001785398) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8560262110191096102934) (lf 14161584323) (lf 14161584323)) (lf 136904835915945) (lf 112159514787898)) (node (node (lf 127005875314855) (lf 126456722931776) (lf 127005875314855) (lf 127005875314855)) (lf 6375989319) (lf 2007251) (lf 1008892084880883740))) (node (node (node (lf 614411) (lf 9150666016837537234984) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8559955857719852957704) (lf 12819226791) (lf 12819226791)) (lf 8120901719) (lf 3547567)) (node (node (lf 954848892909928580) (lf 7896125296833490157620) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705077) (lf 6125039685380314759180) (lf 8120705077) (lf 8120705077)) (lf 13134604253569890156580) (lf 810740300963545128)) (node (node (lf 53330676293661) (lf 1008906378800791606) (lf 53330676293661) (lf 53330676293661)) (node (lf 112163408068740) (lf 7969786164642314584102) (lf 112163408068740) (lf 112163408068740)) (lf 130857723052202) (lf 136348770959450)) (node (node (lf 7046766631) (lf 9150548947436481200212) (lf 7046766631) (lf 7046766631)) (lf 15101173905) (lf 7986798679) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 9150395800859894513704) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 136353804124246) (lf 128104984289417) (lf 128104984289417)) (lf 12544308436063486623764) (lf 1941725)) (node (node (lf 1187975) (lf 954857684640153644) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 7231871349203642138632) (lf 132504104607917) (lf 132504104607917)) (lf 136354476007638) (lf 3490135)) (node (node (lf 270357) (lf 117659824472116) (lf 270357) (lf 270357)) (node (lf 4094009373) (lf 7010501419716539875348) (lf 4094009373) (lf 4094009373)) (lf 135805726941383) (lf 1116987274648551468)) (node (node (lf 15235113123) (lf 1117009263874179130) (lf 15235113123) (lf 15235113123)) (node (lf 7047012361) (lf 8191327255104513048646) (lf 7047012361) (lf 7047012361)) (lf 1080995317645164718) (lf 9150341751067296202780))) (node (node (node (lf 10000343173) (lf 8265006128515753967656) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 1117024657037197412) (lf 97318390292645) (lf 97318390292645)) (lf 52232641372183) (lf 3277083)) (node (node (lf 1187981) (lf 11543461932) (lf 1187981) (lf 1187981)) (node (lf 3557072917) (lf 8781541966586139164680) (lf 3557072917) (lf 3557072917)) (lf 15034212558) (lf 3309935)) (node (node (lf 18143888187405) (lf 954863182198292534) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 8191075027137100775446) (lf 4362477601) (lf 4362477601)) (lf 7047274537) (lf 954863185621057590)) (node (node (lf 810740302977712260) (lf 9150539929242110165056) (lf 810740302977712260) (lf 810740302977712260)) (lf 927853687049044106) (lf 974965) (lf 810733701544968220))) (node (node (node (lf 1630343) (lf 9150548923247225389096) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 5534653800828964536328) (lf 4228243499) (lf 4228243499)) (lf 8191327264458147414166) (lf 3178801)) (node (node (lf 3557007381) (lf 1116991671687921716) (lf 3557007381) (lf 3557007381)) (node (lf 135252682399894) (lf 7969660049559096819724) (lf 135252682399894) (lf 135252682399894)) (lf 1859683) (lf 3375485)) (node (node (lf 2080595991) (lf 112162400469046) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 7305631313796454940698) (lf 15235342531) (lf 15235342531)) (lf 136355080093864) (lf 12886007872)) (node (node (lf 8486285992611741450374) (lf 8486457149184428113996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695943) (lf 135256306630866) (lf 105563585773596))) (node (node (node (lf 1663115) (lf 7527082324569524437036) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 7305586267904576503816) (lf 1450033) (lf 1450033)) (lf 66526963769429) (lf 3293511)) (node (node (lf 3691241495) (lf 8855355988668131672116) (lf 3691241495) (lf 3691241495)) (node (lf 532521) (lf 8560262104693537964044) (lf 532521) (lf 532521)) (lf 61029942616103) (lf 954855489039663144)) (node (node (lf 123708011454621) (lf 12214632502) (lf 123708011454621) (lf 123708011454621)) (node (lf 6912925767) (lf 8191210143922015158310) (lf 6912925767) (lf 6912925767)) (lf 1941709) (lf 15033491552)) (node (node (lf 2751766537) (lf 1080980466318475348) (lf 2751766537) (lf 2751766537)) (lf 123159128408208) (lf 16712130743) (lf 774711498777133096)))) (node (node (node (node (lf 1597575) (lf 7822239234749645635624) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957384) (lf 15435874394) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 119311307530389) (lf 3482023)) (node (node (lf 1695883) (lf 1080958476085575724) (lf 1695883) (lf 1695883)) (node (lf 132503030800529) (lf 8560036922513145774088) (lf 132503030800529) (lf 132503030800529)) (lf 15101305037) (lf 3440993)) (node (node (lf 729121) (lf 12080332852) (lf 729121) (lf 729121)) (node (lf 11732417495893935505438) (lf 7969876226739257507860) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 9076870068535266394310) (lf 98965375107124)) (node (node (lf 55528894308389) (lf 136347495645242) (lf 55528894308389) (lf 55528894308389)) (lf 7047159817) (lf 1657386792662138928) (lf 7084324429206577840156))) (node (node (node (lf 11074117765) (lf 9150449844055423057960) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (lf 119311441748119) (lf 3522845)) (node (node (lf 11879587985) (lf 136350985551916) (lf 11879587985) (lf 11879587985)) (node (lf 134152566636692) (lf 8781623031379431981064) (lf 134152566636692) (lf 134152566636692)) (lf 193520556818520) (lf 3457393)) (node (node (lf 121506840682645) (lf 7822284278442500816950) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953567392) (lf 8191120063133374562326) (lf 12953567392) (lf 12953567392)) (lf 8121032805) (lf 1008906381418037302)) (node (node (lf 56628540153895) (lf 9150548936441364922432) (lf 56628540153895) (lf 56628540153895)) (lf 15906480331) (lf 1007715) (lf 7527091322972686172188))) (node (node (node (lf 79174032212100) (lf 123156577386536) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 5534689829625983565832) (lf 7449600047) (lf 7449600047)) (lf 9076798001593970114710) (lf 3309873)) (node (node (lf 99516339626131) (lf 7896071253637961613364) (lf 99516339626131) (lf 99516339626131)) (node (lf 450613) (lf 5682272791614206427148) (lf 450613) (lf 450613)) (lf 15504007331) (lf 3473789)) (node (node (lf 6375596055) (lf 9150539923744552026166) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 7969849211738563002400) (lf 1613893) (lf 1613893)) (lf 16040960203) (lf 1035944471588290644)) (node (node (lf 1384489) (lf 1080976068271964236) (lf 1384489) (lf 1384489)) (lf 16040714443) (lf 958517) (lf 8486457122796149047324))) (node (node (node (lf 112710479126669) (lf 8486313016404165951532) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494649641645491191848) (lf 5903651732698609958920) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 8120901717) (lf 3490121)) (node (node (lf 118209782145171) (lf 954862083089530932) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 6051225691885624573972) (lf 34638576050203) (lf 34638576050203)) (lf 108203214755541699262988326) (lf 92368037249064)) (node (node (lf 123158188531868) (lf 131953610063926) (lf 123158188531868) (lf 123158188531868)) (node (lf 127008023044291) (lf 8191327237512327004198) (lf 127008023044291) (lf 127008023044291)) (lf 15906480301) (lf 136348770959460)) (node (node (lf 57727649128457) (lf 9150666041026793046100) (lf 57727649128457) (lf 57727649128457)) (lf 5839167571) (lf 1117028512710705334) (lf 8486276985408123666472))))) (node (node (node (node (node (lf 286731) (lf 7084360464600666636328) (lf 286731) (lf 286731)) (node (lf 128104447402149) (lf 9150593984532266614870) (lf 128104447402149) (lf 128104447402149)) (lf 14295916691) (lf 136905708437720)) (node (node (lf 7527046286980976582794) (lf 7822239236948668891180) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783081) (lf 8191075019440519381000) (lf 106114751783081) (lf 106114751783081)) (lf 123709622509781) (lf 3375445)) (node (node (lf 2214780949) (lf 9150539922645040398388) (lf 2214780949) (lf 2214780949)) (node (lf 4094124077) (lf 6125039689778361270292) (lf 4094124077) (lf 4094124077)) (lf 131407277777095) (lf 11274616843)) (node (node (lf 2885984291) (lf 1035933474257109050) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 8560145030894435418160) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1648378493358686254) (lf 16644137080))) (node (node (node (lf 1597587) (lf 9150404808059149271080) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 126458870415456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 1187857) (lf 8486367059599694495788) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497287824) (lf 7969849198544423469064) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1826911) (lf 3424613)) (node (node (lf 85232590957989897410068490) (lf 1116991671688265780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12886466734) (lf 5903651740395191353366) (lf 12886466734) (lf 12886466734)) (lf 9076870067985174806694) (lf 98965375451188)) (node (node (lf 99517413499043) (lf 1117024657037197370) (lf 99517413499043) (lf 99517413499043)) (lf 1663051) (lf 132507192074417) (lf 810733698726395932))) (node (node (node (lf 73735) (lf 8265096200508301541416) (lf 73735) (lf 73735)) (node (lf 1062946280693858444) (lf 1103489670777962516) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 135804250415255) (lf 3260711)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 6124985642184786214924) (lf 34638307581975) (lf 34638307581975)) (lf 123710025179297) (lf 3252619)) (node (node (lf 990879889489084556) (lf 9150449851752004452406) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033746499) (lf 7969885235038023893014) (lf 5033746499) (lf 5033746499)) (lf 108807751488355205487820840) (lf 1116992772475125814)) (node (node (lf 100616656707747) (lf 1035933474257403968) (lf 100616656707747) (lf 100616656707747)) (lf 5302214727) (lf 111830139851395718072385586) (lf 9150404801462079504412))) (node (node (node (lf 106507) (lf 8855473075661373751336) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 7231790284410349322248) (lf 11745452199) (lf 11745452199)) (lf 6510288983) (lf 3277119)) (node (node (lf 117110136348821) (lf 8855301945472603127860) (lf 117110136348821) (lf 117110136348821)) (node (lf 991287) (lf 7231817308207136849932) (lf 991287) (lf 991287)) (lf 13134604255219359170628) (lf 1116978478555529244)) (node (node (lf 4362346525) (lf 117659958689846) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289283) (lf 6494001601647080685604) (lf 117111747289283) (lf 117111747289283)) (lf 15235375275) (lf 14362402902)) (node (node (lf 26940786663433) (lf 136353133035596) (lf 26940786663433) (lf 26940786663433)) (lf 16174932173) (lf 8121147495) (lf 123155772080156)))) (node (node (node (node (lf 1106053) (lf 810740298614734888) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 126458199326806) (lf 97318121808009) (lf 97318121808009)) (lf 46734814781461) (lf 1007675)) (node (node (lf 647199) (lf 100067101294636) (lf 647199) (lf 647199)) (node (lf 97318390276241) (lf 7231862342004387381256) (lf 97318390276241) (lf 97318390276241)) (lf 123159866687700) (lf 3490133)) (node (node (lf 188425) (lf 963869283015376948) (lf 188425) (lf 188425)) (node (lf 4362575901) (lf 8191075026037589147668) (lf 4362575901) (lf 4362575901)) (lf 131407143526599) (lf 819749699509993516)) (node (node (lf 15235063971) (lf 954875276826345530) (lf 15235063971) (lf 15235063971)) (node (lf 4765294601) (lf 7969885260326791331908) (lf 4765294601) (lf 4765294601)) (lf 132507192058031) (lf 7084306414808068325404))) (node (node (node (lf 872488965) (lf 7822284270745919422504) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1080990361923141732) (lf 26941055131685) (lf 26941055131685)) (lf 1761367) (lf 3227927)) (node (node (lf 3288604689) (lf 9150539918246993887276) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 7969885227341442498568) (lf 1482805) (lf 1482805)) (lf 12913148743045081579550) (lf 3342697)) (node (node (lf 18143888236565) (lf 9150666023434607001652) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 7231844335302459260950) (lf 4362592305) (lf 4362592305)) (lf 7047274597) (lf 12080734260)) (node (node (lf 99517413499013) (lf 7896161332227578953792) (lf 99517413499013) (lf 99517413499013)) (lf 13893214411) (lf 16175177905) (lf 7896017197248293535772))) (node (node (node (lf 1122439) (lf 963862685274521640) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 1103489671851704356) (lf 4228259887) (lf 4228259887)) (lf 135804653068439) (lf 3162411)) (node (node (lf 14161207443) (lf 1008905279020417076) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 7231790286609372577804) (lf 135801968320663) (lf 135801968320663)) (lf 15101304993) (lf 3506553)) (node (node (lf 2214846487) (lf 918834386253217846) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 6051252716781923729434) (lf 15235326147) (lf 15235326147)) (lf 136905372803241) (lf 136348770959418)) (node (node (lf 127005875298467) (lf 9150666030031676768320) (lf 127005875298467) (lf 127005875298467)) (lf 7449731143) (lf 2023651) (lf 1080949679992553500))) (node (node (node (lf 1155211) (lf 131952670539816) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 5903633718300100444168) (lf 16040452263) (lf 16040452263)) (lf 729175) (lf 3211591)) (node (node (lf 954862087519248530) (lf 8265060178308352278580) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 434217) (lf 7231844329804901122060) (lf 434217) (lf 434217)) (lf 13134604255219358924836) (lf 810740301231980584)) (node (node (lf 6510092321) (lf 123157516910646) (lf 6510092321) (lf 6510092321)) (node (lf 116561454579844) (lf 8191147093527231856678) (lf 116561454579844) (lf 116561454579844)) (lf 129757540335786) (lf 1106010)) (node (node (lf 57727112241161) (lf 117661971955796) (lf 57727112241161) (lf 57727112241161)) (lf 16174915729) (lf 7986667575) (lf 9150666010240467468316)))) (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 131948912345178) (lf 792726454291169416) (lf 792726454291169416)) (lf 102762974708232082422267924) (lf 16376496348)) (node (node (lf 1433745) (lf 94564040261676) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 7305658325498614562824) (lf 132503030833297) (lf 132503030833297)) (lf 136354476007636) (lf 3277151)) (node (node (lf 172041) (lf 1008905279020679220) (lf 172041) (lf 172041)) (node (lf 1564735) (lf 7231871355800711905300) (lf 1564735) (lf 1564735)) (lf 135805726941351) (lf 1116987274916986924)) (node (node (lf 1351717) (lf 14227767354) (lf 1351717) (lf 1351717)) (node (lf 7047159877) (lf 8560262136579375169606) (lf 7047159877) (lf 7047159877)) (lf 1974385) (lf 92369446043676))) (node (node (node (lf 11074084997) (lf 864783494143279144) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 16107044964) (lf 130304007577771) (lf 130304007577771)) (lf 103367511432038939215151174) (lf 3375389)) (node (node (lf 10805715081) (lf 9150593961442522431532) (lf 10805715081) (lf 10805715081)) (node (lf 93091568025196665124454420) (lf 7969903241739952013320) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 123160269340878) (lf 3342703)) (node (node (lf 10478020867438799962132) (lf 100062269489206) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115691323553) (lf 8560009908611962896406) (lf 106115691323553) (lf 106115691323553)) (lf 66528037642341) (lf 954863185889493046)) (node (node (lf 810742502000967812) (lf 116561118134336) (lf 810742502000967812) (lf 810742502000967812)) (lf 1679437) (lf 1007735) (lf 8855247889082935050268))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 5682227753418909384712) (lf 7449468971) (lf 7449468971)) (lf 9076798002144061571222) (lf 3211569)) (node (node (lf 5704491029) (lf 12080070708) (lf 5704491029) (lf 5704491029)) (node (lf 135252212498582) (lf 8191020978444014092300) (lf 135252212498582) (lf 135252212498582)) (lf 6913040483) (lf 3391869)) (node (node (lf 4228112411) (lf 7896161326730020814902) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 8191102050933888303130) (lf 14161633475) (lf 14161633475)) (lf 1117024664621465768) (lf 12886040640)) (node (node (lf 8486322021408760414342) (lf 9150539935839179931724) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1827023) (lf 991349) (lf 7896161312436369653788))) (node (node (node (lf 42334217805837) (lf 7822230229749414133804) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672361) (lf 7969669054559328321544) (lf 62125695672361) (lf 62125695672361)) (lf 6510288981) (lf 3342663)) (node (node (lf 5838725143) (lf 9150503893848021368884) (lf 5838725143) (lf 5838725143)) (node (lf 991297) (lf 5682272796012252938260) (lf 991297) (lf 991297)) (lf 57731273252903) (lf 963862688294420520)) (node (node (lf 123708011454609) (lf 8855473083357955145782) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 7969876236634862157862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941677) (lf 15033524320)) (node (node (lf 7046766629) (lf 1117009263874310228) (lf 7046766629) (lf 7046766629)) (lf 131955221430416) (lf 16577781975) (lf 7084324435803647606824)))) (node (node (node (node (lf 1204363) (lf 7896026211044618059816) (lf 1204363) (lf 1204363)) (node (lf 1044931881915941000) (lf 16107044954) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 121510599237781) (lf 3514795)) (node (node (lf 1433735) (lf 11543199788) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 8781397851398063046664) (lf 132504104607889) (lf 132504104607889)) (lf 15101304989) (lf 3490145)) (node (node (lf 729097) (lf 9150593965840568942644) (lf 729097) (lf 729097)) (node (lf 11732417495893667069982) (lf 7969885233938512265236) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 9076870068535266394278) (lf 864790093830291508)) (node (node (lf 55528894341157) (lf 737338) (lf 55528894341157) (lf 55528894341157)) (lf 1477237858288320580) (lf 202317723664432) (lf 7822194192156302082076))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 136355548954736) (lf 792728653582860428) (lf 792728653582860428)) (lf 122610110881991) (lf 3195173)) (node (node (lf 1319057) (lf 7822239241346715402292) (lf 1319057) (lf 1319057)) (node (lf 1499191) (lf 5534689831825006821388) (lf 1499191) (lf 1499191)) (lf 1585320401457315872) (lf 3482023)) (node (node (lf 121506840682637) (lf 7896071254737473241142) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953452704) (lf 7969849206241004863510) (lf 12953452704) (lf 12953452704)) (lf 7047258153) (lf 100064618643510)) (node (node (lf 88858040197222780681601030) (lf 117660629778496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15906480325) (lf 1007699) (lf 7822239228152575868956))) (node (node (node (lf 756683911430455428) (lf 1035920280117870632) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879702699) (lf 5682263782215928414216) (lf 11879702699) (lf 11879702699)) (lf 1777753) (lf 3424565)) (node (node (lf 117108525670547) (lf 864790090541957172) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623157) (lf 7969669056758351577100) (lf 8120623157) (lf 8120623157)) (lf 1859779) (lf 3506557)) (node (node (lf 6375858207) (lf 116560447045686) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 7305793446681575456800) (lf 5704884293) (lf 5704884293)) (lf 15906463915) (lf 1117009264881107028)) (node (node (lf 26940786663461) (lf 1117004865827799116) (lf 26940786663461) (lf 26940786663461)) (lf 14966972615) (lf 2040053) (lf 9150539909450900865052))) (node (node (node (lf 112711552868493) (lf 8855247897879028072492) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 7010483398720960593928) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8120967257) (lf 3195211)) (node (node (lf 100065692762246) (lf 8265096207105371308084) (lf 100065692762246) (lf 100065692762246)) (node (lf 94905178124558541550665770) (lf 6125012668180596998164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 131407277777123) (lf 92368305684520)) (node (node (lf 1008911880453062800) (lf 136351656640566) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023109831) (lf 8560262118987189125158) (lf 127008023109831) (lf 127008023109831)) (lf 1957999) (lf 1138788)) (node (node (lf 7046766601) (lf 131955623329876) (lf 7046766601) (lf 7046766601)) (lf 6107603027) (lf 2039929) (lf 8855211866882985787432))))) (node (node (node (node (node (lf 548875) (lf 7822230227550390878248) (lf 548875) (lf 548875)) (node (lf 97318121824393) (lf 1117010363385938006) (lf 97318121824393) (lf 97318121824393)) (lf 14430134467) (lf 1121531563521933528)) (node (node (lf 253969) (lf 7896026213243641315372) (lf 253969) (lf 253969)) (node (lf 132503030849705) (lf 8560009900915381501960) (lf 132503030849705) (lf 132503030849705)) (lf 136903762043093) (lf 3391829)) (node (node (lf 188437) (lf 116560312827956) (lf 188437) (lf 188437)) (node (lf 4094124061) (lf 7231844334202947633172) (lf 4094124061) (lf 4094124061)) (lf 131407277777063) (lf 11275427880)) (node (node (lf 2886000675) (lf 1080969471201902650) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 8191327243009885143088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194343) (lf 6346436651858344083484))) (node (node (node (lf 1597603) (lf 100066832859176) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 9150666047623862812768) (lf 11745468587) (lf 11745468587)) (lf 9002984002601856041108) (lf 3260687)) (node (node (lf 3288473613) (lf 8855301941074556616748) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827363070096) (lf 7305793433487435923464) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 53332690034775) (lf 3457381)) (node (node (lf 10470252682) (lf 12080414772) (lf 10470252682) (lf 10470252682)) (node (lf 105565935550638) (lf 8191048005539336503318) (lf 105565935550638) (lf 105565935550638)) (lf 1908841) (lf 1116991672695062580)) (node (node (lf 99517413531813) (lf 16643981370) (lf 99517413531813) (lf 99517413531813)) (lf 12175202411205714526218) (lf 16175194289) (lf 7084360458003596869660))) (node (node (node (lf 188423) (lf 954855486690852904) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 1103500665894404116) (lf 1433647) (lf 1433647)) (lf 122609976631495) (lf 3309863)) (node (node (lf 10403094675) (lf 954862082686664756) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 6272559594774731063308) (lf 105015642742935) (lf 105015642742935)) (lf 15101321377) (lf 3408249)) (node (node (lf 990878240020267148) (lf 105565330604086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 8191246163922941165590) (lf 13356277955) (lf 13356277955)) (lf 136905372803303) (lf 12214919222)) (node (node (lf 100617059377319) (lf 1116998268758032448) (lf 100617059377319) (lf 100617059377319)) (lf 6375989323) (lf 2023669) (lf 100066027552796))) (node (node (node (lf 221195) (lf 9150620980841263448104) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 7969660047360073564168) (lf 12819226795) (lf 12819226795)) (lf 66526963769431) (lf 3309887)) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362510377) (lf 7305604284502109274124) (lf 4362510377) (lf 4362510377)) (lf 13134604255219359170596) (lf 1116978478823964700)) (node (node (lf 6509830173) (lf 100062269751350) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289221) (lf 8560036937906308562980) (lf 117111747289221) (lf 117111747289221)) (lf 130857723248842) (lf 14362435670)) (node (node (lf 57727649128487) (lf 8265105231896812109908) (lf 57727649128487) (lf 57727649128487)) (lf 16175079631) (lf 8121147479) (lf 1080949679992897564)))) (node (node (node (node (lf 1138821) (lf 8486313014205142695976) (lf 1138821) (lf 1138821)) (node (lf 128104984289445) (lf 9150666042126304673878) (lf 128104984289445) (lf 128104984289445)) (lf 48933972254741) (lf 1007677)) (node (node (lf 81605370723245044590002182) (lf 864785690750566444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833321) (lf 8560027915313891016712) (lf 132503030833321) (lf 132503030833321)) (lf 1117015867454570708) (lf 3359063)) (node (node (lf 5972877321) (lf 8486466143189543338036) (lf 5972877321) (lf 5972877321)) (node (lf 4094074925) (lf 6272631656766815633428) (lf 4094074925) (lf 4094074925)) (lf 131407143526567) (lf 94567328596012)) (node (node (lf 11476983971) (lf 1117004865827602490) (lf 11476983971) (lf 11476983971)) (node (lf 7047159879) (lf 8560181070686570725444) (lf 7047159879) (lf 7047159879)) (lf 16040911055) (lf 8264898035527627112476))) (node (node (node (lf 1409359877) (lf 7896071247040891846696) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1117019159478976612) (lf 26941055131661) (lf 26941055131661)) (lf 52232775721031) (lf 3277079)) (node (node (lf 9731940489) (lf 116559775957036) (lf 9731940489) (lf 9731940489)) (node (lf 4094074917) (lf 8191246156226359771144) (lf 4094074917) (lf 4094074917)) (lf 123710025162959) (lf 3260783)) (node (node (lf 18143888236557) (lf 131953475846196) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 7305631311597431685142) (lf 4362592289) (lf 4362592289)) (lf 7584161895) (lf 864791193341919286)) (node (node (lf 810742502202319010) (lf 954868680830386240) (lf 810742502202319010) (lf 810742502202319010)) (lf 13758980291) (lf 16175145137) (lf 810733700873879580))) (node (node (node (lf 1237127) (lf 8265105207707556298792) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 1103509466550960216) (lf 7449485359) (lf 7449485359)) (lf 135804116066455) (lf 3195179)) (node (node (lf 945840594210685075) (lf 98962757861428) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 104465886920854) (lf 7305577262904345001996) (lf 104465886920854) (lf 104465886920854)) (lf 15101272225) (lf 3187075)) (node (node (lf 4228128799) (lf 8486421108292781178934) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 6125039693076896153626) (lf 13624729795) (lf 13624729795)) (lf 136355549880550) (lf 1138746)) (node (node (lf 127005875364007) (lf 131954281152576) (lf 127005875364007) (lf 127005875364007)) (lf 7449862223) (lf 2023635) (lf 1116978477548388380))) (node (node (node (lf 1269899) (lf 136350717116456) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 7010438362724686807048) (lf 16040583343) (lf 16040583343)) (lf 8120901719) (lf 3227975)) (node (node (lf 954862087049461892) (lf 918833286741590068) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120606761) (lf 7305631306099873546252) (lf 8120606761) (lf 8120606761)) (lf 1892455) (lf 819747500218302504)) (node (node (lf 106113677893777) (lf 1080963973644058678) (lf 106113677893777) (lf 106113677893777)) (node (lf 116561924366468) (lf 8560081975002093977638) (lf 116561924366468) (lf 116561924366468)) (lf 130857051963562) (lf 1138778)) (node (node (lf 3288670245) (lf 9150593983432754987092) (lf 3288670245) (lf 3288670245)) (lf 16175079569) (lf 16712130791) (lf 136349911810076)))) (node (node (node (node (lf 1204359) (lf 819747495050919976) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 819290) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12544308434414017740820) (lf 3318163)) (node (node (lf 1695889) (lf 94564711350316) (lf 1695889) (lf 1695889)) (node (lf 106114751733905) (lf 7969741112153366380552) (lf 106114751733905) (lf 106114751733905)) (lf 52232909840411) (lf 3318163)) (node (node (lf 729109) (lf 98962758123572) (lf 729109) (lf 729109)) (node (lf 35738356244535) (lf 7231916391796985692180) (lf 35738356244535) (lf 35738356244535)) (lf 131407143297191) (lf 819754097288069172)) (node (node (lf 29140078370853) (lf 14362001466) (lf 29140078370853) (lf 29140078370853)) (lf 5973254153) (lf 62129856913457) (lf 6641602571436743295004))) (node (node (node (lf 13221568645) (lf 8486367057400671240232) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 16643981412) (lf 97318390243469) (lf 97318390243469)) (lf 103367511405016791359471638) (lf 3391773)) (node (node (lf 11879456905) (lf 1080958476085919788) (lf 11879456905) (lf 11879456905)) (node (lf 16376045732) (lf 8191327221019652587528) (lf 16376045732) (lf 16376045732)) (lf 14967029966) (lf 3408241)) (node (node (lf 10478020867438799962124) (lf 12214288438) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115624206496) (lf 7969741119849947774998) (lf 106115624206496) (lf 106115624206496)) (lf 7584161893) (lf 963870384875814966)) (node (node (lf 810742502202318980) (lf 963875880085143616) (lf 810742502202318980) (lf 810742502202318980)) (lf 182524098150412) (lf 974947) (lf 9150395794262824747036))) (node (node (node (lf 335881) (lf 11275026472) (lf 335881) (lf 335881)) (node (lf 4228243495) (lf 5903588682303826657288) (lf 4228243495) (lf 4228243495)) (lf 9076770979996205891734) (lf 3244337)) (node (node (lf 5704687637) (lf 7527136372163099492404) (lf 5704687637) (lf 5704687637)) (node (lf 4362526773) (lf 8559955859918876213260) (lf 4362526773) (lf 4362526773)) (lf 1892579) (lf 3416479)) (node (node (lf 6375596059) (lf 954863183272247350) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 7231871362397781671968) (lf 15235375299) (lf 15235375299)) (lf 136355549880488) (lf 1117004866834595916)) (node (node (lf 8486322024707362447494) (lf 1117004865827717196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1958095) (lf 958565) (lf 8265096193911231774748))) (node (node (node (lf 80999653353768227677749252) (lf 7896017206044386557996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 8191029983444245594120) (lf 62126769446957) (lf 62126769446957)) (lf 8120901717) (lf 3408201)) (node (node (lf 5838921751) (lf 112162266251316) (lf 5838921751) (lf 5838921751)) (node (lf 991273) (lf 5903633724897170210836) (lf 991273) (lf 991273)) (lf 61029808136231) (lf 92368037167144)) (node (node (lf 105563922071696) (lf 126456051843126) (lf 105563922071696) (lf 105563922071696)) (node (lf 118211393151171) (lf 7969885243834116915238) (lf 118211393151171) (lf 118211393151171)) (lf 16175177933) (lf 126452897726564)) (node (node (lf 3288670217) (lf 14227898452) (lf 3288670217) (lf 3288670217)) (lf 131956429406352) (lf 16577781943) (lf 7822194198753371848744)))) (node (node (node (node (lf 1335435) (lf 819747497869492264) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 16643981402) (lf 1400875) (lf 1400875)) (lf 119311307415701) (lf 3195149)) (node (node (lf 1695879) (lf 7527136367765052981292) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320616) (lf 7231916385199915925512) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14832804045) (lf 3514795)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 8560181044298291658772) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 8781695141208057757862) (lf 954862086377865268)) (node (node (lf 88255274378863047984037892) (lf 1117015860944044090) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12101532535097922191368) (lf 132507192107241) (lf 774704904525938716))) (node (node (node (lf 11074183301) (lf 7822338313941447966760) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 666609718516678668) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 122610110881943) (lf 3162407)) (node (node (lf 1450129) (lf 7896026217641687826484) (lf 1450129) (lf 1450129)) (node (lf 4228309031) (lf 5682263784414951669772) (lf 4228309031) (lf 4228309031)) (lf 193520556818464) (lf 3506545)) (node (node (lf 121506572181645) (lf 864791190724673590) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 8191210135125922136086) (lf 1597507) (lf 1597507)) (lf 8121098345) (lf 100064887078966)) (node (node (lf 88859811084653856798556166) (lf 105559827890240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15906480269) (lf 811091) (lf 7896026204447548293148))) (node (node (node (lf 92368171745412) (lf 1080956277062664232) (lf 92368171745412) (lf 92368171745412)) (node (lf 11879702695) (lf 5903624711100845686792) (lf 11879702695) (lf 11879702695)) (lf 5973401685) (lf 3473717)) (node (node (lf 117110136283283) (lf 8265006135112823734324) (lf 117110136283283) (lf 117110136283283)) (node (lf 532535) (lf 6051225687487578062860) (lf 532535) (lf 532535)) (lf 1859747) (lf 3539325)) (node (node (lf 1318945) (lf 963870382527004726) (lf 1318945) (lf 1318945)) (node (lf 6778626117) (lf 8781532972581023940640) (lf 6778626117) (lf 6778626117)) (lf 16040878283) (lf 1117009265149542484)) (node (node (lf 2751782949) (lf 13691027532) (lf 2751782949) (lf 2751782949)) (lf 16040714439) (lf 2007253) (lf 116558702215196))) (node (node (node (lf 112711552966797) (lf 9150395803058917769260) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494649641645491159056) (lf 7231844327605877866504) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 794713) (lf 3244363)) (node (node (lf 117657878806662) (lf 954862083760619572) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 7231817312605183361044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 128108608643271) (lf 1035920282332479528)) (node (node (lf 123158188531856) (lf 918839882200645690) (lf 123158188531856) (lf 123158188531856)) (node (lf 963883583311200390) (lf 8560145027595900534826) (lf 963883583311200390) (lf 963883583311200390)) (lf 13503521126143398363182) (lf 1117019160754192486)) (node (node (lf 89464347790445215167578120) (lf 136353669906516) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6107619411) (lf 13872496543863466164312) (lf 94569274638376))))) (node (node (node (node (node (lf 286739) (lf 7896017203845363302440) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 14362116182) (lf 128104984289447) (lf 128104984289447)) (lf 14430134419) (lf 136905574121688)) (node (node (lf 385041) (lf 8486322023603420708908) (lf 385041) (lf 385041)) (node (lf 132504104607919) (lf 6125057697579801018376) (lf 132504104607919) (lf 132504104607919)) (lf 136904298930391) (lf 3424597)) (node (node (lf 2214780937) (lf 963869282344288308) (lf 2214780937) (lf 2214780937)) (node (lf 4362575925) (lf 7305631310497920057364) (lf 4362575925) (lf 4362575925)) (lf 135805324288199) (lf 810742499986800684)) (node (node (lf 11208532131) (lf 1116998268757737530) (lf 11208532131) (lf 11208532131)) (node (lf 5973270597) (lf 8560262124484747264048) (lf 5973270597) (lf 5973270597)) (lf 16175194319) (lf 6641584557038233780252))) (node (node (node (lf 7158066364012550996100) (lf 864783491727310888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 131956428636256) (lf 783720904639398026) (lf 783720904639398026)) (lf 9003002017000365523092) (lf 3293455)) (node (node (lf 2214731785) (lf 105564659515436) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 7969876220142187741192) (lf 3959857203) (lf 3959857203)) (lf 12913153249393756454942) (lf 3506533)) (node (node (lf 10403070090) (lf 9150620987438333214772) (lf 10403070090) (lf 10403070090)) (node (lf 12819284142) (lf 6125039690877872898070) (lf 12819284142) (lf 12819284142)) (lf 62129454243941) (lf 1116991672963498036)) (node (node (lf 95119098552453) (lf 7822338327135587500096) (lf 95119098552453) (lf 95119098552453)) (lf 12175256455500821782538) (lf 16175177961) (lf 7527082315773431414812))) (node (node (node (lf 319495) (lf 8855392010868080934952) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 972858891627593748) (lf 3288719403) (lf 3288719403)) (lf 118211661586583) (lf 3326247)) (node (node (lf 14161191059) (lf 963869282075623476) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 6493920523659648335884) (lf 135802505322663) (lf 135802505322663)) (lf 15101305049) (lf 3424633)) (node (node (lf 990879889489035404) (lf 7822338321638029361206) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 8191327228716233981974) (lf 13624713411) (lf 13624713411)) (lf 132506789404841) (lf 12214951990)) (node (node (lf 127005338443943) (lf 12885721152) (lf 127005338443943) (lf 127005338443943)) (lf 7449731147) (lf 2007267) (lf 864776894657544220))) (node (node (node (lf 352267) (lf 126455112319016) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 8191020976244990836744) (lf 16040452267) (lf 16040452267)) (lf 6510288983) (lf 3350935)) (node (node (lf 810733704834072708) (lf 7822338320538517733428) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532533) (lf 6051252709085342334988) (lf 532533) (lf 532533)) (lf 107598678058756990325784612) (lf 10470121500)) (node (node (lf 53328528777233) (lf 12214550582) (lf 53328528777233) (lf 53328528777233)) (node (lf 116561924366530) (lf 7231916400593078714404) (lf 116561924366530) (lf 116561924366530)) (lf 130857723248810) (lf 136348502523994)) (node (node (lf 2751782921) (lf 8486466160781729382484) (lf 2751782921) (lf 2751782921)) (lf 16175079629) (lf 8121147447) (lf 10469802012)))) (node (node (node (node (lf 1204357) (lf 8855247895680004816936) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 131955757547606) (lf 128104447385737) (lf 128104447385737)) (lf 12544308436063486623812) (lf 208915397509180)) (node (node (lf 1187979) (lf 918828887084318764) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 6494001586253917896712) (lf 106114751766673) (lf 106114751766673)) (lf 136354006221012) (lf 3408215)) (node (node (lf 729111) (lf 8855401024664405458996) (lf 729111) (lf 729111)) (node (lf 4094074909) (lf 6493992585651732906004) (lf 4094074909) (lf 4094074909)) (lf 127008828350631) (lf 94567060504620)) (node (node (lf 15235080355) (lf 13690830906) (lf 15235080355) (lf 15235080355)) (node (lf 5973270537) (lf 8560262135479863541828) (lf 5973270537) (lf 5973270537)) (lf 16040911023) (lf 756690506016423964))) (node (node (node (lf 9463472261) (lf 864783493472190504) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 15435874404) (lf 24741897609229) (lf 24741897609229)) (lf 48934106488855) (lf 3293463)) (node (node (lf 11879456909) (lf 1116987273641672748) (lf 11879456909) (lf 11879456909)) (node (lf 4094074901) (lf 8560181037701221892104) (lf 4094074901) (lf 4094074901)) (lf 15034212566) (lf 3285391)) (node (node (lf 15944730714125) (lf 136351522422836) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 7969714098252183502870) (lf 35738356162593) (lf 35738356162593)) (lf 8121032807) (lf 918834388870463542)) (node (node (lf 774711505958748292) (lf 8855392024062220468288) (lf 774711505958748292) (lf 774711505958748292)) (lf 13893198019) (lf 1085498367919587504) (lf 8264952078723155656732))) (node (node (node (lf 1368199) (lf 963862685945610280) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 5460866824533992112136) (lf 3154468903) (lf 3154468903)) (lf 9076798002144061571270) (lf 3326251)) (node (node (lf 1220629) (lf 1080962874132086836) (lf 1220629) (lf 1220629)) (node (lf 135252682399910) (lf 7453151215494289850380) (lf 135252682399910) (lf 135252682399910)) (lf 1013431976714764448) (lf 3219847)) (node (node (lf 6375612447) (lf 9150503894947532996662) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 7231844337501482516506) (lf 14161600707) (lf 14161600707)) (lf 131957033582760) (lf 1116998270033264704)) (node (node (lf 6715398561535624495238) (lf 136352327729216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1695947) (lf 1859795) (lf 10469457948))) (node (node (node (lf 1400971) (lf 7084360466799689891884) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 7231799291609604079624) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510288981) (lf 3260743)) (node (node (lf 954862087519248516) (lf 8486421107193269551156) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 991285) (lf 8560145011103226118156) (lf 991285) (lf 991285)) (lf 61029942616135) (lf 864783496492089384)) (node (node (lf 123705863938193) (lf 1116992771199893558) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 7969849215037097885734) (lf 1630279) (lf 1630279)) (lf 1974509) (lf 1117015862219309152)) (node (node (lf 26940786647049) (lf 123159530176596) (lf 26940786647049) (lf 26940786647049)) (lf 131956429406412) (lf 16712130775) (lf 6641602578033813061672)))) (node (node (node (node (lf 1335431) (lf 7084369471799921393704) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 1117019159478976602) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12544308436063486509076) (lf 3416479)) (node (node (lf 1433739) (lf 1035922479140782124) (lf 1433739) (lf 1433739)) (node (lf 132504104607913) (lf 8191102041038283653128) (lf 132504104607913) (lf 132504104607913)) (lf 15101305045) (lf 3408225)) (node (node (lf 270345) (lf 1116991671688183860) (lf 270345) (lf 270345)) (node (lf 96111964126363120197550110) (lf 7305793440084505690132) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 135805189808295) (lf 819754097556504628)) (node (node (lf 55528357437477) (lf 6711623738) (lf 55528357437477) (lf 55528357437477)) (lf 7046995977) (lf 202317723713640) (lf 774704901707366428))) (node (node (node (lf 10000375941) (lf 8855301938875533361192) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 9150666050922397696102) (lf 130304007577765) (lf 130304007577765)) (lf 119311441748167) (lf 3440925)) (node (node (lf 1187977) (lf 9150620983040286703660) (lf 1187977) (lf 1187977)) (node (lf 16376045716) (lf 8560262102494514708488) (lf 16376045716) (lf 16376045716)) (lf 1843297) (lf 3441009)) (node (node (lf 10478020865789331144716) (lf 7527136373262611120182) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953567408) (lf 8191102048734865047574) (lf 12953567408) (lf 12953567408)) (lf 62129454227497) (lf 100064886997046)) (node (node (lf 1368103) (lf 8486466149786613104704) (lf 1368103) (lf 1368103)) (lf 13758980293) (lf 974931) (lf 98966515908636))) (node (node (node (lf 756683911430455428) (lf 8486511172588747358248) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468967) (lf 7969624018563054534664) (lf 7449468967) (lf 7449468967)) (lf 9076798002144061472918) (lf 3260721)) (node (node (lf 46732801187861) (lf 7822284277342989189172) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421737) (lf 8781316788803793485836) (lf 3691421737) (lf 3691421737)) (lf 15504007363) (lf 3441021)) (node (node (lf 4228112407) (lf 8855392018564662329398) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 7969786161343779700768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040960227) (lf 1117004867103031372)) (node (node (lf 8486322024707295297670) (lf 1035940071327170636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893198023) (lf 958549) (lf 954848889621086236))) (node (node (node (lf 95118293082253) (lf 810742497637990444) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 8559964864919107715080) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 729173) (lf 3424585)) (node (node (lf 84023517546408279781031942) (lf 7896161325630509187124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638710399019) (lf 7969669061156398088212) (lf 34638710399019) (lf 34638710399019)) (lf 108203214782563847118798918) (lf 1008898684568207400)) (node (node (lf 123156108116112) (lf 9150666024534118629430) (lf 123156108116112) (lf 123156108116112)) (node (lf 127007486173379) (lf 8191246172719034187814) (lf 127007486173379) (lf 127007486173379)) (lf 16175177901) (lf 136348502524004)) (node (node (lf 7046832169) (lf 9150621005030519259220) (lf 7046832169) (lf 7046832169)) (lf 131956429389968) (lf 16577650871) (lf 774711501595705384)))) (node (node (node (node (lf 1597579) (lf 8486322021404397453352) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 15033204832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 121510330671253) (lf 3162383)) (node (node (lf 1695919) (lf 7822284272944942678060) (lf 1695919) (lf 1695919)) (node (lf 8855234388183685070992) (lf 7969786148149640167432) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832803997) (lf 3375461)) (node (node (lf 50031738740763) (lf 1035926877187637300) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372719) (lf 8191327227616722354196) (lf 106115691372719) (lf 106115691372719)) (lf 9076843046387410583718) (lf 963869285364187188)) (node (node (lf 95119098552483) (lf 819258) (lf 95119098552483) (lf 95119098552483)) (lf 1477237858288320520) (lf 16175194349) (lf 8855211860285916020764))) (node (node (node (lf 13221666949) (lf 918826689671823400) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 1103463281961631756) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 135804250415303) (lf 3211559)) (node (node (lf 1204243) (lf 8486322028001467220020) (lf 1204243) (lf 1204243)) (node (lf 4228309015) (lf 5903624713299868942348) (lf 4228309015) (lf 4228309015)) (lf 193520556769312) (lf 3359091)) (node (node (lf 720662262378037388) (lf 8486367065097252634678) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 7969876227838769135638) (lf 4765294659) (lf 4765294659)) (lf 7584161833) (lf 1080963975456096310)) (node (node (lf 88859811120685952419553286) (lf 12885639232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 8707854107422429315212) (lf 811059) (lf 819740900799725596))) (node (node (node (lf 92368641532038) (lf 1116985074618499112) (lf 92368641532038) (lf 92368641532038)) (node (lf 12819243183) (lf 6051198663690790535176) (lf 12819243183) (lf 12819243183)) (lf 66526426882133) (lf 3359035)) (node (node (lf 99516339626117) (lf 864790091213045812) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705079) (lf 6125012663782550487052) (lf 8120705079) (lf 8120705079)) (lf 55531981545509) (lf 3383707)) (node (node (lf 6509830175) (lf 8855401025763917086774) (lf 6509830175) (lf 6509830175)) (node (lf 6778691653) (lf 8191327234213792120864) (lf 6778691653) (lf 6778691653)) (lf 16040878251) (lf 1117010364392734806)) (node (node (lf 22542605918217) (lf 9150621000632472748108) (lf 22542605918217) (lf 22542605918217)) (lf 16040845519) (lf 2007221) (lf 8265105201110486532124))) (node (node (node (lf 7526974222789667537028) (lf 98967589650476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 7305631303900850290696) (lf 106114751783085) (lf 106114751783085)) (lf 8120967257) (lf 3342667)) (node (node (lf 963870385950048390) (lf 8486457135990288580660) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575931) (lf 7305604288900155785236) (lf 4362575931) (lf 4362575931)) (lf 128108608643239) (lf 1116985075625295912)) (node (node (lf 1335331) (lf 954868679756480570) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 8560262121186212380714) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1648379043718479918) (lf 15435874315)) (node (node (lf 97318121824421) (lf 1117010363385856086) (lf 97318121824421) (lf 97318121824421)) (lf 14430150867) (lf 136905775456473) (lf 6715425583125804515368))))))
set_option maxRecDepth 524288 in
private def p21065 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87e033821e8d93092c62844ab879a12aa35fc04918711aee1e28c268d6712845f346b1807a2f92351c05118d51a761278c2889cf175427344e98baa13a20ddc04703750886033822082430194090412380ca048a1d2c06907490dce02483728383011c0e041bd808e06f20dfc047037d03de02280f6874f01a41d342b38bb20aca209c5d70825105e2eb8416882b175c20a44118bae1042111c06704450ea603483a885f7182c17d42fd8c160bf2207c5d7081d13ae2ea84ea89c7175427144e58baa139233bc6c90ced192636486488cd31b2435146358daa18d230fc6cd0c3d18e633486388d371a7434d46918d3a1a42345c69d0d1519e634e86788d031aec34046a58d761a92357c6df0d7d1aa636f86a88ccf199c35946ab8cce1aaa34ac6950d611a4e35786928c771b3c31d460f8dba183a36cc6db0c1d1b0636c860e8b871b042e146bf8d7e170a18bc2f902a6094418b4c61808e3182621c3d11885305e0278c168c0717bc30143f780de0fda5d3c051174d2ece05b8bb2978302ec5e043b180e20ec2040c06b0101073e02781ce83af013c0eb41d3809e074a0e8c04f03a1075602781d4844f01bc1134ba380de2e8a211c5dd08450dfe028837e82030134080405f8096017a03fc06b00fd020e035808281ff013407f40fd809a03f2214c5dd085110962ee84248843177421044278bba109a15cc5df057118062ed86008c0b176c302438180a20e021c1c05107050df6028837c979f0d345e74c75806a2f1a5ccc04f173131ce1368c3e8c97192c1104c5389b6009a329c5710c2503ee02680fa8c9b194c3264c0f802a008c1bf46c3899a0fd21c2c0510709199634a86648c830954023815318a61904607431d84aa054c17c8c0f063a190632086c30cc119fe333867e80b700cc02d4c71840a02e4027805e98df061c0d746218c42088a636c0351755315e0238c568c4b00cc5d5408d8c4a0232635c0bd18d30f440504c67817a3052632c5ad0a9d018601a821100c1318e26184549887013c62146598cb20232630c24f181d317e05e8c5a98bb0dc450c467b8d9e19ea62dc06f04b6028262cc0b90141315e15e81c085270a4c0504663809e09740504319811a1894357866306560c62254c4b7095118a6314808c8c3f187c04641b5836a06f262ac5ad0545314e17c831698a30cbc13e46598cb206fa627c6af0cc531362d6829e9897097c19346738cce19ca10fc2f9043d2f860278be09893097c1914c4780ce087a622cbff018a051a621c5090705305e12e81ce980b013460b461b8c361a2a5f0c25d18091b1e36486c68c4f189c04646858daa1a12325c64b17c209da620c02f015a016261fc3d5014130f61ef84b0976300c45d84c3b818a2ffa310c08d0c42193202ec03300b930e60c284f5038130de3618640983f01140468c1f01ed197e36f865e986b02ec266817c84f71934329827a98672f4c27246d78dae183a614c067008e061461482210c7e30c6367864c8cb319643204c2f82e20cea616c047185130ae1ae8bd48c47188c046466d8d8619b2322c6450d2a19c2614c1850379309e1a1843106e530960198bc6984700c45e34bbb80662ec230ec033177501d603a82770c3a194e3678652984301c41e780a08c571b0c3154c1f8c56196636186228c2b185432c46318d5e18c260ec33104ed015e02580568c431b3c3104c1b84be0ccc191412580da049260cc321064e097c19d4c17818603ea316c62d0d5e190a606c0ab181930561e980a0982718543224c1184d20b4a0dac645011a185431341ad835a00440da412780da049a607c1850375049e0648126981b09dc04686510d9a187a605c20d067530260498326980f013c1348c05830e073a601c04f04d2061c0e846b98b32186630c86b8980300d45d84bff80da049a365c26d0645180e2ee84850c05063e0c785d080f3128403c461b8c361b2a5fec5dd0c252fee08e813297e317f42e986170d890ade2ef82b68da31b4430746d397ea12e2219c5e906e210ca25ec60f097a2fc43694bf98be22fba5fbc4bb17eb1a5c30bc6170da6183a5f9cbd1004d2fc636a869697df176c30146378c6e1a1e364868697db176c2a285ed0c012fae341868d8dbe1a3232dc6c90cb50a1e14d8287014101e60b6807902850fde132822687df0fbc04a83f697d3175c22e83f9081d1116224844501990176025820f00b92f9e24c8176856b177c15a4be581ce00840d84be384f618f631e8be18d9a19425efc09502ed2f7633786af0c592f6e1bf8bd989fa141c2e84bd7813202740134bd58baa13ac5e9c60f0d461b2436b4bd1831617425e7c05107ae0df25e6c3df01412f2e2e585cf08a52f260598176978f02cc02cc04b00b12f1606180e8978715e430946078bb6181a5e0c4c5177f0f4c1fa4bbd8aaa153c2f6860280b7012c05a820b00b52eee025820f00b5115e130859088a3115c2e684509773132c3094bb788a611442f98bb4975301c41a38ba8976b0f44028834506fd2ece1e883f49763012c05b805a975f13145d6c3d309612eae02580b700b12ea61db83cf07612e9e1e8837c974b12843094ba3831a089a5d0c6c50d431b543504b9f8932184a28cc5cf0b9a147c28c826b039d2e762008403004d2e6e13a859a9733063413181d6972f118c5ca45fd8ba617f25cac3710735) (ReplayFast.packedGroup 6 0x332a3ebcb5301a203543eb4b538f62034c47e472196a61be40ca872096a7066c0cb86e8967b013c0e8801d01412ce62f185fc964b0ffc591c5f70ba12bce1ae853909c52b86237853515b30d7c67a47738b7a102c274476d86221a023b2c143028200dc040468180e60ed6360868107691d5e2fb844e8e8f045c08d84be8dcf15e403e823e8dc301c40378c948c73153c300436d80d601bc14481a50475040e3a687470c72040c6a886e706da354469e876d023a1b8439f8bee8dc3006c006848901d21334370473f8132025c038806f0b9617b46ac473981a6352a081c6391aa21d1c08187130dca1ce424c857117fa357239ccd3d012e01ac036875700e61ce43b4473d85b21c9a39cc11d15b20afc1938ae08c73040c31c87828e6f065c27546fb8b5a0cea370c06d00d634fc6a482c10df62bca31cc7370c2218e43708601012e01c403785690e72168c6ab47398132025c038806f192d1cde31c86e10c02176c3098d3b012e16a46ab46e18bde1d9231cc6e10e8e10ac1b68d3d0132025c19384b30c710db604b801d03ae0db4397c5ed0c0118e6037806d0c721cbc17c80f516711cbe59e82c116e11b863b684a50ee518e659282c116a5183e2d083f486db025c00e81cf0a92075a09bc29f067504d667c8d4e8267121c67b41039a7a1c2c0998b2305c61b8439c836d0e6e0c0c2e9860b00d601b408e860f0c721c5c397807315b204dc08181348e2f12646ae436d892e177417787170c260db4181860b0ade15c439e873f0e5e14cc6154d5d80e201ac00f800d0ae235526adc36109c534fe56c82c115bd2c8e6a882e30e711cce345840e82671c2c09982e3096e0c0c2e9860b0dc22c8c69f87330db21a2c34d806b00da12fc0ae813f019e353c39b4b2380d601b424f814501c60bbc38b41338e160c0c2e9860b1a7a0b8c30786390e6e047409484b7011e01b40bb8165026604145914d598ad615b42b785909aaf0c9c19b470b85c61c2a6aac36b077d1976352865c9aa701ac03782911a8d3546035806d1aa133ae24b848319d516061e385810d2a189a391cb01025a2b0237dc13116451bae375819503361bea375c6eb032e1c8a6a8c49b02e2050a6a7c4731a9b0fec2084d4b87f2118420844fb89f617426a4c06b00da2d3457d813115bd186636086190b2d351e2bb823e8d731ae43604d458d821a9427147538e8e0c543a94d438a7234da6a0c05b067534fe39984710e7134f600d80fa8c37186c2084d3b8132023c1fa4ce599ca1b5a69cccf9081d34de2e985fd0d8a34d635086170b721392699c263031a0742698c1ff18dd34be12e818703fe074241ec84506ba20f2696c4c3096534ae1e3834309ea0dca694c25502b6188a693c3dd0705349612d82310312089a5b6c0231a322e740744aa19a4a2a840f38b6c9a4b07dc0f081f51531334624d848307fe3342086cad1021a2aea691c03d01d9348628a81d69a3f01bc13280a09a3b15c42b34d1b8082009a68cc4d71a2f17d42e84d15848e09dc3268c469a27091c0c1822b0441344604f80951a1f0744008805699ff0f5c67f42a5815e020214ec2a501260a72686cc990675342e18388d29a13234c186889a966b0afc59a4d0789a61392682c6a90d3d340e24b861281df125c21040eb81de003c07546358c6a1a5a680c56f0c2533fe1a6837e86db064c15a436786ce004c1b64cfd8d8218642cd4cfb8162020267cc68b0db133de2f78bee99eb1a1435084e30b7a103a679c5f708b133c62fb82d099df0a5c2d74ced87fe1092675c3ff084533a62ef861299cf05c419c4ce58d0e1042671c2970675338631c860e99bf069415a429381c2109a140c281052533762e2861299b705bc0504cd988da17f266bc291067518ce32f863299ab038c15c4cd385120cda668c0e30845333e02386710cda304c31180030379187e03483c70c3d05ee05d817a982b02ec60a4bdd808a10c435d8bdd01ed333626a85649997126c0a3407f805e01fa664c0c901f5331e2bc83be998b08346264c8d84be323414f4061816a0182661c22b030609ea660c29f013e0fca65fc4a1196d314e26e8c528a17142c28885d0997b12745fe4cbb893e184a65cc351069e174265bc3bb0c251886033825105f2188265ac0b50d9932ce1e8837e984f08e46134cb187ba0dfa62ac0bd18a932be1ed8384995b04ec3094cab8ae215aa654c5930af9329e13085a3053d32960ec805699470af46304ca1809a02822d5c5ab0c2505ee262817a993f16b41fa4c9d893a184a64dc5770481326612f8c66992f164464ac4d50ad5324e05a80589923161c0504c8f885603f2646c5750c25322e276837e991303f4011837c990f0d241b54c8581f6003c02c4c8385921742640c24909e216542be4bcd84da2f3263fc56f0ad50bee15382fa98fb12742114c7b88920df263cc3d107e131de2d3861298d70d1421d837c98a300941b44c3997a206ba614c5db0c252f8e12484f10b2a2f8c0de4c27877a02025f3c26d17cb0f74050427b848e09ec110469180420adc0d945c38d22170a5edc573047d01d6033822b030601d236fc03300ad0d2e05d817686930d2c1a485d08dbb02ec1f846db8066016236acc3718c1192e2fb82ce80eb091c325406380c601d20dac0470369196602386588d9f01445ed46cd8062016218ec0470639)) (q (ReplayFast.packedGroup 6 0xd7c57080551c5d36b629a8ae11b592f960288be49c5f19d41d04e2d8d4e19e41d04e2b935a0bc44224e2986920da2713cdb309d53896067845b0821388e229845507b612c235cc4050ba109d613a86b89c43033c15b46bd8d361af201dc03b0289387e0c3851e9c3b16dc69c4d6188fe27ba6afcd5f08de11fc6b089e89abf357c23a8e1c9abf357c4f24e1d88ba280a70dc5e70bc625d270cc04b009e086270bc0e3056d385648c84a51221384e40183090fdd242623f846d12113846057829e9c1f0b6417588169c1b05f40a14e0b85ce0bbc16c89429c130d5c0134e0785b61d12702c2d90e81380e292872e9bcb11f46f24e0187ba0df26ffc19b061a2f526fec575185116fe32d85bf056537ee18688b89bf317d426c85d09b730bbc6dc41cb8b9e17340e54d8f9b1e23923cec30f061a1e726fbcba10bf9072e0e585229beb0b644a74df38be617426f8c19b11551cce39986a693ff0fec1fc89fe9bdf11bc1af840e94970d7c5254ded85e623926f5c36119e9375e0e48dd69ba7374c35347fd83321ff26f4c5f1059d379e14b83369bcb05ac5c64de38bea0b4a69cc5d71a71352e2eb8d4b0db117062e082b29a971a2c6a54de18be237726efc0d3082d376e2fa8dda992b0d4c64a4ddd8a9618026edc5450c013766188887e9baf17d41674dd5819e374e34584168eaf124c3ab4cf999f2105a6e8c3f919c91f7e22f87de9b9f1504297885a9b9b17942f389629b970b8c4614293893a0d941494dc982e22d4a6e3c3011311371600981b09b870b9c4e74dc18512090a6dfc405004d36f620b840f05621dca6ddc023002603b26dcc2f311bd36de180830f0f9d36d620a8db38d161a9a6d8c5cf0b96113a2e0c5c1082136be05d83f49b5b1ad42cb4dab86be13aa6d4c0bd05450b9617282d51049369e30086070bde122a6d2c4070ba1368e06182d29b43101c07c8cf29b3f01041b54d9d8bfa17944884d9b86be2fa26ccc37d0a45365e3db830b11c91f26180830f0f9105a60b48b8c919f1ecc18288ce9b2b0c3c18387d09b271b142fe4d9185220cda3f5c5350fd5363e16f88c296a7126c5a9462182a61882348c0c30d21018e05280629a53011c6944c1d815630725eec15917b92f8e0f28be297f702dc3664b51860a2fea576caed16a1048e0aa8122964b17745924c5984be3162662c0bd1989087e128821e8d9302ac36444ab82b612aa35fc2530d7d1aee02486ba9b1b149c6834d2184d63482613c0b1184d2bde27f8af68dfb121437e4d8b8c161d325d1c263174536262a3837e9b0f099c0504c6b87b631aa6a5c0d51a9536162a4872e9b070d742714d8184ba07526bfc18703a52f860ff8be09afb06040ee81ba985706146154d7b892e108a6bcc5e90bca28e252cc11514b135de29a852d0a7a28b26bac53f0a7a217a6b9c9f706c2277a6b8c18104aa06ea03fc0ad00fd06260c481ae9adf01544364d6d89b2009a6b5c503196135a612a82bd0cb1359e059805e9acb15c426d83ad0ac90d56038804d0596063c2e88355004d358e0c381d695ef172c2e385cf040e063c12e81d094cb29940858af69ac311842338d5f88da27b26aec03500b134fe05a8d5c993f13d469f4c2d893a109a5fac3fb081d2e4e34b84be95cb06045724b8d97ea12fa263c4c70c252e2e2498491093a0ffc2134b3f8b4e1552552c38b167d0e361c6839315492d465a88b8b07322e325a8c395072e2e4a576c38b07220e3c5c74aaf830a06d252ac24f18590eee04e8091077629541f94387955e0e1c5544ae583b6355a53cc5cf0b96115252ec5df174914862d485548a3b14842e5851c82972afc0a58aba94b7296c5a8812f15d9296e098812b15c9295600c800b0aea0da2529ca5314ba293c0968a5a94a7294c52a812f14f1294e098812b14a52dde0cd84ea96d70ac42734b5d89a6138a5a2c04d00962d1259bc01900160daa556c5ef0c012a5e06a84168e1f17c437b46fd8bde014402683ff08a91bce028804d00962ad453a842f1559183e3078051009e01340258b3708a21bcc55a8a75152e2ab4160842f17f21cd2379c60f17de183c59b804d00a2114404e80910bda17c43038b5d0de6152c1fa46f38de61bb437e83710e1d2d7604e8091009e079c0fa8c9f16d52cde04e8cf7096529ae0878a6a8c1f2cdc3074b458c5a2d140888b5b821229625a2c04d0c5a012c57aca6b020a2972316c1170226042c57a40f7838218b407b4b37813a12c2307c60f0bb6027404883f1193a1c8604e809107ea1bbe2ba83f08c1f176c24585ef0c02183c048809d07ea0fc43598c768c1f122c2f78601009a014422c804f0b9e1c8404e80910c1e0fd42d685230a960cec37781e7009a012c53a810915051c86027804d00962a5c0858b368e1f0144027804d168a0b045bb47078be218020cac7210e0e06540cc870e96ab0a440d7473b8e760b6417086e88e771bb417587148def013c02682d28ddf0064005836b00a2013c37b86f10df21bf4377835f02d62d745aa84f516b51cc6398835f0e75170e02785c303ea07c45b145c3809e012c54781ed150d10ce2f485c30865183e04e80910c1d3576108805e9aaf09240da4d49830234fe12b81bc82a32f5c1bf4123892a048a060c151018203da64ac3550ba130ae12781c097fb055c07b4b718bbe2f0a5a9c1431876) (q (ReplayFast.packedGroup 6 0x1d3c0be8e0d05fe04fc24f80cf0eba175c09a4b4b80d601bc5ed422f845e08b4587477d8ae61b823bcc57917490db61b681028e871de43a185251e3a1df2580c1c904312bfe035806f1a8d2b9e2f886048e471c8c57c412f95ce2d2c0978b00956313cc5584ae9825e2ba252dca5b15fd3c7e56084e11595356604c809700e201bc6ac4e0387fe120c22a47439c061e0a39ec73d0e851de678f852b0ef13c7e2928f1d8e7e180253fc10914fd2bde6998af70acd3c6e2918bcf0ac93c665708b929e2f06dc1094ba19742139a78ac1c90a993c4e291854c99430f746504f119aa6040a787cba11b193c3629185509e1705c42674d4589a63512784c7db01aa1ed22e4c5c50b92013402884549e0f03544934f058b163aaa781c49d1d8d0a2e145824280ef01dc1214cbb8bba32ea780c43b179d3bfe2ee82d31d0e2c9407e4efd8baa2f4a67accf51b2531460088c509df739f40134ef98c22050a056c611047d00be01780ac9def33ac24b8483007e108274cc4d51d313bd624f84269de716146664eef857a3bba778c06f04ce3aaa56fc13102562b7a504ca0908c227da777c255037d3bb61e88382969f072410a4b038a96181a575c0bb099d2b8e571812f02562baa571cae302622d3a57fcaff15992bee57d8ac295ff2c1c0968afe95f72bec0968b029dd73bac42f853510d13bae29f853b14613ba63bc871303361c9a773c109022e04645394ee58bba340a770c01f06d10bf60078ee085530aa417e4b5b822205743168b5a9a2b060c1158d149dc72b1c560807515893b8601183689dbf02dc02f4edd8ae639e20c6c18d04c6073a76dc0c901f900c601880ec9db30f5c1a683849daf06b46378ed5807a0ada769c0bd040a015a002c005001206d23f1c7e3138205943e847e382d6058c3f144b9879a12e2768c3cd0b053b3e62082129d9b15dc11e4ecb818603fa25dc4a50975147e26b83790a3d3b262ea8d370b6a16cc6194d198bbe3462763c57118513b1626a851a8b0f0f3c2c385649d87182c0b2830517193b0660a83d1089d3afe03782630141064611381910ac93276027804b0016005c14b81b304252d1e14681b28ed71a1433a475f8aea327239ac2d90e691bce3b5860e88cf1dac233860f0921119e3b5860f0ebe1dac04e84b30ee20134379846702162d1a3afc71f05de1d7a75dc2a706020bf2394c72905de3aec3944ebd8666086275dc7810be20b643a24eb981ae105a37bc5f70ded1abe30582a70d5d3ade3058bf08c37186c2fe4eb58aee0a442d74eb38bea1bda6cbc2b7036136566ca8d96890f17bc2434e998ade3a6273ac07d1ce93ac606180fc96db00945b6458180d2160269ac2bd1ae1191627a8d2b0c8a06fa147c5d51a6909fe147827f01413abe0698ce4890f121c3024cd98bca3362756c0bd06753aae05d8c3e8c6f0fec06984110c6e2d42745c2ef05ea2012706c06d00d63832705c06b00e20efa553caed154e3a2c55b43db81f211541ed84529b1f03e41694b818e9e0b9c39340ad815a02025abcb5717020cc45ac42d585aa382c6c74ea98b960b42289c5130ba13a9e0b88cca9d4b17d428f4ea382da0cea750c2971cfe05b46714d23828e050c0628d229d1b3a344e74e9f812202741f84e71880a0d5a35cc5f70d7135e66bc8e70922723ec5fa89129d3b0bd474dc2e3102d266e304860b13353a662c285669b4b17cc6d24e0d811e3832532c0711d31230617082eb118104165328113020a29ca622cc4502853a661a380269cab0bbc72a4e9786060c0443f4e95813e089a749c29104850bee18082fa9d2301340658dbf01fd3a3e13481d087b70f6c1bf4e8d934a0c544bd4e8b87122aaa73fce7f0b5d2626181830913113a264128829062a20ea743c2d301961742742c09306453a0e2b58589044d3a0606c80268887110c21c85d09cff0f541f849ab87a60fc23b5c7710ed612943b1446988d226aa73ec5f71b4937b624f8b9d004e036c2114d619cfa11d46b04dc39cfe37b46e14e7f939e0bbc4724ded85d237b273ec9fd08de28a273dce1b0bf92d5e195832d16ad2a861738812928717e42e8483990720b7417888229073250c170883883ef2a840fd81f703d22a3a73cc49b185139de06385d09ceb128466342e590260b9441d4621830a1882739c077028539c62f18a0a9c0f15cc30949b19c0e1ca24d5c9ab136111a623c84689c9f393c4d949eb88f211b44f549e988ee27a24dcc9f908c228324d5c461137111a623489aa9cdf11dc23589ea93d311ac4f44dcb85de372a736c0fb08a939ae24d86129cd30d141c04e6784321b6c10a4a378a5628da425c3f9109524de17189369ccb2734174892c9cc7394415a4e6185c625021f4c09509690f861f483e10141397e24f84229cbb17cc2e88d6d89ae35b272dc363084d396602083691caf00940d74e5585ea204a729c2d9125d370e6e1892e9ca306840d4802685b7204c16d88249c9f0ba448242d5925e273c16a897a9c9b101468c4e4b85e624e23fec19b0ff9392624286049c8f2704173891c9c8b0b644ab4e438a76015471687369c8319e43534e3f86760ce412f8cc48ffb1ff443f4dfd894237f271ec2030c0138ee01e8c6e9c6f38dc4e34e3985ce23f271bc2e7124938d617389189c1f0b9c7074e3381fa0b4a4dec2e7137925b616c896c9c63) (ReplayFast.packedGroup 6 0x2b1c1258baa8953093456386ab048a00845d98259159212a43554029821600a2128c6ab178e2eac3558023147e09641288ad7158a14542af8e7d03e52f1e3558245003600846908ad7049a1a8c5634bb3839e060e103818315a92eae56484a9858a2aec696810b0951144e28685128dbf12d456946ab802a2b0c127c25715ae0f545d541bb8376093c56146618cc602e4022423184b608c2327c261187d1936001863b8236293a129c211040a14720bfcac502fe08861298220805300a4527462f87922b341e683c515ae2b3c1a68d6a846308c4662461d8b4a0fd22a1c0ab015212a655f8003149d091e126824687272b2c5da8acc85ef2aec0ce82f6867f0bdc55d42bf82322afa13cc3cb079a0f1c5668ad31e022b3a123c59504f9001e02887430142347c122826904be2b145618ac7030a001c0de86470cce320210fc057149d07ce1ee838483071d0c0dd8ac5048a14943518acd030607061c88a4e830708140c1818c8377091c1298ac715ae02f41ea8662833b00a455d4183840a300456a8ed300662b0478f82b903e6202c38382ef10bd03060f88ac0808b045c55f40298006042455f400398ea2b2c00183931599000e01481d900062b5405981f30dbe2b02014c029008a31c456340458166000c56a8743005201140608ad70c9e2b242ca83d11ace0cac01482011582193c564824b00062b543a180b30096028475f81c5158a33241158183157a09e4326821e818309ac65040459576359c014864f1592081456382bf038100a60018ad501662b0c6b381d9008a0cfc5688c7509522b340dd8bc70db62b14009802915823c7c0c28cb11c0213b42208a55157618fc31d819d04562b1c16080c0895331d4565839380060e2456a433f80062b5463a83931595011663a800315aa2b2c022839315a1011656b80451596000c56a8ac309e2359c0ec80b3184a2b0478f8d490712191c56686ab07a213342a183f10bf62e2a022cacb00062b542c9839315a213345d98be680070cfc5668003008a2b2219fc0b3067e2b0c1048d110026015a19fc0b3067e2b5c6b5842f8026016219fcd670c5e2b241088ac7057a0cfc0e08aba867f02cc30e8ac11ace07643178ac91a6a0f4432186931912016400984a8808b10bc56180451acd000e19f8ad70c9e2b0c1ea80028c9f02cc5fe805704122b54330864f15992ff601a8c1f04122ff456a4c1f802209a40e88c1f15aa14242828acd067e2b5a60fc03517fb2b2c3308be787122b32330c04b01661d0c1348c688c5f0f4400140c181822b241998c34818318bc56680c1178e10ac0098ba68c5f34fc3278ad4818334fc56a805b158207cc05a80c100be18bc1028c131ae22b0a315c39706fe0d1456541c183820bde0858a4e8383055c059805900260bdc33081c085ef18ac060842b174d03060608bfd157a02fc5ff41c184960cac18d41bb87ba02cc07bc04b00de361a022c0b30c3a2b040ec8d35186e195431f8c3104222b1c195825503020cfc56b8045158a012c7784045867e02cc30e8ac10a4a28f4520822b188e09e417b86188007012c0598d1f158a18745608d6704222b1c127818103b206dc00181bb0c7e30c468940078e8613cc2788acd17ce2b5a001c2bb01662b0c1608c85157500060ab8045058600043118c1f186e001c0e040018002000c07b4d5780ce06145728d57158207640f186df149d3cb60868a4e9e572aec1628ac89e530e4456a4f2781f62aea688c5091a220dfa6aec04b016a0282696c2c51a37042455d4d0f871e13045684c5f80ce09443114bab8492093c5638c5f158919c61a48d1a885f0cfc56b80b304d614141048d0e867f10bc19f8ac6885f08446b3433f975602cc6ae8acb085e00cc56081db1586082402f41db83b60cfc27a867118263522217c42b085e34b455d442f886210bc792c3d315a534b607e800f175510be215842f08622b446968ad28c9f31d4791457f9a26193c333857e9e470e2456541b5808e18a40da867f00120ea2557c067155d3c860f281db03c62b54560805d149d18f631e81be9d8b0edc565450380a2140c56a87431d8a305278ec10b15753b162c58bc09be728fc3094dc7820203ec21e800f15a20e3c5d58a4e9b13008c07d4c638e861654563825f0d450cfe27a833f07960dca254c42b0892362456983f5079a056c254450198c6116227dc50109f535ce15a82b71a8f00f40744d0b9a8e0bfc6854d479b8e239246ac8d505de0b9c4d448d591aa0bcc4794b2f9392268418a8974938f25c44e38315133d10de21f84370ba1226e453888b062a226a540cd4703a929ae5358a8102162cba535c11b14d5351e6b1821a99c311342e84b2b822e042c5954b659ae628b22e2c5c505a52d6e01a8056848334cc69782408aff094c2bf4169861605a25a3c5851d892a6654c8b6503f62a1a54cc1f103e62a6257ac0d501a61eda340c35d0d011e363c6816b02ca1e2a3c6c83102c61e324cac95b13260c544d94719932a258c18a89ba8c5b18b45ad8af48e1b0ffc6f947098e1a1c64181870895ff2e945a38afe993701c40378c7e88bf0fe422f841097b70fec06984108e1b0c04186870c974b01ac0378c9a968f003400e8b4703611c6e17982ef0e351d0e3bd85390e851d766708b508e5b0bcc396474f81fa0b4209ac74b0ede1824047806b00da)))) (q (q (ReplayFast.packedGroup 6 0x209a004c0490126003c00481d903c6087a004c5430146012404f80c9157a0194014802301122b4c1e68009149e02345668c8b0a862abc56282651ad22b22046c54309ea2b943128ac08013028c02380c9157a019401486230cda189c609808d159a13d464f865900120aec1b9842b02010236024809f0196008c51f86cf19122b54220839915a10226011808d07960224566408d808e150c051804901922af403280cb0052008c3138c13011a2b2405180c9157a0194024809f004631ec56684f51ad1023604f809304ca2b140c28c9f011a2b32051c049013e024c0648abd0196008c00a801b011605540a4815315a62afc5648bcd000631641348ad7149e2b1c56181e3011a2b341c78ad1087a12d2046ca3f000e112456a8bd90709012600d8015011a028409f80ab15ae05a4024408988922e9a024c0c9157a05240468121159a008c64580491586011c0648abd00ca00a400d8015011a028405186270d2a048456680bf159e02ac56b80a701122b240658023147e2abc56285630afa1744631844d15aa141c1c2412181562b5c00d8015011a028405180491586011c0648abd00ca00a427a83cb01762afc0a486270d2a160a05fc089159202fc07c8326817f02fc56680ab15ae0f1c053801b002a023405080a301122b240248ac301922af40148023070a13b409086de817f02ac56b8049158613d409140ab814e006c00a808d0142028c0448ac900922b0c02380c9157a01940658029004628fc0b08acf036a02ac09485d10abe0c9c56282bb01f20614630863f186e30c433d86230446047c05f40ab811202ac56441b5947e032c0448ac902c22b3c276850b02462b320b0c55d01561742091c0a70036005404680a10146022456480491586032455e8029078604845698123029204fe05d8abe8247019432c82bb1b8d048603281550cb20aec19340bf89aa0ea40f983431599029e00d808d00922b0c7908ac71aba029a055c2c9064d029e0f38a4e811b02340448ac90092032409080ab149e02a40538ac7157e0ccc61a864d15a102ae55e83cf159e0f4c569849507a22b5c0018abf027e02ac56380bf1a7e147205fc003157e2b0c1e88acd09ea05843f0408d81922af404681551e4902361e780c9157a01245618acf0782019401480470c5219fc04684951e4902361e08023001e0ea41d3834107660da4565408980922b0c02380c9157a019401481530112048404683c107ba0f7c1ec8629159a2b4c567867f092a0d0c1d4408d811204840648abd02a601245618065019600a400d8a3f011a13b428584fb159a2b5409181e5158a02fc2b08ad3159e0f2424a81b483cb00a40c282f914aa060e31f81679862088a091c1e503d62b1c6ae8a4e817f157c05f85d0811b008c044808d0242032455e80491586032c00d8015014204a40238a3f017e17442af8166817f112c25a408d811204840648abd00ca00a40a980491586011c01180cb0036005405081290c5219fc0468631017e28fc5698183159e125409182f9158a157c2e883a906862b3422681f283072af4023856102cf18845624129947e04a456983c9078a2b3456781f30aba3382094ca3f02522b340b383c3159d059e2c883ed0aba174422584b2825311240f9408d8046032c04480c9157a054c032802900922b0c0238121011a006c00a83c10142059c56986570c8602ec63380b7157e2b1c527832f03c609f42c98129159a0f0c567859109da29542b08ac4825328fc0944167947e0f2456681298a1632c2090c0150036028c61f408981922af40a98049158600a405f801500362b5c0c180a301420f441e98acd15a613d404486ad1da102261e98ad3079e2b3c24a80890c621a4c09084a7025212dc0b38bdf157d060e56b80c9157a054c0248ac3008e01940148183048e189c3118c130cda092c2158251159a13d41b9800918ad09460118cb28497032455e80650052054c0248ac3008e091c31386950046092c569825109ea0e04566425180523b42125c0491586011c0648abd00ca00a40a982470c4e304c0118caf159a13d415e8d691afa3c840f38ac1158e016c527424781920f341e583c715a62b3456784451db1060e0c185f30bea04020c1c0cb147e13542e841698192008c1e683cb15a62b342228ba68093032c51f81830596174426a8247159a060c07c80c9157a005400d8049014602841e783d3159e2b4c24a8c5d140101260648abd03060aec1628ac9048e2b3401081d100922b5c00a801b1d560f5455f80a1016e045c527404983b201240a980650052005400d80210796189c04686650c2a18c43498169014202ec05e8abf158e30741968229062e089c56241698796054c01480bf147a29041e783d3159e2b4c24a812109560c6c253842d02d1091e0c180cb147e0b2c2e880f90046143c1c041838196008451f81d703062b340e7c50f0a2e17420c1c0cb0042075c0e780c9157a00a451f8513048e060c527424795ae0f2c024836f03b20194001825304122afc5638ad502920cc405586270c2a091a0c1ca3f020217cc2e884ff1e5100a60108a3f048a1aac2548ad70306075c0148abb0196144a0ddcabf020e293a0c1c4a915ae094456686ab017e006c51f82bb030613b4286858d0a2639f40658abb096a2b4c5ee8acf0ac206ec56241838d56091401081d10306) (ReplayFast.packedGroup 6 0xc5278c21159e017456681f50089017602783d10142007c3a18ad50a1232ca022c04f0746011456983d31d7e028402e83d30006293c68783f480bb1d0c0658ad50b4e15a2022c0470006293c0048391071e032c5688ad700ba0d0c1e1824d0a8601a40018a4f008618a433f861f0ca20114033c24d099a30d4194827d0b260fbc1d983a480bb05240ac8f26808f2b1c02e804715aa000c52785ad07a2048a02ec04715aa000c5278acd00ba16b40338044817f0fcc0908bc2816b0e2c56540ab876e0fca043cabf00cf000c527838f07ea1334568405d959a01740238ad5013e021c0558c5500ba000c527806715860114194809f013a02640018a4f06662b240f38255057a3bbc3218c4f18ce2b4c0ad831a80cf02d4308804700ba021c120804715aa141456b80b50452017404383c1013e027404c8c67079e2b4c0338ace816b011c02e8087013e313456a40ab808e01745668087013e2b540018a4f015602d414f85a919d207c40d68ac0816b000c5278df3046e0302055cacd008e017404383c1013e027404c8ad5019616b463383cf15ae0a7c5698acf045216b40338ac301562b04118869d1589019e1a18003149e019c1b9866b0cde30c462780bf016a3c7205fcc17031a05fa05ac14901920b1412c8ac880cf10c403340ab845235240c0863f186215541108c2904662b12043c09f013a026456a81d9041a081c5608ac301962b5c6a486470ce6319c1e78ad3159e1aec6958067817e2aea02ec04700ba2b0c0338acd09ea02160658ad680cf011c56a84ed0b5a0f4477683f50266153202ec4ed008e2b541038c64808f000c5278743008e0174561804f0cc20f4456684ef02a50176023874309e213cc56b8acd04c22f92023c0470006293c02880a6808f000c52781fb00ba2b5c3a185250006021c0238ac30a3a021462d80a1158a02ac12f806714aa2b2461b8003149e0e5c1cc8acb15a231ac13c8d2915a5011e05a8047159902d612e87430d4502260c781d0810f000c5278085014e000c3158a4e810b1d0c0018a4f013e0e443518acc80bb1d0c04440478382000e76f805d15aa1d0c0018abf009607640aa8ac7041608145608ac3008e021c042808915ae13c46a48643189e02d4351825f15920af4196831a816b07640aa8ac7040a2b0c02e8ad50e86012c05a8003157e00240b08c5b1aba2b1412f8ac9057a0cb432080a282c32b340ec8155158e082c56082051586017456a87430096022456b84f11a92191c3398009079e0f4c5678ad31a561aec215808c808f055456382051586012c127805d15aa1d0c0aa8ac70096011c0a9c08915ad011e02e8ad50e86055456381531aba0f041028ac3008e082c56081d900062afc2788d49186e0584311814f1e49058656a8ac309e215ec034877f159e0f5c28e415382aa2b1c1028ac303b2017456a8003157e0914130825f04b62b5c5648ac509e20534557827902a5055605b86db00ba2b540b08ad70b2a1d0c02580b702aa0f44050854303b22b040b38ac31d7e330c562416780ba2b542ca82450a86000c55f84f1030206f45f18c370456195456286c904ca2b220b0c05d15aa1d0c02580b702aa0f44050827104d6189410a4155959a017456a8c6d1e4501760ce852502aa10ac02e80cb15822b5c0b08ad1088234fc76f8c6d159a2b1c1048acb03b62b0a0b0c003057d055600480fc82a70464568414982b2056c795413f871e0e541c94129976a2b2a065c12915aa032c07bc0bb016e011452740cb958e16841ea80cb15a204fc0a480a100de2b1407b8ac30a0a16420a4c04b009a3cb207bc1e115a204fc2d083d5029203dc198864d157d052652a84ed0b2103de0f082490a8603da09fc543048a09b4133826b15922b1456182bd0656078463080f7986e195413b822b1582017431d40cb8b420f541fa83f3158e150c26084cd15a62afc317814f066204fc561804703c203dc2768149019609b41338ac9158a0af436a8c5e8197032c05041498096013419f413f958e150c027826b0a0a2cf475f820303b23b8a07bc5431aae045c56280f7149d04a656a85a107aa02f469f8a4f02470fd408d8ad1099a0112090c3f309320fd2065c71709121532064c2bb0b5a081c1628da915920ca418d40bf8012323a055ca4f0a862b1c12e8ac303d6096c562825f15923c7400480fb05760c7405140a787222b32051cbff1579023607e8aba811302f4327402989ea3c84002cccf000a0dca004c029149e000c55f80091a3501965648d1f158901261608ac280533c74004c04900122b5c1308ac704d62b0c0f0826d1592099c5628ca30092002456b826b1586032455e826d1592099c56282f9030a00a40c1400980920024563825f04b609745648ac51586019431f808909da0af4615408980ca18fc0248009158e0974561825f1592096c5628089159a0af435f40898092027c607406581922af40248009158e097c564825b158a0be412e8ac3030a00a40b340098092027c0658023004228fc0048ac300ca2b3404481cf070a03e40e9408980ca2b340048ac30092027c01181c706fd01960648abd0092002456182691592098c56282f90146150c03280290112293c02183cb063102260648abd0092002456182691592098c56282f90126003c6528ac900062afc197854304e234545608201066a)) (q (ReplayFast.packedGroup 6 0xe461ff80ee871f0ffc5db80ee870b3c2406980d112050df618a87c486cb289423989f886870d941a1437385e6270a1b2c2f105ce202a1a1c8df05d620ca1a0cdb9138a0b9c491433f919e0c0418787ca867b0c3c18288c686631f243d787c9060a232a197c3010c2d0cb62ee875e865702ec639411f8a5a047a18ec5dd0e190c6e2b785868447125c11141d3817a074a003c0bd000d0c6624e8e5a862f0a4476642f78be6147a165c5fb1af10b262bb8e92858715bc77942bf87fe3bda159c01f16d90aa62b78e8284fb17b46cc425784ae191213cc2ab0ff909b6007869084cf177c59142658e362e02131c48113d1097629c8dce84b300f45f942558b9a0b4a129c26903a909461b0847119e9093e2e986d717e219a42da8af284971a842e98af30b72185a123ce41172d09162bb8cba837314ec2f5837109a606e427c4241852a3a8a119c5e30a522fc2118cd8306ba38b2115c5d719c9088e2448422844307a46cd421f9a1a339a104c579197508162eb8eae83f7126c78541f986161b5a0f9c367163107be5f5843483d7175429584d317a6360a0f4cdb309c507962f68bee83c70c4436b41db95d60fca0ebc4e50cba06d20e9c3d50c39070623e847708d627920dec49d084106ee22a80c31cd906d615383010565022616882d304d202220cec26903ad063e08e830502c60c545a886330551060e5a886350975060624486068253314c63f410d82520432070c0e1083a38220bfc463094a1b4a0b4c1690f320bfc3cb416986120c0c3e341618bae33e20acc15902c220fa0b3ccb906f90046008802101d105861ad883c82b7037c06c8d6c82b30d7c41e41578a921c1a0aac3cf076100de0a180370281054e36b85b909c5053e0638dbe829b15cc614414b860a1d720a4c2b705b2244209fc45b097d048e2968122825307a454c41238a6a216a08fc52b0a622172083cd77020e14e42978a2a820f35dc0838a30821b2a640f381dd1519041e6bb8a3680bb017429c8df6820b009411382671ac903de010800f035d03ce2ba8b9e81e3162464840cb86ca30b2064ced50569030615a8cf1035603e401340b58b6e16cc67240ab8af2090a053c2b5056e0cdc167803d1a61028e011801301cd023606980d50f59022e2528a0e810f021c598810b1505021e08b810914e9021626a854c80eb15dc2bc83f280d302f45df40679dce29aa032c2890675017629c84ea809306ac023c0e5057101160138b9d06c63bd2021c5cb059d00a6082810f02362962004c26d0141001e13085a5054100162c883d90ad5000e2b88ccc800303dc0148005159a01440238045158609240018a4f03c6150c1e8800101961d0c0508267158a001c55784ed072e04a2003c001000a2b3402883d101961d0c050826d009100060028acd07a201440018a4f008e011456181e30086012468f8ac5000219f461b805d18c100060028acd07a20024276837f067a3bb40008acf0086001c56a8029147e0e941d983f318f2169c0328ad3029e2ee455f4065889213140a5400980022b3c56b8005159a0f4402880430092347c56280451586061401480470492000c52781e30012295431f8647186219ec33382230afa164c1f983b3074e047c051404380022b3c0348005159a0f440148051008e011456182490006293c0f1854300862abc03a80648087011c0228ac30492150c0008acf00d2000c5278043005218a433f8ad70c3e19440028acd07a2078c276837f1dda04fc19e8ad108822aec0838067157d01d60148047008a2b0c1248003149e078c2a180090cb20aec1618f26800f00045678ad7000a2b341e88029008e011456182490006293c0f185430086165427880070b02012656483d102ae056c0a68abb15a62afc22484c5096500060028acd19fe13b40248ac9000a2b345e78029008e150c0228ac3049210ac0008abb08822b44001863a80930014566834d07a200a40288003149e011c0228ac30a86347c5628ba719fe13b40608d5715960e5456884411e022aec0ac8ad28053000c5278029021a00a455d83c1000a2b340288003149e09e456b804915a60f145678c2119fe041c2c586c3157d012613c8ad700522aec0028acd000610ec0dd85031a4d00a60028acd0006293c00480fd088211245688ad3079a2b5c1cc80ca800b0024014808b000900a6004802905763c9c01480450091017615d800901e23c9a014c05d0006293c0238045158609240f180290722032c56b838b159606fc323866700ea191456783cf195202aa03ac009085603cc046405d8012001617b8c8f000900a627a8074800b00141e183c9159e01745694005808e011456182490006293c0f18543000a00a403ac4f3010901761e98003149e0e2c6878ec507e101160228263158a09ac56b80470a86000c527805d15aa07e42ca807519862b0203ac05d15aa061c0018a4f008a025c0278009072e2b2c0208027068a029a02ec04504c609a45648047147e01745668509188632cc1a8807504061ae46bf4075958a150c0018a4f158207bc195807480bb01141348ac904c6011c2a1827100ba0764101832b1dc501760228263158a09ac56b80b5079609a4564809f008e150c138805d01922b04771857f065e164c04340c9830e01046cb40b5800602d452740c19d3202aa02ec00303ea293a022c04f008e) (q (ReplayFast.packedGroup 6 0x37c740401594fa04440848a631d6229ba005c019056a024400b80150016013c0148489098603b45a240298122026c026804b002a002c014851f00cd013e048809d0016005404d804f03f6039c237404f802e17c400c804f009617fc10b873a813b024400b801500162fbc24480ed168a1334048c09100320ad2048c42b002d006600b8019012204cc3b14091821a00540058521056e03a400b809d01220fd46fe8e9e821b006408683bb002e04cc215c09d0122128c1fa43bb8e6a1c7a086c70f002d00661dd8017021a0244026804b0856019c01480e302ee2fbc2e680ef0032002c78183688857043400b84890a410eee086842b0136005c00a800b08ce144c5f783bb0b9a05c40738d7a821b043421584c08a07133419d410d802e140c387809b002a002c15b80e9021a312c67345038856013402580150016119c0768b45099a00a2260c6f3002d0eee04d80170c0e2fe41dd8c0b0e750eee04d8017056e0cec10685870c22125c286419594ee045c599405194fe29c200bc195002e026c1dd85dd093e184c0b88051002a002c6138bff0285005e028809d0136005c14b83c08777014404d8017052e02741e081950f02026c0b8804d0096019c24786f7166e13041718730832b005c04d8503032a014414b809d009a012c00a800b056e03a41dd806709060f021ddc195002a002c28182b701d202440bb8483092e0e441dd8ce88a07002c00a80e70a06002c00a80e705de014404d804f009a0b8c5a285430e2906562ae804d009e026c028800b002a06540738b4506660b344d8455d801600540ca80e70a071c94028809b009e01345a28333059a38120cac195056d0b5e08581091509065600a800b01d2065404d8051002e0a5c04e80910a0a0fca00bc0170dfe0b5c281454386660b3216bc2d700a2026c027804d00961bdc16684910ac50b5e00b86ff00a2026c027804d00960b5c17186ed056a1bdc166833300ce161c24b848e898b16cc2dd861a85af005c16b4051813601442628c2f0a42124a262c051098a02442668176898b0cec04d405180a2005c26282d785ae1bfa262c4c500a2026c04e8091185e119c1fa8e9f0b921de464e44c580a2013402580150016039c014446f809a012c014405188de026c028833b099a13142ef8e19099631dc04e850503b511be23785218e4232f474f446f8ee2014470c85250136027404885210eee1d6c1fa846f19c62b640ae8b928a4338643b885250136027404883f519c6151c0ae847b097e1a6436386970d0a2ce42fe87750eb216dc6f740518136005c37f80510ee21c8474f847b197a0cec37886f502ba0fec25f86970d0a37bc37c4051802e1bfc028809b0bbe2cfc5dc833a80a3026c2ef805100960cec5dc84cd0776120455345058ae21264674450385c61bb216bc2ef0dd10656048804d0096119c0718177096d043604d8015001630bc074401785ea005c04d810d067605740ca87711d3e12743b3875b07f611bc25f86970d0a37bc3bb410d83b204342d68542821b065404e809107e9005e0ec804f0096005c0fb85030b16155200bc1d9009e012c005801705ae33a4290858302190b5e17a81d9009e012c392857f05ae04343a085210af9065604d81d9009e013402581950b4a16542ae82cd066614140fb45a5832a02740488120832b0bd42d286e30136065424b84990ece1d6c3aa85c30e22132c66b45c386b6175c304876c832b026c17a81d90032002c3bb858b0a86140c29082911dca33a4309875b06d6065452545a581360bd40ec80190016005c24d81710676165466b87110eee06bc2a181970a423b94309875b06d6292a2cac1d9009e012c00580170aaa04342c381b08abb0b842ae458b8016005c2bf84bb035d161e04d800b002e161c674458998960ce22c3c33b0b0708dc0d745818aea33a22bec57d0c2506560ec81948aff002c00b81b08afb013c02685c48ac70ccc033455d85ea1d02281c50303ce170a28bc13919ad128e30784a30e52119c6ee85170e75150e04d804f0096002c00b81f716aa0432110c35f09a6088228fc17101cd04be071812e815701f4055451780a2013c026825519e514562eb8dd08137026c3a282dd0ea1144e24486fd08cd143600a800b1cf203a204dc09b009e013419182cc8a0b1c3c75985528a07012c2e181dd09eb078454444c1809a012c5958a6f021229f225dc57719d112de24880668957134c29384e2895305b4739403b807e00ea253c79d10ee0c443d844958f3e0c3c43d445d88ba14c429d8a2c88bb217c295886488ab080c789444d813e0c9a097c49f085104ae391812f026204ac56e444b9c2a2472224c0b30675111677585391aea150442e420184022eea21eca79086510ee2ea85d713e510ce35c8efa86a70d4c68c442d923606d44ce43fd860a0c043da43df8c1626921ecc9d106be275a1bec37d0f9d0f5e1808796879b09e41e5c813032e066443f43c9858a06721e3c3c708c211e44b043c792a611b44ac422f845e00021e2c2ef10fd0f0e44482d910f90f0605e83f4876f0d846e98d5a873711745f4876b07350ece29584d31b050ec623183fd094a10ca1d4c6090c1623221d3cbd10361093e29c824e874b003477043a395ea1f740688904873314e44194395833e069c013437d86fa1f421c9c5f7182233c21c7cbaf071d) (ReplayFast.packedGroup 6 0x1e5e23588508ec311ac3b044a38b9e17342514795817a33023c2ca3b0a6a28d2023c6db008e01623c0c41d056d1dfe23e846b14051dde24e8403037a108c1b180dd00951dd65d88bbb057104de04f809517be04da045c08b144d1dc615b8d730bea39da39ac0550e691db635486828ed70f043b3cdaf0675022e0458a1a8ec70ad415b803d17891d7e28782d28ebb11341fa475b86be389c6cd475997be36ba3aac7070be2032415a81af040619423a8c5d70d821a941af84e30b7a34e23a2c58906751d0610184ff1d1d1cee29383b789a60eda39ac35b01a60e843b5841687370d6c1b8839a8e63178c2f289b6816b02d45f847298bca11945f841538d8a1b1c35081528e4b01ac0478097054608fa140ce9108a101de5d2828100ee0282391c2ff06121fc20ccc30f03321e2a357c2ff0612223a323c89d060625f2121c1a50aee0a3411e824317323b3a029c0531e2d157604f855c88e31764357445d8b96191a128c47104a1097612e845c8d7b0c0c35e443b8ba610ea18cc401063116c609c841b01d5038620c80e082a717540a9414b8c16052a0bfc60902fd02d62d880b48abb02642ae4721840e2bda335c66b141119ce339847108ca1f4a38fcecb056d1c6e38d889f060625fa38dc30905fe224238ac5f503921942145c57900f60a2a334cc41048501262ef80491c510c9e6f382970a8e0c9a2f3c35f06ba262a2dbc097064513662fa81c905a6177c07c8e4d0a3d11a618e83c789ae136436942df88d20b7c1e340ed8ba61b5c33486170d8a17f42da85b70bce03b47258d5b19ca034c3dc40ed8bce16dc4aa80ed0f7d100e20187118802012a183ce13061a0c1c3f946678512086a152c66713020c0446f4039807208d611a82a48e1f03fc76584031af51c366ec879506061e8a37fc9d90fca1db445a46fd82ca12fa294c529165d1be654082188cbb197418482ff112d1aee57d8adf15d22d32330c6bb0cc11ab617183990d5a14a41cc82e305e624fa35fc6bf0f160c243c246f78dee0c3c18687848def1e1c18887ee8deb0a5c10d82191ac609a419b46f39d2e3422378c2b503421502355c6ab119a0c0c43b46ed856a1ba615b80f71a8d128e70f84a2872333ac05183908dc715e465e46158bba185236fca15094a281a36ac2f31d351b4e31d82b68d9f0f9405046c98d920bfc18488988d93229418189848d2303ac0004495892a1a4418887b28d8716ec20746bf86220c2c3f946bd86220c343d146bb85fe0c2444a4327864e024c0e38e668d5b0bcc49e46ab86020c3444a469d812a0a8234cccfb1df1098613082188d2b39dc0744039807200f40a34693880e0f6a348c2ab061a125233fc289185d130e19c84c3099d19f6177880e8cf7182c4c946738fbe1f521edc5f707b50cae75a832b1b2119c669783368cdf0fac1f180a08cdb0bbc470466b88f211b44f3466785fe0c1c466466191420c0c4c0465d91460c0c4c1464d9b6613a2174c2e9121918ce17a863282d305a432683050622223228dc025002606ba1ccc3990a72146a321c2ef1251020600780808c7f199458f457f85de2032297c3ff08b1146e2978a2e832306442b4450b8cc20c3418087f0873318fc1cc86430a36142c31f85f50732190c333851b8e86149475a857f19ad142e32e85f50e8614942ef82b5019203dc76b859505a6146c75286450a15199e32e82b51dae1942332c2ef0895198640083030fdd197629c86568cb317742608d168caf218417689248567004c159465185a6193e07e80c3056d18ee072863a8c9b0c2c0b443998c860bcc1cc46478b9e143c22c4541802e0ada1c8c2bf07210e662a0839887230da41c846458b9e111c75246438c7e19140e485f50a4a190a322c525052e2d3c5808c2519c5190e1678e851892399a31fc5390c7d19066b9801101f2002a31fc53d146518ee06e8026840b0fe41024635852a0cd2319c2f3106518c67438e328b1710142c5462f82e618ae14a833a8c5316146774627981205da312c483072117261448ecf1b8100ee01d807d0b91087e0b88d51043e07ea311c49916e1163e2c6858f0141188620d82b68c3f0104260461d833606d230dc2950506028230ac3ff0b15183e04a81748b93127c2118403028910a6026856c828b2ffc0a2403b893e108c214840308022ffc01d423b956e042c5a44217854608ea01dc03b06d1085610b8c930429171678a821a8b87144c05080b11995169607b82b8887b02bc041400b801610f2219c00b086509660058258872b002c1ca432b80160caa10fc00b043d04a6005812881c3002c07040c1801603020a7c00b029d16560058d6c8b17002c72e415b8016056a078c00b01e1161e0058c208b07002c338400980160022022c00b008915fe0058f0484ff002c13f457d80163aaa2aec00b1d81150e0058a648a43002c6f643e180160f8228fc00b1ca10ace00582b28a33002c68f428180160a02289c00b19b514360058c148987002c64c428780160a1a050c00b0141009e00580268983002c5ce44a380161462237c48b17f1119e0cd81d6885714cc1b0842b077509461b08251085716d42db873309c50eee6f58d92821b0c4c75d40ed88f2081204ec4a11d8d026e5fc8e25056d024609c833a809f1744026c00b18a5012e0058e62805312fc35e8b9a80330d8c0de40178016))))) (q (q (q (ReplayFast.packedGroup 6 0x3354028842284ab02142c0836683bf021400181c1893e12841b340858bbe3404001849f0936122c001849b094218440428ea1010a059c15a8003093e126c0e0879e810b0adc00181390df501462008041008f0cb41b4402d8256077c35d4003800600b40238775052a1122016c02d04ae0ad412a802d0006068402883a5056e14142b14051805a0144001825503420cac160821906b209f404286d306c60b1c38f82b7083a0d1c3c285d30a7a14e450986090dfd0d1e11d811b021e29da163c0230bbe0b1c2c1432b80e20d1c36942c1805a0a5414181ff0342095404280510006177c160836d0da6008c1b188010bf2160a160c02d050607fc0d082550f3a000c15b865101ba34944138571074a01342b683d50b21095615a8051005a000c2ef81a90342095410c82c10f5e0adc1bb80dd00e20caa1bbc21906ee01ac047809905fb0bf41f94377856e03742ef832b880601342e882c7858e0cda160c02d00a2095410c81a100062c041b684030da60cac1d783ad05810cae26a85df039e0d5a12ac02d0342000c14a825500e21b4c1d783ad07e509560168295050607fc0d080850006177c12a836d08061b4c26d894309b60d5c1bb80a084ab0adc32880dd1a4a03f416982550b9635640c483570da50bf62b883be84fb0694333408584fa014615a8051005a069400182fd107a0db40d086d3068e100c2a6820d010a177c27d856d07ee0cda17ec2b500a21e7401680031e060bf41d2804d18a2150c0d2820d0eaa0cdc1f7862f089a10c2028c2b500a200b4001883d06da100c195877701de0fba195c02d034a1fcc248405180a20ad20c4cbcf0dd101460018f03005a06940d481a1041a1d5408184c1067601440778bdf0ed5014624483ee805b0ad400185df005a3404028841f056d059e1958cd680a300b4001856f1dca177c6808051017220fc15b85851d32039475a81888173188430340518bbe0e5c016c167005a014408180411cb203dc0c48571009a15aa028c003005a177c2b981a31a0613ca016c0b90006059c38f8659088a159c08180f70a361dc428287dd056e03940c4804d00a2128c01687d30efe1e540fb44a3892e128c01684208ee3146c24884ef0ee20adc55b84d501ca2bb40c480508acf177c2b98d030ace13bc11d4659817209f600181810cb102e62aa816710a2000c2a787dd09aa0794244851b026e09f43a28627066e02e465348518006177c2b98d030aaa196678183ee82cf0adc0b38659019239640d781890ae213742b5cba90ad5196600185df0ae6068c681856307dd059e00187550aaa196476b8651107e14140168166907f12443b846598192000c2ef85730346340c2b3877109aa1df432c4755856e177c5fc85f1083610645e8814d0ea916762ce8f0c864f379c0d0832703391d8618f86ce82cf03bc2e68bef0b9e0adc06e80e50bbe18c40c384c102ce20f455384810ec119c66018670907b15542a682030ca11fce2668e3e8f67177c1cb47a3837a0fba1dcc3ef0ed60ee41e883568f3f146c3d943978b4e16b43f2833a871306541c483968f2f0cec36ecbdf0db91dfe240879686970d2c66b47718c0e13bc3e9456789221884614456386c634ec31d44f387de0d8c69d86d289df12043bf43bf893a0efa001c2b50f72000a218c3f7001215b2001c5670006095e3f98ce280070ad42b381a904ae000a160c3ef0c5e0fca12bc36b004610c2001c56709de000c19d85050c5e0fcc1e783d5099a2f041608eed0ec639bc12b42c185820ad2278c5731b8110c607482b68583159c26a877106da3614131848f0ec613bc282862f06ce0fcc2c783d3079e0f4412bc1d9154e080c16087a3155629cc5598ab9156a1e7c218825689df000c0e9c7590675000e00182b480a32f3c700856c8007159c14b820d00a2123c1318003020e1f3a001c5670ac60db410681ff05060a5414b80030a0a2002001c3ef03a6161c00140518ace08343038da7099a01421cbc4f1152613bc54d4389832a045c0858b2d09e62c9a028c567041a369c15b81a901d23614282802307020d9c3b18397032a00541c48050872f2cac1cb81948ac7159c10681ff0ec61c1c166848f0ac5202e1b38543195510a61f983d50b0e0264214480187e61a8c1ea851c8dd3349c2b645678eea0ad437485670fe715bc3f946e98ace335c374456790020ad2002c0050acd2006400880b04c6123c22287ce904f203c22b800509b62f5a407c5670ad201c4026480b8c0e1c1c15b803d0e8a122c07484c9029a03da400c5550bbe2ef4400848b0992053437648018aaa177c5de87630dd217fc2ef81ab0a9e135434a862c8ffb308c15c403f807e0daa3f9c5df0fc91fc62d387e597720d2a195cd53065513c62788ab08fc300f461c47cb8f9607840f38a9e8f972a540fa8b6885831f2c54a42bd8fc20b0415e8b3a8fc32cd45b742d78db60ad20cac2d703291f7e72b836a8fbb2f8460383368fab2d840848b488fa73bb455347d18046004c07447cf8ec608ea3e5cb7307162dd23e4c09302ed1f1e2268c0907e91ee66128d408f672e9c55346518bea1942283c50702cf32e45eb81668ee3177c3b8450383ea07c40f38b62805b1e54281402b805a00ac00047af8432067419b47a382162a945a1479f821e0b0454a479d807e010415c479998ea0cea1c3caed070d) (ReplayFast.packedGroup 6 0x32e42a7870700f5040e69d80090192000c2fb80491c2e177c64382b701b20ad408187e118de173c1698443088e2fe403d41038012000c02485df0de2136c35c407b892603cc0974009809200240b88c1919cd0026024800900f612ec66b8139056d02fe0478099017d021615a81a30a8101ee00480490bbe1de41f740098206012403d8085066e0cec0b6844d0012054437785ae82a301ec04282b700920cec2ef8121827231da079c5df0aaa15342c586f0810b01ec024833b066e05b43ae407b8092000c15a807b010a0a5c14d82b701be1f7c0798aad0926177c0978c79094216aa079c5ad010b040c15a807b063a012415b80df01b2000c2ef86f1041a162c5568d610926041c602823a80f7385c0244069980a1402024c0690006021415b80c900f60cec07985f70bbe188c66f80491ae61d8c2038501072e0222024c0490c4903ce04282b5000617dc034807b01e60b4c0c382b70676032476b81c9024235cc0118407099a0f6a090c5df0c4a0374701834902a103ce00182b50bee177c07c876307fe18945e885830a0a0e9203dc003010a17dc034807b066603cc05386250c46012203dc08500d2000c2ef807b01e717dc06482b7056a177c6b986950ec6006c16981ff1a5e117437684ad04fd01ee24b8625196e01ea042c0690bbe0214090833b01e615dc5dc40f380d2177c04280f3056a06940018e590c4a1bb20d2c06902420ad419d81730bbe021419387f11ccd048603480850522040c1f28286810b01a40018133056a021431181a50fba15542228237067607dc163827d06ce048211bc069056a021411b85890bbe2ee2042c2b700d2095419d82c702060ad40018295007a0cec1638003026606840a783870be6021212ac2b7020601a4001825505820ccc3768483092e130a160c25500d2000c19c8c05052b1bb413ec483071d09560818c4b050601a431780030672301405084ad0d461334228412182b22d040858aa8810b0214280407b8906125c16040698006177c03d85ef0c06180403482b5056e032400886950ec63aa43a082d280d301ec034834b000617bc3018ddd0dd901a6001807b0bde1804034854f0e8a189c19b829502ed01a6001807b0bde180430185df02420adc15a8011035634ec12a806903a504866c286030dd901ee13e800300f60adc064812119be0d1c6a98167065a0da42a8434780f60ad409081a319be000c2fb80c9056e177c1a38d3b029e0da43b1808886d317dc1cb837683771b840964121800601ec2fb80c9056e0ad413e85df03760da4090832d09262f14643800b05a6007c1018cb3025d04860dd807b04fa0d1c00185df01920ad40d085710c2604841b684328243023c04c812086db136c2e7804d09260f6a1a3c07b0006032415b8b2501ba34ec02641bb80f6000c2fb827d03760cb437681fb99c6151c0e4838c837701ec06482b50006177c0dd8c6f035e15546f186451bf106ee15a80031a76136203dc1bb00f60cec13e858107d61aca03dc1fb03760a4414b807b056a146c65941fb83760a44081807b00060dec14341bb83f601ea042c5df037600f40d0808509fa143c10c41bb84361424109407b80f606ec13e8003056e0d1c1f184b080bb386c02e431d853e0f020ddc07b063a06ec083854d092635843e7431d8bbe023c04c81031e2202fa0ddc00300f60adc15a803d002217cc0a781ba80f709f424e8581063a0db469d82b5056e000c2348cff093a16042ef80e501ba01ec1bf8151034604da03dc49d06c6146c1ba8cc700f602fa1b6c31d04fa000c1ff85df06da1ddc3c0843f1716037415a8cb904b10c7615b827d093a16041dc831d088a037407d87590aa6065218ec49d0b02000c18e8d3b078d0ee613e849d0b02000c1b687770f022e2c06e83b9056a068428f854d0f5e0a0c14a8bbf01f6161c29785cb1ce10ee61b6846900050e5e2ef86950ec61d7a1c6cebd059d09f613e83ee8717294c0f386ba8377124c0dd43878a9a1eba13ec27d000617bc3d9860084fb000c3cb8297052209f415a82b706d30da437643778bbe124c32043698bee177c1ff87e0868f30142498450865717cc2ca852284fb1e5c14d85df04fa000c15b8c050656106c249432b98f226ac228400b8bee0b4c0c3800b029e32e40e78cb2858f301415b42c1899e02f42d583d307e50a7e04f8095053d09f62d583ee805b00b452942558be603a40a78695018613f422c412f954e2bb41c68386825b1354042405194b6294c1c58ae3000201440968afc810b36942c5802680a32c141c58b06807330943fe4003800600e43dc82b8800700e400180df18462ec431580588073000c02880391c2e122c6178ce704be35441f04039800602140978c2f093605c415c80391d4d04be00180df010a30bc24d8171056a08d46224051800604bc10f8bf9056a079430380510a9e08343e38336825f000c12a812e84af3ac411d425584aa04bc00181c106ce0e9462880e319aa187c21142558bbe32fa0efcab7022e2d82097c003043e0144001812f04c6077c55381fb87a21daa0efc00303be29742508b7100a215542a6871502061bc42a684d70aaa1dac1dc83d107aa173422a82b483bf000c028808502e207ec1e98ead07e502161f78051810a000c02881df0f02123a0efcdfd056e038c1b34051810a000c0ef825501c6)) (q (ReplayFast.packedGroup 6 0x37343a18753132a271c4f583bb0e9105d61818309130d04be12189f90a2a283201cc321091e2fec13e400789ae05bc00582b701c603640968cdf056a05d40d481a11b0a000c2ef8007069e073c131848f0071001e15b8bfb09ae05bc00582b701c6036415a81a90342337c00181cb000e2e8c405812e8397002c15b80e31b0a04b4247416f80160adc071812d19be0ad40ba800306423614107820304c6123c15e828702de1cb4378416f803e002c09c812d19be0ad40ba820f1b0a0adc071848f00ce05bc0d480d90342163c6b282348073082c01c832116ae0c843ea81cb1d1a271c2998e60825b04e40058cd10bbe0ad415b81a10352036409686f1012e023c14ac06f0e2e10a2096c01f025908ee04f8324846f08ec16b82368273002c09c86f1000638342508099011e0fc209cc2950272337c0094299931222e2009c013004600946b2856f04aa203c1d7822701260fc214ac1391aca0fba13fc4d309ee34142724261932a1c6423082608487272c17f89a283f7266c3568e1b1cf62fc436286610e3637ac0fd41398006002c09c827f0486128470686f1068a09aa121c00b027209fc00182430de23834037809707ba184464b82c306fd090e005813904fe00941a883ef0586090c0ac427f80e20d34378426d8d82058469c86a50ee509ae2b884a11c1639d4082c6f109b6024608280908273002c09c84a10bbe194a09cc00b02720fbc58182b701c602e2130c9c7132a2cbc38c83f909a61934209423b812602542c840a7809a157c2ab8097014d04e6005823b07de168409c425589b6056209cce1706ce04e40974135826a1da211dc00b1c2e124a11bc23704d6098211bc5910d3a1be202ec9c71d1a26541af805c83f71abc32340078a3a001c10c41db8c12259a0c7c18f03b627ca0efce8d08ea26520edc35b06be276a0c7c35d06be274a0bdca1113fa08143f6417584da03fa05ac4c5016903b62e78d59098102ee5be8b83045a2bba01fc9c70a523a32005c139007e000c04781751a7a019c01f8099001a006c001808f02ea07ec074800b083a125c038806b046e0bf201fc2b7031e1f4401f8003031e1f44076800b0bbe076c30784cb058e05ec05d861303be2e9c09785a70ca60fca0efc5df179611440258da51965076e0ef80ed99be002c26680ec80d30dfc03440ed856e177c00580ed034b126432940ed81da002c6c281331d96000c0b4818f064203ec4e38b2f034a076c4cd8efc83b7134c27183b306be179c4a38315134d03b6076800b0bbe15c426340ed831e301422d800302d20c8407d899b138e3a3429c80ec831f337c15b818f0016125c00185df01ba1c44210823b04aa183c13f84b503b50a1e1908e8d04fb09f459d810b1545076e68081da84ff30141c7427d821e046c536425d899e0fa411a4255831e077a11dc3630095063e15b800b099a063a11bc5df1a01063e06e82b50a3e06840c98003001612242418ecb083a106407280cf08b6177c02685d10bc217e40e78357075a266c0b4832101f60df444d89c70baa350c340818e839f17441a68511039e141c2b68d25043108d61f9809f044e10a2005c0030016023c2db82d71a7a05e407d87530e9907ee69e862c831f26344a789d5031e26a20f3c09f07e9002e66f800a83bf301403340fb81f6045c0848a6c81f72ca40858a7a8173122c24985ef1bb9002e15a81a901f60adc00587630342177c0ef80030171077e07480c7004615c424584930bde04b40a88bad08b103ee00580fb07de152c6d341cb967604245ac41a5965e14ac4e341898baa30ca0a8c37f196233fc04f819081f7002c0018763056e124c05cc17917f6019a005c139001615bc05c82b503421b4c011800302f203ec0a840b99852152c05c40fb80160ad40d086d3000605e46c482b7034215bc01181a90982177c09680fb01260a6411386f90b42203a0acc56f0552159207dc4db00ce10dc20e8357075e0eb41f8400b856a06840d486d3098203ec005415181fe12da005c0030272008c07f84db02f2177c2e884b70bda12bc0438067001617fc0ca40fb80060ad40d081a90da6136c01184c102f2177c09685d10bde041c2a680fb032a04e605b82d682430e0c74a8188820727fc11540c98c12182c4cb400b8016022a002c227000902fe6ac8432814f136c4078bd70b2102461d68caa810b27dc2398a2080f727c46a68a1280b70d844fc4049942e35344fb400b8016012429386de809328642528a0a8017288c2938a1e801328a450e84a51421000e004800300b600e419d400980060ae4611833b000632d415c40038092002415a80c9000605c46a8849b185e339c18f8c4507c208d2001c049056e01ec00582b50192000c00e808f013206bc67181390b020fc2005c5170975000e03d8009056e000c2fb80c9056a177c0058cf71bba31bc3f0843905a5002e00480030bee01ec05380c90092385c2ef8c87056e0ad46b08493010a002c63787e105a6191412e81df16f62adc5c7813903ce16040ac400b8012000c2fb80c9056e0ad42ef8ce303f606841c683c90015021600180090bee01ec02482b701920ad42ef8085035e31bc3f0855103160b4c223859d039633a42d18090810b01242ef807b056e0484671407b8bbe040c05f80090192000c2fb80491c2e177c0818c8719be0adc06c80851c9a) (q (ReplayFast.packedGroup 6 0x8c010815502b104b606c85df0346005c2c183531ce904a60378e0d0c221c92090c57303750416037806b011e025c10b40ff800e177c61c40cd824a033207dc281089d03b626a8f1a81cb20e4048c2f31d3901a617a80070da9019e1fd884a8097001c6bf82b480930ad40d186d2802711fc236884c801718243058892800f001c00581c9002617cc16780030b6e002c2ef81c91bc6393407c804a805f039430a401380161c54003400b8016001c383800b002617bc0018133000e0ad46ee8203059e3a140f38322804f12245fc40138016004c00382b7056a03640b14013800e0adc0178027002500be00585f10241009e005800717f2122407d4013801617c4245812900ce2b9a005c013000e337c0138049005e02440054027805e004c001800719be0adc15a80df01b2068401340499c2e004e024801300d20ad400385f7005e15d40018763025233c4365812e8123024415a4013856e039406e8069000e17dc00985df0f0603b2034c2b7009200bc1f38013000605e4277849117f612bc0048b5f022e2ad2024c007005e000c2b880690bee0adc0248129038a0ad40d485f701d2030c05fc32305a1012659280dd01ca0122034c00300260adc05f83df00d102fe0178571000e337c00180dd01ca04b40248027034203fa02dc47d1d8500be08280130006177c0a8805b000e0adc15a85f7005e037c06c81a1040602fc02686010269016e0a881050026000c2ef8cd1093604cc6808cdf056e0ad414c80cf0326016a0a8c013000605440b4800719be0adc06783ef1bc20f7c14c8d5f020627f20b4c151020a004c00185df093634040038cdf056e0ad406780d90326058c14c805b9336016a0b1c5f10c02080c71941519c2e041209cc37104fd04a6003876305a504160828007025217dc15a8e3d005d03b602680ec8253001c082812901f703ec15a4129800e04142f882b7024303747198e3d05690416001801319be05a451a80f39336278c0f58a3880b710ec36086a5146a03cc5b28d8d00b503ee2f887631c7a0b4a076ceff0ba2070c076400583860714002405b80b62782079c6d90d821a2c35284e90b7a134c20a89f68027337c07d80130a8e001c2fa81c9168d019e10182b48027004c15a80fb000e17ec033832d01230f9c07981a903420adc09080e880cf004c15a81a90342001c0018067004e037415b4027825a009a033c013056a03ec00383990bf6000c24783e701e605e43b1803f02f2083c03340138026001c70b8399000605a415b80cf09020242009c007056a0414009802f8352068400185df0bee02fc16982cf09b603e42db851e802703ec15a81a1020a001c1cc85930bf6076415b815104c6123c00982191cce00bc0498128802717ec07d8007056a0adc131856f0596000c2ef81391cd60364096851f0b42004a09cc39902710546106820b02a104e60b4899b17e104a61138138820b0ad40d081a902c6001c70b839901f6000c2ef8169025202fc26d82b7019e18ec6c58481020904a65d18201040606a40d0856f056e3b940018e1702f203b42ef80dd025a04a41aa819482c7177c15a81a9000e06840b180bf040607fc07d856f0bf604846b9804d1cd6023c73f4121856e177c05f84db0ade006c09084c706d9058e15a82010406001c1cc85fb056e0546131848f04ad04e65bd8af116fe2e1c0528185045a09ea097c1ff040616ba048c99b0209009e0268091004d04b62db8d5901fa3aa207dc48101f5048606383da8177182c2dd898f0176264a082c5d317e2178c3f489a1143227240b1814a81ff0ae407280910c76070c2a6821481f7001c00182b501f617d40e48de3059e193c2db84d880170ad40d082b701be036407985710e2e002c048854081f7001c15a81930732000c07d866101922fc42f1837281f703ec2da85b30bc619740c440fb8bfa34dc36286a10d9219846c6865c81e7000c2508e0d0209038e2b88cbc81770d846da8d5a814f0c2413a4069942227f423087ed139e0c2c0bd405d99fe0544012825480931374005c04d014e01bc40740078272002c24d85df1a02001a01fc7d5021e0464599403981f6133413e400780060c84003813900160ad415b8193019e03640718039026603fc01f80490de2023c39f82d700b90126001832100160adc071813900720ad473c85710266001c0d08cdf09b604840c980cf007e06a42ef80d901fe01240b786068093136c2b8836702660834107820300920d5c2e6805d97de133407d4049803e15c424d8c95075e15642ad85ff04de144c12e403f932a271c1af82608073002c15b80e301b2000c003813900ba03fc02486f10e2e00fc01c40498bf2038c15a843b0006033c0c98cdf0bbe0d2464a826b133604b445c81750db21b0434586a5146a01243358d8d137101260978d8d0091017600582b701b20ad40d481a1000e04e424d805d0de22f5c036806b1ab2050c2e785cb00d1017600582b503520adc06c801f0006038c0c98cdf0642001c0798107017601746b283671712063c24081fa80bb077c02e403f9d1a00fc4ca89c713d6386c1dd82f3126d05be5ff84cd0d3104b616f81fa8177001c0018236800f000c09c8d85025a002c1908cdf056e038c0b780070de201bc035808f012e1d0c38b82a103963a3405d871283971d0c035806f0642072c05d870a8397) (ReplayFast.packedGroup 6 0x70a009c01904ae059c00982890032095c0b38013018e024407581790676059c3e48bdf0b22334c2bc80e102ee02cc10c8d65058a0e5420380cc81c301bc035823e81231b8c063401383260e6404886b101c2094422d80130bee06142ee8ced07fe01041d340e185ea15fa063c01904ae059c1f740c186be211a011c1c905ee085401183948157006c2db874e815317dc15a81a3056e1f443b180c118060b4a00cc019000604d400cc0191ca9024617a867c80ef177c2fa87631ae6378c06384ff0ba1008600e800d03610066003801900422bfc12e80458c5e1d846c84021803200842fd854d04ba0a24669831f008a15e4772822107c10116669831f051230bc31780070bf601fc07681a703920284256837b1b42163c195402381f2378a00cc25d003207ec12e80191b220c7c66b85770046014c1648077012232b2011c0190a8e008412e85fb0152124c0118d91063e335c6a985f707320e542028045048215740504045832617ec6b08007008902a612e801919ae091436e404583423b243628db70d42080200cc25d0042001c1cc85fb0a9a072400c81690af234ec2e481a7015203e41ca840506f21d5c61e832a8033008412e85fb0a9a072414480ab033e069c1f78d3b02de1b9c00c80a9088203e41958595008a1584070416f9a76153405581a7000e02a407c839501ce0c62076c2ef0e5502ae0e485730b9102a62a6807d8392378a01dc7470741008601080a9004200ec03e8579000e17ec24880ab05123704373819f034e01bc00c822481571204010803b0af2001c1cc816f0412393c1af80ed0a8e0a340e781df015617f42698193174103b600385fb0a9a39942fa81c91b5a15ec076403b804200ec054c67f04b900ee0038399007605a2048c5c7063500ee0108245004217ec248854d0bea072401d80db1c65008600385fb04ba0a24054857904d617d40e480210442375c18f83e10af217ec247826301da163407584b3074618fa010c5790bba340c2bc81c90b9202442488d3b0bea00840e481a7098231f4137ceb11bc509ae2fd854d03f7354c6c88159863e19ba054c25d0bf60aec0298203041e09ac27685f5012202a413181590c5e15cc3be858f01d90566029819307320562054c00705120ca40ec822903f617ec24084910cca12bc5bc8b85156a0924054863d04ed09ae12e83990bf615346a98d91063e09ac0e1862f0d9d09ae66b81fb0db909865e4833a82b30564764425d800e095e2fd8dc2844301bc006801f00d601c40568d548387001c0b4c2ef02d105e616583990bf6357c2fe86c50d0a123411081c3120a05e457a845e83870ab434286a11a0e139414785bd061e0abc20887d882b3001c19f81c31b6e05620e1c3310ce6119419e416f85e605ba010c021038638ca112c07d0ae2370425082251a45006600c852084ab1b5c2df8188844b05b42bc807d05123704373822501420eac73a857d1aca367a11bc0251b89057e0af82368397182c1974081839602045ff42519e1e2ce2106c4d30419092e48e824b0df9002e2ea8617051e0ea40cd800a849f182442a424d89023b22048c54702cd014e15a80531b720ad40298d95056a014c2fd809111a905be17788dc81230244240839902dd0246029809100a617ec00382d4844f0f2c764405380a60ad472a41758336182c0c4405380a6001c0ba405380a6089c003847f05de2472125c47b1239089e1778227000e1edc18288d2846f093460642278a72089a116c56f0459089e1778226846b066c764422d8a8e18a2113c007042723d40b7c24f0b6617f412586c482d32474482825111e905660038905085623d20a8c2791d91014e15a8e5500a6089c2fd807f02a1054e0b9863482a30bbc0a8822707320ad42e98153045a3364363815882a7089c15a81510732249447a891102a633620a8c2b502ea0ad411b8053042612540b4816f08560542109c227056a08dc1cc82ef09020e8c05a890480a70ad40298e5482c70bd4236880682a30bbc0b14053844e0e6415a829704860544029817585de2492029c2ef09020b2c47a8911040224a41ae83710d3e1a9c26986a90cf213e4029839c82a3089c1cc82b5046a090c11b81a902ea0bbc47e815111d905d61cc899b05de05d41d1890511ea0edc494417582ea11e40f588e680ff0a2403f85c5042501fe03f84f084870a5c2a38b4e846f120c1c84235862e334c31783e50a3108b643a83110f5505660ac87b6817716e405d42278006372a110c0eb17e20e8c523415386ba054a034c0691b95085e17a82da8047008c349401988020062070c0db01c108162308204841b18241d8420b8a6a0882100c8f5076624a20ffcdc9047239aa0fdc5dd0ae6340a0f3c8ef06c223fa0a8c47506b605420f1c5f701f2101c71141df85e619b20a8c5d302a21b142fe85b31c3905463428150811b105c5fa808c839f17942f182e90e61004e48482ed002502262e78088810302046e441cb82e2126c3b241bb85ea142a0d4c70d0d7a0c3c1eb40a399d60afc1ff848301460f6c07341a19672190a0c2c4791d1505ee47d88eb06b6244a0bcc33d0f5505d623c88fe82df11e40b4c169061e0c343cd416990e60c443d441638f4e0c44187887082b318340f1830f10fd05565fa8eb9101105463618616826b001c17982f5107501a60018068825f)))) (q (q (ReplayFast.packedGroup 6 0x18c2002c007070a033c1ef800506b202440d880d10fd500161ef8497000e109c02985cd0b9e15c40028efe801701e4009807d07be004c00385d50dae196c005847701f101f60618009016a07242ee807d09aa17d431840b580f2004c003810701c6038203cc0090186029403c408582e2019404e815680f300240618bf90bb601e403284c91c0d01e60048bf90912001c1d18bf90912116c383852500f2008c05d875080f32fe4244845b0e0e14946c285db000e19ec0d280ed115a066c0b440238bb6069200cc35f082d002e48189910c3a22aa004c0190186004c004800b1bc2124c011824119c6379c18f866f014231e42868db10635008e6f0800701d60e140118d610926040a011cde11ac2001c1c280eb092629142fb80231b22335c0668bdf0962101426d8c8308a5008e6f08007070a37841ef856f045a001c011852519de0fac0784023816a03cc09a400b87de030c00580190012077c0098007004602144fe807901aa06c203ccf0709a60f7c063840d0816052c49740238ae21354249811903c62ffc03c858f004614641d58ccc8233072432540858186006400581df0026001c11283df02ea03cc04281b10baa1b5c32d86d90d16046427085c081db2f540c484d301d9002e00c801300160582042c3650a4e02120b0c3df000e0e1407587591ac2124c584818f01f30d7c0b040f38baa1b5c32d80f30db21a2c6a78178819b05dc1458395080e03e4066400b8032030c3ac806507de0ce418f8bf908b61c1c2928007067609c430d83ab0ae206442bd899b00161ad42cc875113f5063e4f681650fb5040e0c781f280130064237848d1abe004c2578009039e2d7c1ef89fd0222040a0e7c15d08de357c00483df0baa073a00cc0191e0600646f083ee822f07ec08b811114cd07ee58581131505077e04e83ee822b04540888b8c8033038c00c41cf97ee28a2079c91b1166066c21640198032004c07940a38ade028407883cf0321006600c83ee80a7041c029407d800e028c67582bf00fa039a052cc2f051202920e1cc2f02ff0a0c1f04179922e285c4cc88af09a6119a0abc2410101028e241821f014504e60cd81388187030c6f081790266001c0ab8603039e07ec1af8535038612ac35386790d36391c01dc4770075055e0ab80c282f3030c2f88de1000e05fc5f7815708b6070c0fd8179041624420bcc2e701aa26ec1af83f902f212aa0bfc0c30be2001c0bf8bef0912073a0bfc0071c8e001c2ea81df0c1205fc6f289ba83f724b417389cc83bf38d44df41cf920a0b9c4d941c392520b9c4e441bf88ee2a5a09cc52b027106ee1ae82470765030e0038dc280fb030c03e41b19256149c493417982f21a9a0d0c3fd11a20c3c3e6419f9bf621f418188d082eb27dc4fc890311562644269852702e900662fa81c9003106160cd818882f31a2c209416384da16e42dd873309d105462ea8161056209b20a5c189056208aa09acdf1120504662ea86c10dae1a9434381350956046209ac92b1b7a27e208cc9f71b7a249a076c35d07b103861ef805281b70a9c10640c78baa2f546a282b1124d02d62ea86c10d4a341c0b7892680a7024402985d50d821a940488d07016a0d7445440918baa02446a288b6816b066c26f8d8311e502462ea8dff1a8a249a029c35d13bd004e0098053001a007404881af056a014c00980910732067c375870904990246029800701d9014e0638003016a014c04880c708b6087c2ea82ef0232045423c87a911f2052c46240b59caa014c009839901b60bbc05a40db818e02440098c2f014b090414183e10101014e06380910026036c22d821f014a06b402980e1057e33ac07380c307260f82070c2ef02c5029604880c701b6116c10f85d5014a0bbc08c811508da1eac483814b118d036e72a82ef0122031c00983990baa036c05281a9122205e446940db8732087c2418d9d13361b1437986168123031c0018481012102d61d18905035202d2048c09105de004c1cc80e10c120e6400986f302d10246009809105de17543db89190352182430b8697049502462408013073202440dd81508123004c1e283990122246448e8609030a031c00985d50de604d40058ec917e208cc36083ff0cea1ad40c985b512521a9414984e30392090c1ac892d1dea2e3406d8117073e165c1b7857b0655061600983c500261bcc0c2419f85de0bd43f741858732024410941358de60bbc09a41798bca3ada0b7c5d504a905460a8822682d31d444824135923a2444469860b0e51038645880911231031e09a8256814b17dc15f8ceb01ce03e416981c9014502461868234807f1a84342840f082e16f45b5403395b2227a011c58f1a3900662a38b468027004c0018135002739542b9801304ae0a2461780191dca0cec07583990746292470384c909022c82009c2570122395412b80c7002600641cc803f004615e40b44023807e2d3c58080330452038401181c903b213b419483990bf60aec6af848d149a2e1c5bd8249037e30dc32a8277183a02945b08cad15e100fe5a78b01007e023c36d403f893e2d3c580803303920e642fd8e670046309424884a91db600fa063c01304ae006472a82611601004e12b80911caa004c00c821b0ae619a2048c2891ca9004e12b8e550512004c12b80910af203841048224812315cc00983991976) (q (ReplayFast.packedGroup 6 0x34fc00a4049801217c45f7848900cd005e2f88bef000a122409980170be218042928bef0912116c09980050136031c0618049032e016c1fd875b06be03343998b7680b70bac02d409b8be22fbc30085250912116c4cd81a90ea2019e1758904804b00242f88bef0c02001429284890266009415a8193009e019c04d809d8d121a946d5404f800a212200bc0170dd90096004804f1dba009201fc1ff185d009600485f117de180400285250912116c09985d5013a00fc02480250c120d7c0aa86890d0e1a940fc84eb100620b40cc8d4a813b00242f88bef0912116c002884910aa1e4c409882917b618dc08e868302ba197c0868338809f17c4300852517de122422d8005009e031c0248025060e0272063cce7185e372418f8e10809f0014027409d8c121d42027c5f117de1804292848908b61bdc12787511091012602482eb05e2236a024c82f05ce202201fc09d0f0e0b9c3c5402580922012004c0050012009401f82b7056a068c0d585f10bb6013c237408585e226ca03bc5f10c71013e0a780770e0e151405480d9009d01de004803f000a009404285f10c020adc15a81ab0346053c2a7807702b6099a042c2b503460adc2f8848b00fe181403b812d07dd01f60428834807f00fc05a404985ce20aa01fc009004a17c402486010a8a00146c88cd71ace00fc0ac836705d60a44482835f00aa2a740f681e100c619c4548403f90b2204c66b815d17de1804292845b10920d7c01f8b9280b70bc446b4049804a00145fc845b0092031c00287070a4a2fe422d804905d62414718892c8093204c424882906be182c1808150804b0024002805b056e0124012807d0be21c1c301854500fd01f602d8e170012176c02482b7004a001415985f10a9e392403f403385e200ca02dc00900fa016a066c2f111b101f62f886010a8a1494301800500fa031c1758929122206ec37188f480fb01f442c405b8012001402d809181762a8441d405b800a1c1c2928bf908b6024402d80c785d6247202dc5d505d6234c02d87b70183127c0a6409190d61754048881310b220a43058301171a04440b74091865208a42ea881310b21c0c3808829055a182c0e5861919fa2e3434b84b902bd0216173880c80670bac4704011802e004415c80f7005338cc601874e802f0ad415b80df01b231bc7194009810a00240638029002e03340194017818e001404885f117de122c37685f10bb60ad415b851b01be005c637818b08860b4a048c009010a031c014803305e200a40638e17001202142f88bef0e0e151429289c91a0e1a9c34d87e3027d00ce2f88bef08b61c1c2a28525000a00cc42b84d31a0e1a7c35386a90d160244421835f1c42105a048c7070a8a215c29285f10c0621342f4837109f206dc71980dd0b4900ce2f88bef08b61c1c2a28525000a00cc04887230baa03040b1884881830d7c4244091905620d41af80c11a0d00ce0028e170d7e1e342f88bef08b61c1c292828f172500a606380850012024401480cd05e200cc4d7853b08fa0d7c27580c18d4e375415b40338a6e11f402a80331c860d7c4d94033913e00cc1af8e2e805302440428009000a216406d85d508fa00a43fd80c1108e0c240b1402988fa05ac29a80291e321fd206dc82b106e0d7c5708535007719d434b803a812300240428091018d033617889c08123001404882f10be2015445389cd0a7609cc2cd86b50d6e1a8432484e503fa13440db8efe8123216470b80910a6a21aa048c6bf08fa0a3c34b8090818f002405ac0bb0169030e17882eb10dd02ee17882eb11c902d6002883b000a2a8204ec2f105d61e92048c7e3097d02160c982b5000a0f32008c01100ff01fc7478da31c6501fe75882d080fb1754414886710aa214c06d881280f316b43834043961e07d452f40098e0e002402185ad06760cdc0b6831f0145018e5b381f51515014e0f681f114c1010e00487070b5a00242b7833b0bb61f92015c02b0085011619b8de9053e198a004c1df0011010e28184f5150d00ae0f681dd03e22a3a004c009000a0c72004c005026e1d9a002c013000e0014006801b00121c9c132874b0056354437280e701a2010c035800d00de00740368ee90e2606cc0958b0d15f208bc17c8333162100ae009800500121d2c3b7800704ca00ac021c289169500ae00387271dd20c0430587430baa04540b740099bc200145fc80090912023c006809700360a52004c0051bc234ea002c007000a342c00980050012001c015819f051230bc0d0402b800e2fe404281a900ca002e264814c8013001c0048013125e0024002830100262692004c0090ae6001400385db1b0a1c1c5fc814d00ca149422d815d0b62002c015809d197604ec2788193008a010c35340459a0e079c27540438d161a6c25f817a805715cc3f2400b80ca05342b9828904520ca40ec8301055e0c3c6db809d197604ec0e084f1041e080c2f3800114c62c54589802b0492018a004c005000e1bca002c0c300120014022800501860024005831f0c5e028a005c153014607141f382cd0086192c09780fc800b030c00480a500f2001c00980050fda034449740058026030c03c800519a60f7c18980070baa1b5c368865b0cbe26944978289036a0bec0c9821d047a15e403f400580f2004c00480070016033c1c28ceb0bba00142fa81c909aa) (ReplayFast.packedGroup 6 0xa8c0ea81f7000a3a2401c40158936006c30085ed000a181c266800f07ca025404f86f9054230a411c8b52801f025424d8c410db60164366805f18da00540078ea70036181c0c08029003100fe4b782d91245006e00d8dc2807b310400c403397da3774581854b0dea173405c80590d9a032a018c0471b3d00be4bb82e110d100b61de807519f500a6266802907de12840a24029817237742e68ef4804f001440982d910490096481800505b2256200dc0070035008629a852d123d007e0598b5a803b208c16c8810803700140724019828e050c0628030802b001c5d882b88027004c29f811f0a7628aa009c11f0246218a008c81701ea20b2004c383070202542174005801200143bd4009802200242ef8013003e007401e80150346048200ac0050012001c00c80130022007400a8e2b0bae007c01e801b1bb617dc2ef80f7053a03fc63785951bc6110c32284470a4a0cac0648bb10af6008423b87ca804320cc3fb80a710b9004e00885f70012001c2ef8005003a000c00d860317de008400982d30886009405480df0099009600885f700120b4c21c8013000e177c00f851b04b10086004801100420014003801d0006006c3018d33004a15dc25d80a9056a04f4697823e804b00240038e3b003d008600c80110bee002400380050c72006a008c0110bea002400c82b704de073475880be8023002400c8010803f0ad4004401d856e0022008c007000a004400dc63310be0bc44e24011800e17c400882b701ba00a415a40198006002200bc0431081002600480188017195c01740098012001400581330091002600b8051000a28d40048289001600145fc80c908b6121419d815d003a2494180899e802717dc6c7400b80163784027400b803e0014005834100123b740058005003e0d041528013004e00942f88bef08b61f5c00d400b803e0024002804905120cec0058bf8803f00140248009003e0304237401f80a2002414481d28013002400bc5fb009d0036019807c801300840048005001a04cc017400d801a008400f8005005e0024002870717f2009c5f6852508b61aac0648017018e015c01f82eb11da1cd43d8401797da0024063800909320014013805701921aac5f687070bb606b43eb80eb007e005c19d83391a7e3234057862d05d63b6c162802d0f61005e0b98d67008a306c00b403f909e08143c7400d8042007c0108053000a016c017856f00120034617829b01010036004805d004e0014075803f06ce1c1c03185a31a7e1c8421e81250019018e004803f066a0c7c1f680a2807f2fe42ed803e80b7008402983e70011015e42282eb11f9014e002854f0e0e28d2010c02100a3001471b401b87f208ac002801a804b38e44d64021801200840998024804300240028021014a129a010c005124a01440028053004200143838d850a4a281c4fa89dd073628ba029c00903860014028800901d61f5c011848f140a098c4f98a471a9501460048005004e0084491402f805e217a027c00500930084492404385d623ca017c2eb124500960028a34801300144928009000a00861778a34803f00141a1401b8c1226f448a4009800a002471b401392160b9c4da4009800a00246c28861000a004a004c0091bc20066002886100270bac492400d80260062004c07717f2116c3838525000a1aac0648009090a007c138800d0dae1a1c67e801a803f2fe40048485000a0324355845b0676057400ec00d171a287a00dc92100f603544f840098e0e006c10382111bd2306c004846f093e1c1c1038de9183617c416981271d620502004c00517f2116c2578009010e3ac408b401b88de0cec3ac849f1d8e0fba00cc0510f1d005e029804280270e2c17587b0801b175c2ec88fc8013112c3f380d10fce267c50f8a15140e05940c14005801a0024002801310da0bc44e7401581ba00ba006c003001a002400982eb125d00360048005002621b2004c009012e006c2f88005002a000c006813301fa02fa006c0170036003400e82b5035e0adc07487070006023c038806b00de01b40be8e0d02523be405685a30ad1005e30180030be202aa00ac009000a003400f801b0be2176c00b8019026603f45f7860109120dac012801506be00842a2808919350086010808f001a015c04b81050546030c3758062802b002400b80190be22fbc2448025002a354c0274015803217c45f780091aa2005c2448015004b0bac38e4019802e00140048021011e003402b8097003a1c1c00c854503a201e401540199a76002200bc009000a1c12004c5f1001218045f784890266176c00280170a8a004400c8025009e012405d404f826600142f88bef091218042a280110a4a116c02d835f081e1a243528737079a139c26982eb10f1009600285f1001204cc5f784890c02005c2a2801100ce0062008c011056e01fc0d182b4803300240028017003202442f8860117de176c01280498aee335c01fc4c90c2500962a2852508b6176c012849b1a0100961af808d0d121a945ae880d16ee1fe200cc5f117de122402740178be20024300852517de122422d8025002e0adc06782b5032600fc04e8018807f000c0424017816a002401280170092176c01f801480b70fec1fc82eb120d005600b85f10c0214945f7848908b604cc1af808d0d1205343528499099213ac1b3833b03e2))) (q (ReplayFast.packedGroup 6 0x16a42a7403f800a25c41738005128a002c2a5803f0266001400b8489008a258a01fc00512f100d6007803d00720b9c00289450016149401f800512e224d4445860b006900fe2ed800519a60194313877912e2254449a860b060207aa01ec037004d00e600288c2806f0b8400282eb118500d61868034806317a42f5881e8057000c00b8bf91186005c01f803903ca33dc5fc891101ea0dc42358eed16863b2c58d401f800624b200bc01f002e2fbc2e6802b01de1e8a015c043003e33dc5fc803105b200aa018c043003e005c155803917f200c410f80eb006e25b2018c043003e00e40f28cf717f200c201bcb1906be3912018c2ab011612bc58f8dbb05b20e0401b8b908057257c2308956803f0bac3038bf905b2011a00bc04317f20b644bc82d90556181c5fc854b003e00f46c882910aee005c023802b008208dc01840478a96209201ec1e50c0e2fe42a5801f05b20aac0d6803d008e00ac41240478b5a181a021c2d9007e2fe44b884d300860d64303852509c633dc4b186a70cf211ac5ca4043807e2fbc2e68cf717f20b644b18971008625ac07780458416256a021c02f12a2082c0de895a807f00fc0f28bf905b225d201fc00303ca24a201cc1e5019e0adc01c8043125100e667b803f0072033c0a4401f80c2007c19d403f807e033c0218bef056e17340f28cf706e224141118425123a12bc2258e6908c62e42021c2d9007100f6129803c807f035401c80cf056e33dc4888043123a00fc40983f9124a06e43b68dee807f33dc01f89108087033c15b8409043e0e8a01fcb03125a082c492403d9b020cda01ccbef019e0adc5fc88c30bb233dc4b185cd007a1f1406b830f12b6088c63e842512d625440ed835900720ed409884bc807b2fbc06782b717f2230c2e68e5f01aa256a01cc4a512cd00de4b9837112bd00960898024806b134c0c240018a960002019c47d08ee27ba017c52b037500b60028e0e805314b45ca40258a6a08c200dc9ef06be06fa00ccd9b1b660eca00bc18d180e08f2008c01b002e000c0084017800e24ba009c00b05b2004a000c6010b961cbc00080050dea0c6c05b803307e1004e000891d000e002c00082dd05c2000c418400b800200144b5800d0016003e0028dcb12f5002e00289710e5e25d4006800b1186003c4bc85270c0217bc4b180011b4e06ec7818950801f001400486010bde258c2f0872f12ea059c445852b037604e44a8857b0aea33ba006c0030011002e00288c305d6009a004c005128a0b9c17888c3000e2092000c00d0002121c002800f0e7a0004243800d001e006c008862f0016001400b86cd00b233ac01a8385004a00240d28a4306be00fa004c001090e0034007801b002218bc3668ceb004a11dc0058c4100260e1402c80350012001400c835b00e62c641e1801d899a019200bc001090e0034007801b002218bc0058005003a005c0328cd30512086410d8187033a071c0d385f3014212b41bd84cd01f500760008487001a006c008817f066e086413483e0802f00141e18009010600640398013002e33ac087811b180a294200cc0051bea23ca00bc005002633ac2418c0514ae042c56d4013870a1a42008c005042e230400282170039003600084870006006a000c00d000600040078e53000a003c000897a801f0014034400980120b6417182e10f6a001c3c84009800a1f0c17782f50f42001c3c44001801a002c00281810e5e000c075800f00021f043de87bb0f420dc406a8eed163a14ac3df4001801e00144b180050e5e003c4ba8005001a1cbc001800b030203ac0078011001200041b88eed163a14b44bc4009800a06040068003001e0044397800b01d6004c45f88bd0ffe14c41b88055163a00245344013800a0bac412400182ce002c00180eb000a0a5c37a83e7188200240008881110a220c443835b06e21e6458b401181a6034445d400187ce00040398949129a0dc458e852b1295003e16c800d000624440c0800d00060b6448282d9001a000c397800f06e224a2007c3f901ea002c0c0800d0006181c22d86010bc20b6421a868f0d0a1ce43d68d4d1b361f5a006c00b000a006c30381810c0217b422d85e1001a001c00782dd05c21e2c41688351056004439c837107f207ba007c00d000e001441282f1128900360068005001e0b9c461400f800a2512006c2d905ba1e9446b88d911c20fe439c80f506e207ba005c00f0036004c049800d0db6121c0028101001618042f683830c0e13340ca8015000e39e4025801700320bc440f852d0712167c4104019902e14c449f401785ba0b8441a852d0712167c41b4015802a001446182dd11c9005600282d905ce2512006c00f0036121c00280130202024c3008607099a17b415a801505ca003402f853103290056007801b056a181c26681810936005401e821a802b003c00d86010026024c00585ed0b96096c14284571a3a0fca009c00b001e006c3038601099a126c66e801300da30ec2e14013828600dc058802c801f339c617825f1aa2002c05e80a08017026404f809507c20054005867f0101002e00a8005185e027c04c8003042e087c22d827107ca0f840078017005e002c222835d0b361adc33b8d6f0741003e00a800502e2003c1f284870e5e04040098194802b003c1f2809f012a001400d84870476040430085ed002a) (q (ReplayFast.packedGroup 4 0x2494007800500160b641718011007a361400d89050c0624a4488802f1e0623d2007c00b05b20b8c008803d1b0a0082002c00b05b200dc409801300160b641718011123a04cc16e80050a961524007801711c6237c46c846b06e203d400c820b11ad0066244870f1dda2d0a00bc01700160b6417180110046247200bc00b05b20b8c008891d00561224009800f0a4a04cc00b890b11fa0e6c476401780160b641718011123a122422d800f0026152c09984d3002e006447b88e9004a1cea00cc20b0052239a00bc901121e0064478400f8026002c16c82e300221524494400b806e009c005800f0a92005c002897480372b841af803a802f00e4173800f002e010401a4017807e003c2768039006e001400d8133002e205440c881b00621ce41fc868308e2134c40e401785ce00b400b845b0266001400e893312ba25542f483710e720fe4341868d086a042431b8964803b0b9c016801708b603440058525000a134c019893103ae066c00e888280670d7c0f48dde803700fc01c800b0a4a001401989ef12d2134c1af81e9003500ce019830f0bb205940ed8b8c805b0104099800b000a00b449d89390a962504105893c80830014244802b128900a61ae83b31c8200a201fc00f0bb613b401c800b006e001401a803f01221e24617849b0c26) (ReplayFast.packedGroup 1 0x2000c002800710760b74004400585c20034000c00b05b20b8c0088005007a000400a400580160b6416e88e500160b6400f800b05b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21065 : (runProg 6 (evenMask 217) (s21065,get4 s21065 0) p21065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21065 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5074 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z999,(R (R (R Z5795 u63 63) u109 109) u127 127),Z999,Z999⟩,(R u121 Z2117 121),(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z296,Z5211,Z296,Z296⟩,⟨Z1212,Z6789,Z1212,Z1212⟩,(R u36 (R u12 Z2262 12) 36),Z3675⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5379,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u62 Z1507 62),Z7068,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2644,(R (R Z4185 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5515 u93 93) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),Z7701,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2850 u63 63),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5099,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u53 53),Z5845,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2183,Z3384⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5241 u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1232,Z6837,Z1232,Z1232⟩,(R u126 Z2394 126),Z3776⟩,⟨⟨Z621,(R Z5405 u114 114),Z621,Z621⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z7168,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,Z2664,(R Z4290 u114 114)⟩,⟨⟨Z892,(R (R (R Z5580 u63 63) u93 93) u127 127),Z892,Z892⟩,(R (R u36 Z1844 36) u40 40),(R u104 Z2910 104),Z4937⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5146,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),Z6031,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2224,Z3501⟩,⟨⟨(R u1 Z398 1),Z5325,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),Z6887,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u104 Z2485 104),Z3840⟩,⟨⟨(R Z701 u94 94),Z5440,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),Z7270,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u36 Z2686 36),Z4362⟩,⟨⟨Z943,(R (R Z5637 u63 63) u127 127),Z943,Z943⟩,Z1977,(R u57 Z2947 57),Z4961⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z5182 u63 63) u114 114) u127 127),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u71 Z1165 71),Z6737,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u12 Z2246 12),Z3609⟩,⟨⟨Z484,Z5347,Z484,Z484⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6923,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,Z2576,Z4064⟩,⟨⟨(R u12 Z769 12),Z5479,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1729,Z7484,Z1729,Z1729⟩,(R u117 Z2761 117),Z4616⟩,⟨⟨(R u28 Z975 28),Z5750,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u104 Z2058 104),Z3018,(R Z5031 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5080 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,Z5809,Z1006,Z1006⟩,Z2136,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z306 7),Z5220,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1219,Z6795,Z1219,Z1219⟩,Z2280,Z3712⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5383,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u62 Z1515 62),Z7078,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2649,Z4192⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1821 36),Z7774,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u117 Z2855 117),Z4906⟩⟩,⟨⟨⟨Z35,(R (R (R Z5114 u63 63) u93 93) u127 127),Z35,Z35⟩,⟨Z1076,(R (R Z5852 u63 63) u127 127),Z1076,Z1076⟩,Z2188,Z3390⟩,⟨⟨(R u7 Z340 7),Z5266,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),Z6861,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2426 u63 63),Z3784⟩,⟨⟨Z652,(R (R Z5411 u63 63) u127 127),Z652,Z652⟩,⟨Z1606,Z7193,Z1606,Z1606⟩,Z2668,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z904,Z5606,Z904,Z904⟩,(R Z1897 u53 53),Z2917,Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5156 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z6162,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2233,Z3510⟩,⟨⟨(R u65 Z424 65),(R (R Z5332 u93 93) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z6892,Z1386,Z1386⟩,Z2493,Z3861⟩,⟨⟨(R u7 Z707 7),Z5455,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z7288,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2701,(R Z4380 u93 93)⟩,⟨⟨Z952,(R (R Z5646 u63 63) u127 127),Z952,Z952⟩,(R u7 Z1995 7),(R u121 Z2952 121),(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5190,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z6746,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u36 Z2250 36),Z3620⟩,⟨⟨(R Z488 u76 76),Z5364,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1407 28),Z6933,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R Z2585 u54 54),Z4126⟩,⟨⟨Z774,(R Z5488 u114 114),Z774,Z774⟩,⟨(R (R Z1761 u100 100) u114 114),Z7584,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R u117 Z2769 117) u125 125),(R Z4644 u109 109)⟩,⟨⟨(R u28 Z979 28),Z5759,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u104 Z2071 104),(R u57 Z3032 57),(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5086,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1015,(R (R Z5816 u63 63) u127 127),Z1015,Z1015⟩,(R Z2159 u46 46),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z319 71),(R Z5225 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,Z6810,Z1223,Z1223⟩,(R (R Z2293 u76 76) u100 100),Z3722⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z5389 u63 63) u127 127),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u62 Z1520 62),Z7086,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2656,Z4246⟩,⟨⟨(R u65 Z856 65),(R Z5549 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1828 36),Z7827,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2876 u127 127),Z4919⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5120,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5860 u114 114),Z1103,Z1103⟩,Z2207,Z3446⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u28 Z1302 28),Z6868,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3824⟩,⟨⟨Z663,(R Z5421 u93 93),Z663,Z663⟩,⟨(R u28 Z1623 28),Z7199,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u36 Z2676 36),Z4330⟩,⟨⟨(R Z914 u114 114),Z5615,(R Z914 u114 114),(R Z914 u114 114)⟩,(R Z1919 u109 109),(R u57 Z2933 57),(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5163,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),Z6714,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2237,Z3545⟩,⟨⟨(R u12 Z452 12),(R Z5338 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1390 u89 89) u92 92),Z6897,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2507,Z3873⟩,⟨⟨(R u7 Z716 7),(R (R Z5463 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z7300,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2716 u100 100) u114 114),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z966,Z5712,Z966,Z966⟩,(R u104 (R u71 Z2010 71) 104),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5197,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z6757,Z1182,Z1182⟩,Z2254,Z3649⟩,⟨⟨(R u12 Z499 12),Z5370,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z7032,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2620,Z4150⟩,⟨⟨Z800,(R (R (R Z5498 u63 63) u114 114) u127 127),Z800,Z800⟩,⟨(R u36 Z1773 36),Z7602,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u28 Z984 28),(R Z5776 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u104 (R Z2078 u100 100) 104),(R u121 Z3048 121),(R Z5059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5092,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1021 u92 92),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2166,Z3335⟩,⟨⟨(R u71 Z326 71),(R Z5232 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1227,Z6816,Z1227,Z1227⟩,(R u126 Z2388 126),Z3760⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R Z1577 u63 63),Z7148,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2660,(R Z4260 u93 93)⟩,⟨⟨Z879,(R (R Z5564 u93 93) u109 109),Z879,Z879⟩,(R u36 Z1838 36),(R (R Z2900 u54 54) u64 64),Z4924⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5125,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,(R (R Z5868 u63 63) u127 127),Z1118,Z1118⟩,Z2219,Z3458⟩,⟨⟨(R u71 Z368 71),(R (R Z5312 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6880,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3829⟩,⟨⟨Z691,Z5433,Z691,Z691⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7235,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u36 Z2680 36),Z4344⟩,⟨⟨Z926,Z5623,Z926,Z926⟩,(R u104 Z1953 104),(R u57 Z2942 57),Z4955⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5177 u63 63) u127 127),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1149 7),Z6731,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2241,Z3550⟩,⟨⟨Z472,Z5343,Z472,Z472⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6901,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R u121 Z2548 121),Z3877⟩,⟨⟨(R u7 Z723 7),Z5471,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z7457,Z1712,Z1712⟩,(R u117 Z2748 117),Z4570⟩,⟨⟨Z970,(R Z5740 u114 114),Z970,Z970⟩,(R u71 Z2019 71),(R u62 (R u57 Z2972 57) 62),Z5016⟩⟩,⟨⟨⟨Z288,Z5203,Z288,Z288⟩,⟨Z1204,Z6764,Z1204,Z1204⟩,(R u12 Z2258 12),Z3658⟩,⟨⟨Z535,(R Z5374 u109 109),Z535,Z535⟩,⟨Z1461,Z7054,Z1461,Z1461⟩,Z2637,(R Z4166 u114 114)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5507 u63 63) u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1805,Z7627,Z1805,Z1805⟩,(R u126 Z2818 126),(R Z4688 u114 114)⟩,⟨⟨Z989,Z5786,Z989,Z989⟩,(R u57 Z2086 57),(R Z3069 u127 127),Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5075,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1000,Z5800,Z1000,Z1000⟩,(R u121 Z2119 121),(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z297,Z5212,Z297,Z297⟩,⟨Z1213,Z6790,Z1213,Z1213⟩,Z2269,Z3707⟩,⟨⟨(R u12 Z547 12),Z5380,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u62 Z1509 62),Z7069,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2645,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5516 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),Z7703,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2851 u53 53) u63 63),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u53 53),(R (R Z5846 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2185,Z3385⟩,⟨⟨Z334,Z5242,Z334,Z334⟩,⟨Z1233,Z6852,Z1233,Z1233⟩,Z2401,Z3778⟩,⟨⟨Z625,(R Z5406 u114 114),Z625,Z625⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z7173,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,Z2665,(R Z4292 u114 114)⟩,⟨⟨Z895,(R Z5584 u93 93),Z895,Z895⟩,Z1871,Z2911,(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5150,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),Z6138,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2225,Z3503⟩,⟨⟨(R u65 Z415 65),(R (R Z5326 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6888,Z1358,Z1358⟩,Z2487,Z3854⟩,⟨⟨(R Z702 u94 94),Z5441,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1672 1),Z7274,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2688,Z4364⟩,⟨⟨Z945,(R Z5638 u114 114),Z945,Z945⟩,(R u7 Z1990 7),(R u57 Z2948 57),Z4964⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5184,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z6740,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u36 Z2247 36),Z3610⟩,⟨⟨Z485,Z5349,Z485,Z485⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6924,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R Z2581 u54 54),Z4114⟩,⟨⟨(R u12 Z770 12),(R (R Z5480 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1743,Z7490,Z1743,Z1743⟩,(R u117 Z2764 117),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z976,(R (R Z5752 u63 63) u127 127),Z976,Z976⟩,(R u104 Z2059 104),(R u57 Z3020 57),(R (R Z5041 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5082 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,(R (R Z5810 u63 63) u127 127),Z1008,Z1008⟩,Z2145,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z315 7),(R (R Z5221 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1220,Z6798,Z1220,Z1220⟩,(R (R Z2290 u76 76) u100 100),Z3713⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5384 u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u62 Z1516 62),Z7079,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2651,Z4196⟩,⟨⟨(R u65 Z847 65),(R Z5532 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1822 36),Z7799,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2858,Z4908⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5117,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5854 u114 114),Z1077,Z1077⟩,Z2189,Z3425⟩,⟨⟨(R u7 Z342 7),Z5275,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z6865,Z1288,Z1288⟩,(R Z2427 u63 63),Z3800⟩,⟨⟨Z653,Z5415,Z653,Z653⟩,⟨(R u28 Z1611 28),Z7194,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u36 Z2669 36),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z907,Z5608,Z907,Z907⟩,(R u117 Z1900 117),(R u104 Z2920 104),Z4943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5157 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z6370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2234,Z3517⟩,⟨⟨(R u65 Z428 65),(R Z5333 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,Z6893,Z1387,Z1387⟩,(R u104 Z2495 104),Z3863⟩,⟨⟨(R u7 Z710 7),(R Z5458 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z7293,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2710,(R Z4416 u93 93)⟩,⟨⟨Z958,Z5650,Z958,Z958⟩,(R u7 Z1996 7),(R u121 Z2955 121),(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5191 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z6749,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u36 (R u12 Z2251 12) 36),Z3644⟩,⟨⟨(R Z489 u76 76),Z5366,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6938,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,(R Z2586 u54 54),Z4128⟩,⟨⟨(R u12 Z777 12),(R (R Z5493 u63 63) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7585,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R u117 Z2770 117) u125 125),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z980,(R (R Z5760 u63 63) u127 127),Z980,Z980⟩,(R u104 Z2072 104),(R u57 Z3034 57),Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5087 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1017 u92 92),(R (R Z5825 u109 109) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2160,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z5227 u93 93) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,Z6811,Z1224,Z1224⟩,(R (R Z2294 u76 76) u100 100),Z3754⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5390 u109 109),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1553,Z7099,Z1553,Z1553⟩,Z2657,Z4248⟩,⟨⟨Z864,(R (R (R Z5550 u63 63) u93 93) u127 127),Z864,Z864⟩,⟨(R u36 Z1832 36),Z7828,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2878,(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5121 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1106,Z1106⟩,Z2210,Z3451⟩,⟨⟨(R u71 Z365 71),Z5296,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1313,Z6870,Z1313,Z1313⟩,(R (R Z2452 u79 79) u127 127),Z3825⟩,⟨⟨(R Z675 u46 46),(R (R Z5425 u93 93) u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1640,Z7200,Z1640,Z1640⟩,Z2677,Z4332⟩,⟨⟨(R Z915 u114 114),(R (R Z5616 u63 63) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,Z1924,(R u57 Z2938 57),Z4949⟩⟩,⟨⟨⟨Z141,(R (R Z5164 u63 63) u127 127),Z141,Z141⟩,⟨(R u7 Z1145 7),Z6715,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2238,Z3546⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1391 u89 89) u92 92),Z6898,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u57 Z2509 57),Z3874⟩,⟨⟨(R u7 Z719 7),Z5464,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z7329,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2717 u100 100),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z967,Z5715,Z967,Z967⟩,(R u104 (R u71 Z2012 71) 104),(R u62 (R u57 Z2966 57) 62),Z5012⟩⟩,⟨⟨⟨Z267,Z5198,Z267,Z267⟩,⟨Z1195,Z6760,Z1195,Z1195⟩,(R u12 Z2255 12),Z3651⟩,⟨⟨(R u12 Z500 12),Z5371,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z7037,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,Z2623,Z4154⟩,⟨⟨Z804,Z5500,Z804,Z804⟩,⟨Z1791,Z7608,Z1791,Z1791⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u28 Z985 28),(R Z5777 u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,(R u104 (R Z2079 u100 100) 104),(R u121 Z3058 121),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5093,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1022 u92 92),(R (R (R Z5836 u63 63) u109 109) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2175,Z3337⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,Z6817,Z1228,Z1228⟩,(R u126 Z2390 126),Z3762⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5401,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1578 u63 63),Z7154,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2661,Z4264⟩,⟨⟨Z882,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z882,Z882⟩,(R (R u36 Z1839 36) u40 40),(R (R (R Z2904 u40 40) u54 54) u64 64),Z4927⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5126 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R (R Z5872 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2220,Z3489⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5317,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1341,Z6884,Z1341,Z1341⟩,(R (R Z2477 u46 46) u64 64),Z3830⟩,⟨⟨Z693,Z5434,Z693,Z693⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7261,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u36 Z2682 36),(R Z4346 u114 114)⟩,⟨⟨Z938,(R (R Z5624 u63 63) u127 127),Z938,Z938⟩,(R u104 Z1962 104),(R u57 Z2943 57),Z4956⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5178 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u71 Z1158 71),Z6732,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2242,Z3566⟩,⟨⟨Z473,(R Z5344 u109 109),Z473,Z473⟩,⟨(R u28 Z1398 28),Z6913,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u121 (R u117 Z2550 117) 121),Z3878⟩,⟨⟨(R u7 Z725 7),(R (R Z5472 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),Z7461,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u117 Z2755 117),Z4582⟩,⟨⟨Z971,(R Z5741 u114 114),Z971,Z971⟩,(R u71 Z2021 71),(R u126 (R u121 Z2992 121) 126),Z5019⟩⟩,⟨⟨⟨Z289,Z5205,Z289,Z289⟩,⟨Z1205,Z6784,Z1205,Z1205⟩,(R u36 Z2259 36),Z3663⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5375,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1469,Z7055,Z1469,Z1469⟩,Z2640,(R Z4168 u114 114)⟩,⟨⟨(R Z808 u79 79),(R (R Z5508 u63 63) u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1808,Z7628,Z1808,Z1808⟩,Z2825,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨(R u28 Z990 28),(R (R Z5787 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u57 Z2089 57),Z3071,Z5070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5078,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1002,(R Z5805 u114 114),Z1002,Z1002⟩,(R u121 Z2123 121),(R Z3121 u92 92)⟩,⟨⟨(R u7 Z304 7),Z5213,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1215,Z6791,Z1215,Z1215⟩,Z2271,Z3708⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5381 u63 63) u127 127),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u62 Z1510 62),Z7074,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2646,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5518 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,Z7727,Z1817,Z1817⟩,(R u117 Z2852 117),Z4904⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5101 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z5850,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2186,Z3386⟩,⟨⟨(R u7 Z337 7),Z5244,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1234,Z6856,Z1234,Z1234⟩,Z2402,Z3780⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z5407 u63 63) u114 114) u127 127),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1604 u79 79) u127 127),Z7185,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2666,Z4306⟩,⟨⟨Z901,(R (R (R Z5586 u63 63) u93 93) u127 127),Z901,Z901⟩,(R Z1894 u53 53),(R u104 Z2914 104),Z4939⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5151 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z6154,Z1129,Z1129⟩,Z2226,Z3505⟩,⟨⟨(R u65 Z418 65),(R Z5330 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z6889,Z1384,Z1384⟩,(R u104 Z2489 104),Z3859⟩,⟨⟨(R Z703 u94 94),(R (R Z5442 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),Z7275,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2697,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z948,(R Z5641 u114 114),Z948,Z948⟩,(R u7 Z1992 7),(R u121 Z2949 121),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5185,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z6744,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2248,Z3611⟩,⟨⟨Z486,(R (R Z5351 u63 63) u127 127),Z486,Z486⟩,⟨(R u28 Z1405 28),Z6925,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2582 u54 54),Z4116⟩,⟨⟨(R u12 Z771 12),(R (R Z5482 u109 109) u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1756,Z7499,Z1756,Z1756⟩,(R (R u117 Z2766 117) u125 125),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z977,Z5754,Z977,Z977⟩,(R u104 Z2064 104),(R u57 Z3021 57),(R Z5044 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5083,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,Z5814,Z1009,Z1009⟩,Z2151,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z317 7),(R Z5222 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1221,Z6804,Z1221,Z1221⟩,(R Z2291 u76 76),Z3716⟩,⟨⟨(R u12 Z555 12),Z5385,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 Z1518 62),Z7083,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2652,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5540 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1826 36),Z7801,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u117 Z2863 117),Z4914⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5118,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5855 u114 114),Z1079,Z1079⟩,Z2194,Z3427⟩,⟨⟨(R u71 Z361 71),(R (R Z5276 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1299 28),Z6866,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2432,Z3822⟩,⟨⟨Z654,(R (R Z5416 u63 63) u127 127),Z654,Z654⟩,⟨(R u28 Z1612 28),Z7195,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u36 Z2672 36),Z4320⟩,⟨⟨(R Z912 u114 114),(R Z5611 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,(R u117 Z1903 117),(R u104 Z2923 104),(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z6694,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2235,Z3519⟩,⟨⟨(R Z436 u89 89),(R (R Z5334 u93 93) u114 114),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1388 u89 89) u92 92),Z6894,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u104 Z2498 104),Z3866⟩,⟨⟨(R u7 Z713 7),Z5459,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z7294,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2713 u100 100) u114 114),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨Z961,(R (R Z5651 u63 63) u127 127),Z961,Z961⟩,(R u7 Z1997 7),(R u121 Z2956 121),(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5192 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z6755,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u12 Z2252 12),Z3645⟩,⟨⟨(R Z490 u76 76),(R Z5367 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1409 28),Z6939,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2613,Z4130⟩,⟨⟨Z798,(R Z5496 u114 114),Z798,Z798⟩,⟨(R (R Z1764 u100 100) u114 114),Z7586,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R u117 Z2771 117) u125 125),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u28 Z981 28),Z5772,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u104 Z2076 104),(R u121 Z3046 121),(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5088 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1018 u92 92),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2161 u46 46),Z3326⟩,⟨⟨(R u71 Z322 71),(R (R Z5229 u93 93) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1225,Z6814,Z1225,Z1225⟩,Z2310,Z3756⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z5391 u109 109) u114 114),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1554,Z7120,Z1554,Z1554⟩,Z2658,Z4254⟩,⟨⟨Z875,(R (R (R Z5558 u63 63) u93 93) u127 127),Z875,Z875⟩,(R u36 Z1833 36),Z2885,Z4921⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5122,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1114,Z1114⟩,Z2213,Z3452⟩,⟨⟨(R u71 Z366 71),(R Z5300 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z6878,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3827⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7223,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u36 Z2678 36),Z4334⟩,⟨⟨(R Z916 u114 114),(R Z5619 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),(R u57 Z2939 57),Z4950⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u7 Z1146 7),Z6716,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2239,Z3547⟩,⟨⟨(R u12 Z456 12),Z5341,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 Z1395 28),Z6899,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u121 (R u117 Z2544 117) 121),Z3875⟩,⟨⟨(R u7 Z720 7),(R Z5467 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z7415,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2718 u100 100) u114 114),Z4546⟩,⟨⟨Z968,(R Z5730 u109 109),Z968,Z968⟩,(R u104 (R u71 Z2013 71) 104),(R u62 (R u57 Z2970 57) 62),Z5014⟩⟩,⟨⟨⟨Z268,Z5199,Z268,Z268⟩,⟨Z1197,Z6761,Z1197,Z1197⟩,(R u36 Z2256 36),Z3653⟩,⟨⟨(R u12 Z503 12),(R (R Z5372 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z7038,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,Z2632,(R Z4158 u109 109)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5502 u63 63) u127 127),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1802,Z7614,Z1802,Z1802⟩,(R u126 Z2812 126),(R Z4674 u114 114)⟩,⟨⟨(R u28 Z987 28),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u104 (R Z2081 u100 100) 104),(R u121 Z3059 121),Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5096 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1023,Z1023⟩,Z2177,Z3373⟩,⟨⟨(R u71 Z329 71),Z5236,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1230,Z6831,Z1230,Z1230⟩,(R u126 Z2391 126),Z3763⟩,⟨⟨Z609,(R (R Z5402 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1579 u63 63),Z7156,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2662,Z4276⟩,⟨⟨Z887,(R Z5570 u93 93),Z887,Z887⟩,(R u36 Z1842 36),Z2905,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5138,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),Z6029,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2222,Z3498⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5318,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u28 Z1346 28),Z6885,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3831⟩,⟨⟨Z696,(R Z5437 u114 114),Z696,Z696⟩,⟨Z1659,Z7262,Z1659,Z1659⟩,(R u36 Z2683 36),(R Z4348 u114 114)⟩,⟨⟨Z940,(R (R Z5626 u109 109) u114 114),Z940,Z940⟩,(R u104 Z1966 104),(R u57 Z2945 57),Z4957⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5180 u114 114),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u71 Z1161 71),Z6733,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u36 Z2244 36),Z3568⟩,⟨⟨Z476,Z5345,Z476,Z476⟩,⟨(R u28 (R u12 Z1400 12) 28),Z6918,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,(R u121 (R u117 Z2551 117) 121),Z3879⟩,⟨⟨Z758,(R Z5475 u114 114),Z758,Z758⟩,⟨(R u36 Z1724 36),Z7467,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u117 Z2757 117),Z4584⟩,⟨⟨(R u28 Z972 28),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2022 71),(R u126 (R u121 Z2997 121) 126),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5206,Z293,Z293⟩,⟨Z1207,Z6785,Z1207,Z1207⟩,(R u36 (R u12 Z2260 12) 36),Z3665⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5376 u114 114),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1470,Z7060,Z1470,Z1470⟩,Z2642,Z4170⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5510 u93 93),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1813 u100 100),Z7658,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2848 u53 53),Z4704⟩,⟨⟨Z993,(R (R Z5788 u63 63) u127 127),Z993,Z993⟩,(R u57 Z2095 57),(R Z3092 u64 64),(R (R Z5072 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5079,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1003,Z1003⟩,(R u121 Z2125 121),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z305 7),Z5217,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1217,Z6793,Z1217,Z1217⟩,Z2274,Z3710⟩,⟨⟨(R u12 Z551 12),(R Z5382 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 Z1513 62),Z7075,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2647,Z4190⟩,⟨⟨(R u65 Z840 65),(R Z5519 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1820 36),Z7728,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u117 Z2854 117),Z4905⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5102 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),(R (R Z5851 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2187,Z3388⟩,⟨⟨(R u7 Z339 7),(R (R Z5246 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z6859,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2425 u63 63),Z3782⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z5410,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z7189,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2667,Z4308⟩,⟨⟨Z902,Z5598,Z902,Z902⟩,(R Z1895 u53 53),(R u104 Z2916 104),Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5154,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z6155,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2230,Z3506⟩,⟨⟨(R u65 Z422 65),(R Z5331 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,Z6890,Z1385,Z1385⟩,(R u104 Z2491 104),Z3860⟩,⟨⟨(R Z704 u94 94),Z5454,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),Z7287,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2699,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z950,(R (R (R Z5642 u63 63) u114 114) u127 127),Z950,Z950⟩,(R u7 Z1993 7),(R u121 Z2951 121),(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5186 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z6745,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u12 Z2249 12),Z3613⟩,⟨⟨(R Z487 u76 76),Z5363,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6932,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,Z2584,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z773,(R (R (R Z5487 u63 63) u109 109) u127 127),Z773,Z773⟩,⟨(R (R Z1759 u100 100) u114 114),Z7514,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R (R u117 Z2767 117) u125 125),(R Z4642 u109 109)⟩,⟨⟨(R u28 Z978 28),Z5756,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u104 Z2070 104),(R u57 Z3022 57),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5085,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1012,(R (R Z5815 u63 63) u127 127),Z1012,Z1012⟩,(R Z2157 u46 46),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z5224 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z6807,Z1222,Z1222⟩,(R (R Z2292 u76 76) u100 100),Z3718⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5387,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u62 Z1519 62),Z7084,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2655,(R Z4230 u114 114)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1827 36),Z7813,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u117 Z2864 117),(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5119 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1082,Z1082⟩,Z2198,Z3428⟩,⟨⟨(R u71 Z363 71),(R Z5290 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1300 28),Z6867,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3823⟩,⟨⟨Z657,(R (R Z5417 u63 63) u127 127),Z657,Z657⟩,⟨Z1614,Z7198,Z1614,Z1614⟩,(R u36 Z2674 36),Z4328⟩,⟨⟨(R Z913 u114 114),Z5614,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u117 Z1909 117),(R Z2926 u128 128),Z4945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5159 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z6713,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2236,Z3525⟩,⟨⟨Z440,(R Z5337 u93 93),Z440,Z440⟩,⟨(R (R Z1389 u89 89) u92 92),Z6895,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R Z2503 u128 128),Z3868⟩,⟨⟨(R u7 Z714 7),Z5462,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z7299,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2715 u100 100) u114 114),Z4464⟩,⟨⟨Z964,(R (R Z5652 u63 63) u127 127),Z964,Z964⟩,(R u104 (R u71 Z2007 71) 104),(R u121 Z2961 121),(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5195,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,Z6756,Z1177,Z1177⟩,(R u36 Z2253 36),Z3647⟩,⟨⟨(R Z492 u76 76),Z5368,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z7007,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2619,Z4138⟩,⟨⟨Z799,(R Z5497 u114 114),Z799,Z799⟩,⟨Z1765,Z7601,Z1765,Z1765⟩,(R u126 (R u117 Z2800 117) 126),Z4668⟩,⟨⟨Z982,(R (R Z5773 u63 63) u127 127),Z982,Z982⟩,(R u104 (R Z2077 u100 100) 104),(R u121 Z3047 121),Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5089,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1020 u92 92),(R Z5830 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z2162 u46 46),Z3331⟩,⟨⟨(R u71 Z325 71),(R Z5230 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1226,Z6815,Z1226,Z1226⟩,(R u126 Z2386 126),Z3759⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5395 u109 109),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1574,Z7145,Z1574,Z1574⟩,Z2659,Z4256⟩,⟨⟨Z877,(R (R (R Z5560 u93 93) u109 109) u114 114),Z877,Z877⟩,(R u36 Z1834 36),(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5124,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,Z5866,Z1115,Z1115⟩,Z2217,Z3454⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5305,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z6879,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,Z2454,Z3828⟩,⟨⟨(R Z677 u46 46),Z5432,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7224,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2679,(R Z4340 u109 109)⟩,⟨⟨Z917,Z5620,Z917,Z917⟩,(R u104 Z1951 104),(R u57 Z2940 57),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5173,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1148 7),Z6727,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2240,Z3548⟩,⟨⟨Z459,Z5342,Z459,Z459⟩,⟨(R u28 Z1396 28),Z6900,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨(R u7 Z722 7),Z5470,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z7440,Z1706,Z1706⟩,(R u117 Z2746 117),Z4548⟩,⟨⟨Z969,(R Z5738 u114 114),Z969,Z969⟩,(R u71 Z2016 71),(R u62 (R u57 Z2971 57) 62),(R Z5015 u114 114)⟩⟩,⟨⟨⟨Z287,(R Z5202 u114 114),Z287,Z287⟩,⟨Z1203,Z6762,Z1203,Z1203⟩,(R u36 (R u12 Z2257 12) 36),Z3654⟩,⟨⟨Z519,Z5373,Z519,Z519⟩,⟨Z1449,Z7049,Z1449,Z1449⟩,Z2634,Z4162⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5506,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1803,Z7615,Z1803,Z1803⟩,(R u126 Z2813 126),(R Z4686 u114 114)⟩,⟨⟨(R u28 Z988 28),Z5781,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u104 (R Z2082 u100 100) 104),(R u121 Z3060 121),(R Z5067 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5097,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1044,Z1044⟩,Z2180,Z3382⟩,⟨⟨(R u71 Z332 71),Z5237,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1231,Z6835,Z1231,Z1231⟩,(R u126 Z2393 126),Z3775⟩,⟨⟨Z615,(R Z5403 u114 114),Z615,Z615⟩,⟨Z1584,Z7167,Z1584,Z1584⟩,Z2663,Z4278⟩,⟨⟨Z891,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z891,Z891⟩,(R (R u36 Z1843 36) u40 40),(R u104 Z2907 104),Z4934⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5142 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),Z6030,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2223,Z3500⟩,⟨⟨Z387,Z5322,Z387,Z387⟩,⟨(R u28 Z1347 28),Z6886,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3833⟩,⟨⟨(R Z699 u94 94),Z5438,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),Z7268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u36 Z2685 36),Z4360⟩,⟨⟨Z942,(R (R (R Z5631 u63 63) u109 109) u127 127),Z942,Z942⟩,Z1975,(R u57 Z2946 57),(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5181 u114 114),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u71 Z1163 71),Z6734,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2245,Z3589⟩,⟨⟨Z483,(R Z5346 u114 114),Z483,Z483⟩,⟨(R u28 Z1401 28),Z6919,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2570,Z3881⟩,⟨⟨(R u12 Z765 12),Z5478,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u36 Z1726 36),Z7483,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u117 Z2758 117),Z4614⟩,⟨⟨Z973,Z5745,Z973,Z973⟩,(R u71 Z2023 71),(R u126 (R u121 Z2998 121) 126),Z5022⟩⟩,⟨⟨⟨Z295,(R (R Z5207 u63 63) u127 127),Z295,Z295⟩,⟨Z1210,Z6786,Z1210,Z1210⟩,(R u12 Z2261 12),Z3670⟩,⟨⟨(R Z543 u76 76),Z5377,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1504 62),Z7061,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2643,Z4182⟩,⟨⟨Z811,(R Z5511 u93 93),Z811,Z811⟩,⟨(R Z1814 u100 100),Z7683,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2849 u53 53) u63 63),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z997,(R Z5794 u109 109),Z997,Z997⟩,(R u121 Z2112 121),Z3105,Z5073⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21065 ok21065)
