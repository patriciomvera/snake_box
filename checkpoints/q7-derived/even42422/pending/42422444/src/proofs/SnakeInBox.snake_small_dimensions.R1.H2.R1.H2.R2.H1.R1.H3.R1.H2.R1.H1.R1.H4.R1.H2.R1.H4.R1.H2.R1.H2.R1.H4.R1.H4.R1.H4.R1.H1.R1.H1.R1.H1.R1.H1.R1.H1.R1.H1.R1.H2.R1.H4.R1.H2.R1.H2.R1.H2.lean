import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s35077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 9371972912422530613306) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874766020804) (lf 7453178234893030866952) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15638257893) (lf 7674755344256643710998) (lf 15638257893) (lf 15638257893))) (node (node (lf 80999653353768227677749252) (lf 12482723851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076880) (lf 5534689831825006821388) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139654621749478) (lf 7969885240535582031904) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 7748434236364146507923) (lf 1144034161180262490) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1103469878763061256) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961290) (lf 6124994653782087483412) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 7969903258232626429990) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 8412697168098940895260) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1103486374122078256) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564909264) (lf 7969903248337021779988) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522881) (lf 7453376422963449479230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 7046750217) (lf 9371954901322555981888) (lf 7046750217) (lf 7046750217)) (node (lf 14698537163) (lf 7453223270889304653832) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 7453232287984164061210) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 1144019867529101376) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 15033172054) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8781316788803793485836) (lf 14295916739) (lf 14295916739)) (node (lf 9445854496202495295672) (lf 8560036937906308562980) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 15301640203) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 1103472078054785036) (lf 4362592315) (lf 4362592315)) (node (lf 6241869901) (lf 6051252713483388846100) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 8781559999676346351658) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 105564659515436) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565911115702276) (lf 1103492972131467326) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1859747) (lf 7010483406417541988374) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 7969930299621600002122) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 981870489734168604) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 13690912844) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 7969759126551875895304) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007715) (lf 6125057710773940551712) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 981901273039798283) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 9150593986731289870426) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098997070630109380) (lf 8191048000041778364428) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544902398014) (lf 7969849213937586257956) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972959241) (lf 7822194192156302082076) (lf 5972959241) (lf 5972959241)) (node (lf 1581121) (lf 1103478675795738646) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 6494001592850987663380) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 8560199074089963962416) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454609) (lf 119858310889516) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 7453115184498247565320) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 7453232285785140805654) (lf 61029942616135) (lf 61029942616135)) (lf 3440987))) (node (node (node (lf 1368199) (lf 981879286095626284) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 139651667968076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 7453340364479616499720) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 7969786161343779700768) (lf 2007269) (lf 2007269))) (node (node (lf 14027071633) (lf 125353386082390) (lf 14027071633) (lf 14027071633)) (node (lf 170432221462550) (lf 139653010145376) (lf 170432221462550) (lf 170432221462550)) (node (lf 66526963769431) (lf 855785093665898508) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249067257) (lf 891813892429758502) (lf 17249067257) (lf 17249067257))) (node (node (lf 837755303000948874) (lf 8412634117704157593628) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115557105825) (lf 1103475378200330276) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690018385) (lf 891813891221798932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 1044943977549987910) (lf 3408183) (lf 3408183))) (node (node (lf 12013854883) (lf 8412634134196832010298) (lf 12013854883) (lf 12013854883)) (node (lf 14564335815) (lf 5903633718300100444168) (lf 14564335815) (lf 14564335815)) (node (lf 131407143526599) (lf 855785094336987158) (lf 131407143526599) (lf 131407143526599)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 319523) (lf 139650460008506) (lf 319523) (lf 319523)) (node (lf 1044953874766020744) (lf 6493974564656153624584) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040878283) (lf 8781559988681230073878) (lf 16040878283) (lf 16040878283))) (node (node (lf 81000834017453136196747268) (lf 1144016568389681163) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449485359) (lf 126458065109076) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 6124985642184786214924) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161192) (lf 8560199065293870940192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704491029) (lf 1026943867054456843) (lf 5704491029) (lf 5704491029)) (node (lf 855787295844221082) (lf 1103478674856214536) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825607806998102042) (lf 7010438369321756573716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 8191327237512327004198) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 123155772080156) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624729795) (lf 1103496269726875696) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214162190496) (lf 7969930269934786052116) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227973) (lf 8781541996272953114686) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 774704906874748956) (lf 1597603) (lf 1597603)) (node (lf 7046832137) (lf 126456722931776) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 6272640657369000624136) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 7305676349792728727578) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 112159246434380) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 15301640278) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 6272568601973985820684) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007725) (lf 7453277329477995986980) (lf 1007725) (lf 1007725))) (node (node (lf 10134634630) (lf 15435874315) (lf 10134634630) (lf 10134634630)) (node (lf 8523341883) (lf 1103500665357533196) (lf 8523341883) (lf 8523341883)) (node (lf 6510321693) (lf 7010483405318030360596) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 909828291610361904) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 8412634126500250615852) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1103496271471706186) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134568226422340206660) (lf 8191075027137100775446) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260753) (lf 8781650092559614853200) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 1026906483658555403) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 119860458373196) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 7969786148149640167432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 8191093047033168429088) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 1026937272333533268) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 828750301761896460) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141304358887647) (lf 8560226089090658467876) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1261056276323024904) (lf 837755298369716252) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 175926222913568) (lf 909809596355919894) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658223678075989245982) (lf 8191102047635353419796) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 891817192172601406) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453062800) (lf 9371954890327439704108) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027664488512300269574) (lf 5682263782215928414216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 56631493189671) (lf 8560036930209727168534) (lf 56631493189671) (lf 56631493189671)) (lf 3277151))) (node (node (node (lf 79174032212100) (lf 11543863340) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460059301) (lf 1026937269984608340) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 7453376393276635529224) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 891813892027105312) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 704523) (lf 1812111379) (lf 1812111379)) (node (lf 2031801) (lf 136354743648356) (lf 2031801) (lf 2031801)) (node (lf 6510288981) (lf 1044936278015803404) (lf 6510288981) (lf 6510288981)) (node (lf 17249018049) (lf 999900283486847014) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 101166076616740) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517712) (lf 999900282278887444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 999910180299456586) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 8486457139288823463994) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564253833) (lf 6493929528659879837704) (lf 14564253833) (lf 14564253833)) (node (lf 9076870068535266394310) (lf 936849887629803542) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 126455045701766) (lf 1026926274868330560) (lf 126455045701766) (lf 126455045701766)) (node (lf 12175202411205714526218) (lf 7453205256490795139080) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973761226) (lf 8560262110191096102934) (lf 15973761226) (lf 15973761226))) (node (node (lf 95118293049477) (lf 954868679756480523) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 9372062998708729348180) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 7010429357724455305228) (lf 15101206673) (lf 15101206673)) (node (lf 136905775456441) (lf 8560262115688654241824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670547) (lf 15033491552) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559227) (lf 1103490769484300296) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 7969669061156398088212) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 999900283755282474) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228692) (lf 126454307012636) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235375299) (lf 1103512762401538096) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 8781623037976501747732) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 8191291221909447508030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 864776894657298443) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 9372062987713613070400) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 7305658325498614562824) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 7453277323980437848090) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695883) (lf 1026932874555457612) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 1117019159478976598) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200349672429731860) (lf 7453160222693544607756) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2105589) (lf 891813892295540772) (lf 2105589) (lf 2105589))) (node (node (lf 1543675913) (lf 16644104312) (lf 1543675913) (lf 1543675913)) (node (lf 140200686117051) (lf 1103469879568367636) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826911) (lf 6125057704176870785044) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1044936280431722544) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 954857684774584364) (lf 4362346525) (lf 4362346525)) (node (lf 15369609413) (lf 1103509466550960216) (lf 15369609413) (lf 15369609413)) (node (lf 128108474425509) (lf 6493992586751244533782) (lf 128108474425509) (lf 128108474425509)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8486511192379956658252) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 882806691161735176) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 7453232291282698944544) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 14228217940) (lf 9731940489) (lf 9731940489)) (node (lf 2523156) (lf 9372063002007264231514) (lf 2523156) (lf 2523156)) (node (lf 48934106488855) (lf 8560027917512914272268) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388927) (lf 828759099599880230) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85231410240267290920763402) (lf 864776896133988380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 1103472079396962336) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612367) (lf 7453250299084138692628) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309873) (lf 999903583229689918) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 9371972904725949218860) (lf 2885984291) (lf 2885984291)) (node (lf 13893165251) (lf 6493920521460625080328) (lf 13893165251) (lf 13893165251)) (node (lf 108203214782563297027211302) (lf 828759098526138390) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408225))) (node (node (node (lf 352267) (lf 954865381221548043) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1144030862041071700) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7969903241739952013320) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 999900283084193824) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 139646433148939) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 139653412798566) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 7969903243938975268876) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 7453340380972290916390) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 9150539909450900865052) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 1103500666968145956) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025179345) (lf 7969849205141493235732) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211583) (lf 1044949475108126800) (lf 3211583) (lf 3211583))) (node (node (lf 6778363941) (lf 12482953274) (lf 6778363941) (lf 6778363941)) (node (lf 14027366537) (lf 7453160220494521352200) (lf 14027366537) (lf 14027366537)) (node (lf 9076870068535266164902) (lf 1071957876451164182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 2617548809) (lf 8412724209487914467392) (lf 2617548809) (lf 2617548809)) (node (lf 13893214411) (lf 6125057697579801018376) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 7453205266386399789082) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 6346382602072256233604) (lf 12886007872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 14630469718) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7674512144379207122956) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360920) (lf 7305658340891777351716) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 116558702747794) (lf 1144037459110920203) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559197) (lf 1103503963624030216) (lf 12953559197) (lf 12953559197)) (node (lf 120410617757850) (lf 6493947549655459119124) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326223) (lf 7453376411968333201450) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 7527109346167288709164) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 134704671424600) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7969687076654419230742) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 7969903274725300846660) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 116561923440716) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132727140365) (lf 8191102041038283653128) (lf 51132727140365) (lf 51132727140365)) (node (lf 1144045712428351662) (lf 7453340374375221149722) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 927837190414745734) (lf 116557292945492) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 106114751783085) (lf 1144050653250650198) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 828747003226963980) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 999900283352629284) (lf 2089087) (lf 2089087))) (node (node (lf 5972877321) (lf 17046683659) (lf 5972877321) (lf 5972877321)) (node (lf 139650863194298) (lf 134702523645972) (lf 139650863194298) (lf 139650863194298)) (node (lf 53332690001951) (lf 7305649324896429572116) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 7453376415266868084784) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919820304) (lf 1026915279752052780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 6051162634893771505672) (lf 15369543813) (lf 15369543813)) (node (lf 9003056068993060733092) (lf 6494001593950499291158) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359063))) (node (node (node (lf 319495) (lf 1144000075715018763) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 125358016593996) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 972878683709308936) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7231916398394055458848) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 119855827861590) (lf 10805715081) (lf 10805715081)) (node (lf 7986274327) (lf 9371972933313251541088) (lf 7986274327) (lf 7986274327)) (node (lf 1777753) (lf 828755799320117260) (lf 1777753) (lf 1777753)) (node (lf 1153061708850118846) (lf 7969786164642314584102) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 102814874558611) (lf 7822338307344378200092) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 1103500666699710496) (lf 141300197744817) (lf 141300197744817)) (node (lf 139653010940110) (lf 7969786154746709934100) (lf 139653010940110) (lf 139653010940110)) (node (lf 3473717) (lf 936856486981271620) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 8265006138411358617658) (lf 11476967587) (lf 11476967587)) (node (lf 14027382981) (lf 7969660047360073564168) (lf 14027382981) (lf 14027382981)) (node (lf 131407277777095) (lf 7674638250666331865110) (lf 131407277777095) (lf 131407277777095)) (lf 3539297))) (node (node (node (lf 1400971) (lf 102263910219834) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 9150566961834990714964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 8560226073697495678984) (lf 16040845519) (lf 16040845519)) (node (lf 974935) (lf 7674701306558673305632) (lf 974935) (lf 974935))) (node (node (lf 12013723795) (lf 1035947770123173978) (lf 12013723795) (lf 12013723795)) (node (lf 1414197357163397146) (lf 1103458883646619656) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1794139) (lf 8781650055176219508748) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7453367402570055188518) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 10469687324) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 134702523793446) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 7969885233938512265236) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 1044957171689521246) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565637) (lf 9150593969139103825978) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638143185) (lf 8559964864919107715080) (lf 15638143185) (lf 15638143185)) (node (lf 7047274597) (lf 8191210135125922136086) (lf 7047274597) (lf 7047274597)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 126456320278586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882010476680) (lf 7969687068957837836296) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712016103) (lf 7969903249436533407766) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 12483387450) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 9150593983432754987092) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256791060496) (lf 5682263784414951669772) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2039929) (lf 7674755349754201849888) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1144034160575987723) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1103472077786349576) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 6272568606372032331796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 8191264187117543702566) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 119857237147676) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 1103489672657010736) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 8191264177221939052564) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 7969885257028256448574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 8486529200181396406336) (lf 3288637449) (lf 3288637449)) (node (lf 14698504387) (lf 7674584199774221926408) (lf 14698504387) (lf 14698504387)) (node (lf 1648378493358686254) (lf 6494019610548032061466) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647215) (lf 1144019866924613643) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 1117015860944044118) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 5682272791614206427148) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 7453250307880231714852) (lf 1040507) (lf 1040507))) (node (node (lf 253975) (lf 15301959780) (lf 253975) (lf 253975)) (node (lf 69823350956091) (lf 1103478675124649996) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869853) (lf 6125039689778361270292) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 855785096081817648) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 7822338316140471222316) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 1103509465208782916) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 7305631311597431685142) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 8560262138778398425162) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 981870486713761803) (lf 10000343173) (lf 10000343173)) (node (lf 12550774955) (lf 1117004865827684428) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 828759097586614280) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007699) (lf 6493992592248802672672) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 981901276328181844) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 125358956118106) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098997070630109332) (lf 8559982881516640485388) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884496544365527102) (lf 7969885242734605287460) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1261025489326342152) (lf 8412490002516081475612) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 35738356162593) (lf 134702523662358) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418591) (lf 828753600833699860) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195179) (lf 8560226095687728234544) (lf 3195179) (lf 3195179))) (node (node (lf 105563922071696) (lf 8412724198492798189612) (lf 105563922071696) (lf 105563922071696)) (node (lf 8412670172895966150788) (lf 7674476113383164837896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 7674593214670058078230) (lf 61029942616103) (lf 61029942616103)) (lf 3490139))) (node (node (node (lf 1630343) (lf 1008900880973791243) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786243596) (lf 9372062994310682837068) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 7969849198544423469064) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 8560081971703559094304) (lf 2007253) (lf 2007253))) (node (node (lf 14027202705) (lf 126452897726550) (lf 14027202705) (lf 14027202705)) (node (lf 1573049) (lf 9372063005305799114848) (lf 1573049) (lf 1573049)) (node (lf 6510288983) (lf 882806691430170636) (lf 6510288983) (lf 6510288983)) (node (lf 17249067233) (lf 909828290939273254) (lf 17249067233) (lf 17249067233))) (node (node (lf 981870491076804746) (lf 112160655638556) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115288670369) (lf 1103478676735262756) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 909828289731313684) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 1071965575314260038) (lf 3424567) (lf 3424567))) (node (node (lf 15235080355) (lf 112162668904506) (lf 15235080355) (lf 15235080355)) (node (lf 15638077639) (lf 6051207670890045292552) (lf 15638077639) (lf 15638077639)) (node (lf 135805726941383) (lf 882806692101259286) (lf 135805726941383) (lf 135805726941383)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 843815) (lf 9372062984415078187066) (lf 843815) (lf 843815)) (node (lf 1044953874766004360) (lf 828750301493461000) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040878251) (lf 7969930271034297679894) (lf 16040878251) (lf 16040878251))) (node (node (lf 95118293082253) (lf 918839882200645639) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 9371981933915436531796) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 6272559594774731063308) (lf 15101206733) (lf 15101206733)) (node (lf 206716307161176) (lf 8781559994178788212768) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 172037) (lf 1026943869671735392) (lf 172037) (lf 172037)) (node (lf 855787295844155546) (lf 134702523547656) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 7305586274501646270484) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7453277332776530870314) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 9150593952646429409308) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 1103500667773452336) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 8560226080294565445652) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 7674755366246876266558) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 774704907143184412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122667527847972) (lf 9371981922920320254016) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 59928820162635) (lf 6494001586253917896712) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114718439) (lf 7453250302382673575962) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433745) (lf 981896878281670732) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 1117018059967332438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 6493929530858903093260) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 7969786163542802956324) (lf 1007709) (lf 1007709))) (node (node (lf 10134634630) (lf 15436177510) (lf 10134634630) (lf 10134634630)) (node (lf 8523341855) (lf 1103509461450686476) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 7453205263087864905748) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 936849889374634032) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 112161729380396) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 1103500669920936016) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134568226422340206628) (lf 8560009908611962896406) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3293521) (lf 8560289168072744091736) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074117765) (lf 1026906486276390940) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 9150566957436944203852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362968260748) (lf 8191147077034557440008) (lf 114362968260748) (lf 114362968260748)) (node (lf 2007267) (lf 8560027928508030550048) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 1026937272601968724) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 9371981937213971415130) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 7453205258689818394636) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304358887615) (lf 8191327236412815376420) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261056276323008520) (lf 8412553052910864777244) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691421881) (lf 1103500666028621846) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195727) (lf 8560036929110215540756) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326251) (lf 909831590682116158) (lf 3326251) (lf 3326251))) (node (node (lf 123158188531856) (lf 8486529189186280128556) (lf 123158188531856) (lf 123158188531856)) (node (lf 12027736546106338197510) (lf 5903624711100845686792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 6494019608349008805910) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 1138699) (lf 864793387331960843) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1035944469373567060) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 7674737322161552801800) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 909828290536620064) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1138774) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 139653278580836) (lf 16644571321) (lf 16644571321)) (node (lf 8120901717) (lf 7453340366678639755276) (lf 8120901717) (lf 8120901717)) (node (lf 17248821441) (lf 1044936279760633894) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 8412670146501176623132) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 1103489671851704356) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944728738600517664) (lf 1044936278552674324) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440955) (lf 1071967774337515594) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 15637995657) (lf 828744803935240200) (lf 15637995657) (lf 15637995657)) (node (lf 9076870068535266394278) (lf 972878684648833046) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 126455515504774) (lf 12885606464) (lf 126455515504774) (lf 126455515504774)) (node (lf 12175256455500821782538) (lf 7969714090555602108424) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15973761194) (lf 8560289131788860375062) (lf 15973761194) (lf 15973761194))) (node (node (lf 112710479093893) (lf 105562176667712) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 1008926169741606998) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 7231790286609372577804) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775325369) (lf 8560289137286418513952) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 15033171979) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107373) (lf 1103492968507588616) (lf 12685107373) (lf 12685107373)) (node (lf 122060489244874) (lf 8191029990041315360788) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244303) (lf 1044936280029069354) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 136349911810076) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8338874188302428700867) (lf 134703329247300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 8560289130689348747284) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 8191327250706466537534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 918820094950866972) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8043735291414593568844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 7453232278088559411208) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718383) (lf 909828290133966874) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433735) (lf 13690830859) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 1144040757645852758) (lf 4362477615) (lf 4362477615)) (node (lf 12544182333624451366932) (lf 7674521151578461880332) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105533) (lf 909828290805055524) (lf 2105533) (lf 2105533))) (node (node (lf 5972877333) (lf 16643981323) (lf 5972877333) (lf 5972877333)) (node (lf 140200686117039) (lf 1103472078591655956) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034775) (lf 6493992585651732906004) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 1071957878195994672) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 8412670155297269645356) (lf 6509830173) (lf 6509830173)) (node (lf 13758931077) (lf 1103512765085892696) (lf 13758931077) (lf 13758931077)) (node (lf 128108474179749) (lf 828752501456273430) (lf 128108474179749) (lf 128108474179749)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 891813890416492552) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 7969741125347505913888) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1117009264881107028) (lf 10805715085) (lf 10805715085)) (node (lf 20669825044) (lf 8486529217773582450784) (lf 20669825044) (lf 20669825044)) (node (lf 47834326425623) (lf 828753600296828940) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310257855) (lf 7305703377987562766374) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590831888008332066826) (lf 8412580074508629049372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 1103478676466827296) (lf 106115691389089) (lf 106115691389089)) (node (lf 123160269373646) (lf 828759098391920660) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375413) (lf 1044939579503476798) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 828743704423596040) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643271) (lf 7231916392896497319958) (lf 128108608643271) (lf 128108608643271)) (lf 3440993))) (node (node (node (lf 614411) (lf 954865384912748602) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 8265123246295321624660) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 8191264170624869285896) (lf 16040714443) (lf 16040714443)) (node (lf 1040503) (lf 1044936279357980704) (lf 1040503) (lf 1040503))) (node (node (lf 12013707411) (lf 139647305891926) (lf 12013707411) (lf 12013707411)) (node (lf 1414197357364863018) (lf 139654620758136) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 16711885013) (lf 8191264172823892541452) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 7969849215037097885734) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875818004) (lf 981870486714236956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602264933327044768) (lf 1103509463061299236) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025179297) (lf 7453367392674450538516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 999917876880851032) (lf 3277119) (lf 3277119))) (node (node (lf 827429) (lf 1144016568389910586) (lf 827429) (lf 827429)) (node (lf 15638143173) (lf 7674521149379438624776) (lf 15638143173) (lf 15638143173)) (node (lf 9076870067985174806694) (lf 7305766419586253045782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 7046750245) (lf 8486511185782886891584) (lf 7046750245) (lf 7046750245)) (node (lf 13758980291) (lf 6493992579054663139336) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 7453223280784909303834) (lf 7315693645) (lf 7315693645))) (node (node (lf 7526974222789667537028) (lf 12885426187) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1117012562409111638) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 7969660049559096819724) (lf 5704933443) (lf 5704933443)) (node (lf 9445854497302812360888) (lf 7453232293481722200100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 116558232961156) (lf 1144037459983581280) (lf 116558232961156) (lf 116558232961156)) (node (lf 12684992669) (lf 1103509461182251016) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 828747003763834900) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 7674755355251759988778) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 8412553061706957799468) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 134705074077790) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892579) (lf 6051252714582900473878) (lf 1892579) (lf 1892579)) (node (lf 3195211) (lf 8560199085085080240196) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 85770967367708) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 9150539935839179931724) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551661581) (lf 8560036922513145774088) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007735) (lf 7453376403172240179226) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 116554004594699) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 8412724223781565628506) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530389) (lf 7010456379322219577356) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438225983) (lf 1044936279626416164) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214764553) (lf 17046790270) (lf 2214764553) (lf 2214764553)) (node (lf 1144019871287689390) (lf 1103509461987557396) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825498701903) (lf 7453223277486374420500) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408169) (lf 8191246178216592326704) (lf 3408169) (lf 3408169))) (node (node (lf 106113677893777) (lf 1035922479141011500) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 6124949611188743929864) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 828753600967917590) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408215))) (node (node (node (lf 581639) (lf 1144000076588236828) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 9371972922318135263308) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 999900281473581064) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7305703374689027883040) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 119856096297046) (lf 11879456905) (lf 11879456905)) (node (lf 170428463366166) (lf 126458870415456) (lf 170428463366166) (lf 170428463366166)) (node (lf 53332287348821) (lf 7453250294686092181516) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153061708849987774) (lf 8560081975002093977638) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120407060603027) (lf 918820091662532636) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744801) (lf 1103503965234642976) (lf 141300197744801) (lf 141300197744801)) (node (lf 139652943790286) (lf 8560081965106489327636) (lf 139652943790286) (lf 139652943790286)) (node (lf 3506485) (lf 909835988728627270) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 8412580091001303466042) (lf 12013838499) (lf 12013838499)) (node (lf 14564253893) (lf 8191020976244990836744) (lf 14564253893) (lf 14564253893)) (node (lf 131407277777063) (lf 7969786155846221561878) (lf 131407277777063) (lf 131407277777063)) (lf 3375461))) (node (node (node (lf 1663115) (lf 981886979388424203) (lf 1663115) (lf 1663115)) (node (lf 846773498580123788) (lf 9371927890719907987540) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 8191327221019652587528) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 7969849211738563002400) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 14630469643) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 1103463281693196296) (lf 105016045559979) (lf 105016045559979)) (node (lf 52233044189211) (lf 5682272796012252938260) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 7453376409769309945894) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 1116978477548617756) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1103478677137915946) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 8191246162823429537812) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440961) (lf 1071978769453793374) (lf 3440961) (lf 3440961))) (node (node (lf 94569074278532) (lf 9371954898024021098554) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335753) (lf 8781325793804024987656) (lf 14564335753) (lf 14564335753)) (node (lf 8121032807) (lf 7453367393773962166294) (lf 8121032807) (lf 8121032807)) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 9371981919621785370682) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044949476048404616) (lf 6051252706886319079432) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 8191264178321450680342) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017446539126980612) (lf 1116994971229945914) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 5903624713299868942348) (lf 14027448525) (lf 14027448525)) (node (lf 66528440295513) (lf 7969903254934091546656) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 172051) (lf 1144034161448697946) (lf 172051) (lf 172051)) (node (lf 102816351084699) (lf 1103473177297993736) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 6493929535256949604372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 7969930279830390702118) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 9150566931048665137180) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1103490772168654896) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564909216) (lf 8560199058696801173524) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178821) (lf 8191246185913173721150) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 7046832165) (lf 125357211287616) (lf 7046832165) (lf 7046832165)) (node (lf 8043708269824413548682) (lf 7969732104954111623176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648386740299874350) (lf 828755800259641370) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 81605370723245044590002182) (lf 954875280248963148) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1144037459110920278) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 6051207673089068548108) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 828759099465662500) (lf 1007707) (lf 1007707))) (node (node (lf 5838725143) (lf 1144039658738401380) (lf 5838725143) (lf 5838725143)) (node (lf 4362592287) (lf 792710508485935116) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 6493974571253223391252) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 882806693846089776) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 8043699245025388494892) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 1103500669249847366) (lf 14295802051) (lf 14295802051)) (node (lf 59930162520101) (lf 7453205264187376533526) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211601) (lf 8560262142076933308496) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 981870490002604060) (lf 11074084997) (lf 11074084997)) (node (lf 11745452195) (lf 8265123241897275113548) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 7305703361494888349704) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 7453223284083444187168) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 1008922873824018516) (lf 2214731785) (lf 2214731785)) (node (lf 105564995960976) (lf 9150612001129799385178) (lf 105564995960976) (lf 105564995960976)) (node (lf 9002984002601856041108) (lf 8781343810401557757964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304358953199) (lf 7674755351953225105444) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1261056276323024916) (lf 94568469331996) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 175926223028272) (lf 101165137092630) (lf 175926223028272) (lf 175926223028272)) (node (lf 105784551419033653416149022) (lf 7453232284685629177876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 8191327243009885143088) (lf 3244331) (lf 3244331))) (node (node (lf 123156108116112) (lf 8486511174787770613804) (lf 123156108116112) (lf 123156108116112)) (node (lf 1630279) (lf 8559919828922833928200) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7969741119849947774998) (lf 57731273252903) (lf 57731273252903)) (lf 3539291))) (node (node (node (lf 1122313) (lf 1008900883859898412) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 981901273039814740) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 7453367386077380771848) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 855785095008075808) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 126453166162006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16644571321) (lf 126459138850916) (lf 16644571321) (lf 16644571321)) (node (lf 8120901719) (lf 909828289194442764) (lf 8120901719) (lf 8120901719)) (node (lf 17249067201) (lf 936849888703545382) (lf 17249067201) (lf 17249067201))) (node (node (lf 981886983818403978) (lf 9150503880653881835548) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 141300197695665) (lf 792723702625468452) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 936849887495585812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 936859785516154954) (lf 3522871) (lf 3522871))) (node (node (lf 12013887651) (lf 9150503897146556252218) (lf 12013887651) (lf 12013887651)) (node (lf 14027382921) (lf 6124994647185017716744) (lf 14027382921) (lf 14027382921)) (node (lf 135805726941351) (lf 891813891356016662) (lf 135805726941351) (lf 135805726941351)) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 95668720124038) (lf 116561118134336) (lf 95668720124038) (lf 95668720124038)) (node (lf 1663051) (lf 7010483398720960593928) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 8560226081394077073430) (lf 16040681643) (lf 16040681643))) (node (node (lf 112710479126669) (lf 918839882200645643) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 6493920523659648335884) (lf 14027432081) (lf 14027432081)) (node (lf 206716307046488) (lf 8560226086891635212320) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 696341) (lf 1035951068658057312) (lf 696341) (lf 696341)) (node (lf 846779546229620890) (lf 1103486371437723656) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 7453160227091591118868) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 909828291207708714) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 125354795368476) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 1103503966308384816) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 8191327227616722354196) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7969903271426765963326) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 837755296490422283) (lf 1089541) (lf 1089541)) (node (lf 1333122666856742920) (lf 136352327729216) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 44535388921869) (lf 828753600028393480) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 8781415875692177211418) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 1008918473160097803) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1144039658134208598) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 828744804203675660) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 8560081973902582349860) (lf 893021) (lf 893021))) (node (node (lf 1237126) (lf 1117019160485757030) (lf 1237126) (lf 1237126)) (node (lf 96114251527134608856825886) (lf 1103464382010146836) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241820701) (lf 7969714097152671875092) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 972878686393663536) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1103509466014089296) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134568226422339960868) (lf 6125057705276382412822) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3342673))) (node (node (node (lf 13221601413) (lf 1035913685531148316) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9371927886321861476428) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 8560081958509419560968) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007251) (lf 6494001599448057430048) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 1035944471588290644) (lf 5436088337) (lf 5436088337)) (node (lf 102266595197074) (lf 136354072559706) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232775721031) (lf 6125057699778824273932) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358756543) (lf 828755801064947750) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1269787) (lf 9371783744745506291740) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 1103509462121775126) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862875) (lf 6494019607249497178132) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 936853188446388286) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511622) (lf 6051198663690790535176) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118798918) (lf 7453250300183650320406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342687))) (node (node (node (lf 106507) (lf 918836587893719098) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 14227783764) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 8191246156226359771144) (lf 16040730831) (lf 16040730831)) (node (lf 991351) (lf 936849888300892192) (lf 991351) (lf 991351))) (node (node (lf 5570256915) (lf 136348502523990) (lf 5570256915) (lf 5570256915)) (node (lf 16644571321) (lf 9372063007504822370404) (lf 16644571321) (lf 16644571321)) (node (lf 8120967257) (lf 7453376395475658784780) (lf 8120967257) (lf 8120967257)) (node (lf 1157564758855778496) (lf 1071957877524906022) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143888236557) (lf 8486457122796149047324) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 1103490771363348516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738332016672) (lf 1071957876316946452) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506491) (lf 972891881070067792) (lf 3506491) (lf 3506491))) (node (node (lf 303139) (lf 9150539925943575281722) (lf 303139) (lf 303139)) (node (lf 14564335813) (lf 7010438362724686807048) (lf 14564335813) (lf 14564335813)) (node (lf 8781695141208057757862) (lf 999900282413105174) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 1116998268757917760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 8191075019440519381000) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973564586) (lf 6272613645666841002010) (lf 15973564586) (lf 15973564586))) (node (node (lf 112711552835717) (lf 1008911876090232843) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1026940568519524438) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 6494001601647080685604) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 15033524320) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 1103496267042521096) (lf 12685107357) (lf 12685107357)) (node (lf 122060489244826) (lf 8559964871516177481748) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260687) (lf 7453340383171314171946) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 139648446742556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 134703463465030) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 828747003898052630) (lf 1876195) (lf 1876195)) (node (lf 3293511) (lf 8560262132181328658494) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 1409392645) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 8265096220299510841420) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928820162629) (lf 7674593206973476683784) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452495) (lf 936849887898239002) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695879) (lf 1117004866834595916) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 16643981398) (lf 4362477613) (lf 4362477613)) (node (lf 12544200348022960848916) (lf 6125012663782550487052) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007229) (lf 936849888569327652) (lf 2007229) (lf 2007229))) (node (node (lf 2214780937) (lf 16644137080) (lf 2214780937) (lf 2214780937)) (node (lf 140200551866543) (lf 1103473178103300116) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701915) (lf 828752501322055700) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 7453340386469849055280) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 8486457131592242069548) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369674949) (lf 1103512766159634536) (lf 15369674949) (lf 15369674949)) (node (lf 1099005867797004484) (lf 7453223278585886048278) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490133))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 73735) (lf 73735)) (node (lf 59926403964965) (lf 9150593979034708475980) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 909828288926007304) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 8560036935707285307424) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1144030862645379156) (lf 11879456909) (lf 11879456909)) (node (lf 20669825044) (lf 125359358771296) (lf 20669825044) (lf 20669825044)) (node (lf 52232641372183) (lf 7453232280287582666764) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 7453277330577507614758) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590957989897477251082) (lf 105563585773596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744825) (lf 134702523744288) (lf 141300197744825) (lf 141300197744825)) (node (lf 139653010940122) (lf 7010555462912068419604) (lf 139653010940122) (lf 139653010940122)) (node (lf 3391797) (lf 1071961177267748926) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 136350985551916) (lf 6644097059) (lf 6644097059)) (node (lf 15503843527) (lf 7010429355525432049672) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643239) (lf 7305703369191469744150) (lf 128108608643239) (lf 128108608643239)) (lf 3490145))) (node (node (node (lf 1155211) (lf 102263641784378) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 8412697198885266473044) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 8560199052099731406856) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 1071957877122252832) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1008926169741606923) (lf 14161191059) (lf 14161191059)) (node (lf 1414197357364863002) (lf 134701181263908) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 16711950553) (lf 8560199054298754662412) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 8560145025396877279270) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875817996) (lf 1026906483659030556) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602263833815416992) (lf 1103512761596231716) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490641) (lf 7674728321559367811092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 1044953873154637912) (lf 3350935) (lf 3350935))) (node (node (lf 6778363941) (lf 119859250413626) (lf 6778363941) (lf 6778363941)) (node (lf 14564237449) (lf 7969669054559328321544) (lf 14564237449) (lf 14564237449)) (node (lf 1908841) (lf 7453340372176197894166) (lf 1908841) (lf 1908841)) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 3288653833) (lf 123158187999296) (lf 3288653833) (lf 3288653833)) (node (lf 14698520779) (lf 828752500516749320) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 6272640667264605274138) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 1116998269764829248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1026943867054456918) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812229816) (lf 7674593222366639472676) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 954848892909928580) (lf 15301640199) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 1103512759717183496) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510321755) (lf 7453178241490100633620) (lf 6510321755) (lf 6510321755)) (node (lf 3490073) (lf 7969903260431649685546) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 102266124582956) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 134705745166440) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007331) (lf 6125039690877872898070) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 8781650085962545086532) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 85767678558219) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 9371900864724097204300) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 8781397851398063046664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974947) (lf 7674755346455666966554) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 116557561380948) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 8486511200076538052698) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 7305604284502109274124) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529118) (lf 1071957877390688292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972959253) (lf 1144050653854679160) (lf 5972959253) (lf 5972959253)) (node (lf 139650863194286) (lf 1103472078725873686) (lf 139650863194286) (lf 139650863194286)) (node (lf 69825498701855) (lf 7969732111551181389844) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457321) (lf 7674755358550294872112) (lf 3457321) (lf 3457321))) (node (node (lf 123705863938193) (lf 11543429164) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 828739306377019400) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867796758692) (lf 7231871356900223533078) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359067))) (node (node (node (lf 1122439) (lf 94567328825388) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 126457528238156) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989323) (lf 1044936277747367944) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 7453277327278972731424) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940553) (lf 123154362794070) (lf 14026940553) (lf 14026940553)) (node (lf 170432221659174) (lf 9371981940512506298464) (lf 170432221659174) (lf 170432221659174)) (node (lf 66526426882133) (lf 828759097855049740) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153061708313116862) (lf 855785095410728998) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073885339) (lf 8043699236229295472668) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171377) (lf 1103509462792863776) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 855785094202769428) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 972886383511928902) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 8486367067296275890234) (lf 15235063971) (lf 15235063971)) (node (lf 15637995717) (lf 8559955857719852957704) (lf 15637995717) (lf 15637995717)) (node (lf 135805324288199) (lf 8191147084731138834454) (lf 135805324288199) (lf 135805324288199)) (lf 3391845))) (node (node (node (lf 1155085) (lf 1008908580172857402) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 8412724220483030745172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502292496) (lf 8560262102494514708488) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 8191210140623480274976) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 14630871130) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 1103464381204840456) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 5903633724897170210836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7969885243834116915238) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 1144000075715493916) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1103492970789290026) (lf 5033746499) (lf 5033746499)) (node (lf 141302345441441) (lf 8560181044298291658772) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473729) (lf 1071984267011932264) (lf 3473729) (lf 3473729))) (node (node (lf 125355869642914) (lf 125356808634426) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638077577) (lf 6125012661583527231496) (lf 15638077577) (lf 15638077577)) (node (lf 8121032805) (lf 7674728322658879438870) (lf 8121032805) (lf 8121032805)) (lf 3408249))))) (node (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 1044953874094915720) (lf 6125039683181291503624) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 136355080093924) (lf 8560199059796312801302) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017453136398098442) (lf 1144016568994218042) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 9150611997831264501844) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 6051198665889813790732) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264484952) (lf 8191264183819008819232) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 237589) (lf 1026943869403299936) (lf 237589) (lf 237589)) (node (lf 855787295844221098) (lf 1103475376321282056) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584816600607743361050) (lf 828744804740546580) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 8560226090190170095654) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 8412724189696705167388) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1103492971191943216) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564843680) (lf 8781559987581718446100) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195205) (lf 8560181067388035842110) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 136348502523915) (lf 1597587) (lf 1597587)) (node (lf 7046733833) (lf 9371972915721065496640) (lf 7046733833) (lf 7046733833)) (node (lf 1679437) (lf 8560027915313891016712) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 7010528444612839030810) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187979) (lf 954875280517398604) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1035953265466703958) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 6124994649384040972300) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 7305703376888051138596) (lf 1007675) (lf 1007675))) (node (node (lf 712727) (lf 15436144742) (lf 712727) (lf 712727)) (node (lf 8523358271) (lf 134702523580428) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 828750302298767380) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 891813893100847152) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 8265060173910305767468) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 1103509465343000646) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 7969714098252183502870) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 8560289163674697580624) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 1008892084880637963) (lf 13221568645) (lf 13221568645)) (node (lf 12550791339) (lf 8412697194487219961932) (lf 12550791339) (lf 12550791339)) (node (lf 114362968260804) (lf 7453277314084833198088) (lf 114362968260804) (lf 114362968260804)) (node (lf 1666398940256026706) (lf 7969732118148251156512) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 3288473609) (lf 1008922874092453972) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 9371972930014716657754) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098995421161226388) (lf 6493974566855176880140) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358953151) (lf 8191291207615796346916) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1261056275651919880) (lf 7084387479601361141788) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926223028256) (lf 1103492969447112726) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424395685918) (lf 7969741118750436147220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260715) (lf 882809992917844030) (lf 3260715) (lf 3260715))) (node (node (lf 123158188531868) (lf 123156845821996) (lf 123158188531868) (lf 123158188531868)) (node (lf 56630687883331) (lf 5534689829625983565832) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365639) (lf 8191102048734865047574) (lf 61029808365639) (lf 61029808365639)) (lf 3244383))) (node (node (node (lf 9731907717) (lf 11543085067) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 1008922871206690900) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 7674728314962298044424) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 882806692772347936) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 1106006) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 9371981942711529554020) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769429) (lf 936849886958714892) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 972878685722574886) (lf 17249018081) (lf 17249018081))) (node (node (lf 981886983751221386) (lf 954848888681562140) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 141300197695649) (lf 134702523777060) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332287299617) (lf 972878684514615316) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359035) (lf 972888582535184458) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 8412670162993851039802) (lf 15235113123) (lf 15235113123)) (node (lf 15638143175) (lf 6272568599774962565128) (lf 15638143175) (lf 15638143175)) (node (lf 131407143297191) (lf 909828289865531414) (lf 131407143297191) (lf 131407143297191)) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 9150539929242110165056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 7305631303900850290696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15235375275) (lf 8191327228716233981974) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552868493) (lf 954868683179196480) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 139652204838996) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 828743704692031500) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 8191327234213792120864) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704491029) (lf 15033171975) (lf 5704491029) (lf 5704491029)) (node (lf 855786745484361882) (lf 1103489669972656136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 7674521155976508391444) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 972878685991010346) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 9150611967044938924060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 1103509463866605616) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 8560262109091584475156) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 7969930293024530235454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 837755301926486044) (lf 872488965) (lf 872488965)) (node (lf 1333122667527831560) (lf 139650862661696) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 59928551710789) (lf 7010510420318724866056) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 828759098794573850) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 1008918476045942860) (lf 1433739) (lf 1433739)) (node (lf 3288719405) (lf 15435874390) (lf 3288719405) (lf 3288719405)) (node (lf 12544200349672429731908) (lf 7231799293808627335180) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 208915397443676) (lf 855785095276511268) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2214780949) (lf 1144040758250029158) (lf 2214780949) (lf 2214780949)) (node (lf 106115691405487) (lf 675621316220600340) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241755165) (lf 8560009907512451268628) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 999900284157935664) (lf 3440925) (lf 3440925))) (node (node (lf 6509830175) (lf 9371864818334892130348) (lf 6509830175) (lf 6509830175)) (node (lf 14295867589) (lf 1103503968992739416) (lf 14295867589) (lf 14295867589)) (node (lf 128108474425541) (lf 6272631657866327261206) (lf 128108474425541) (lf 128108474425541)) (lf 3375445))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 8412724216084984234060) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968211596) (lf 855785093397463048) (lf 114362968211596) (lf 114362968211596)) (node (lf 2007219) (lf 828753601639006240) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 14227767307) (lf 5436219409) (lf 5436219409)) (node (lf 2523172) (lf 139652607492186) (lf 2523172) (lf 2523172)) (node (lf 52232775720983) (lf 7453223273088327909388) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388959) (lf 7453250308979743342630) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738724379) (lf 7822284264148849655836) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421857) (lf 1103492969715548186) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202833862863) (lf 828755799856988180) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 972881985465417790) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 6124985639985762959368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 8191120063133374562326) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375457))) (node (node (node (lf 221195) (lf 954865384644313146) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 1117009263874195540) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 7674755336560062316552) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 972878685319921696) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 139647037456470) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 7674755338759085572108) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 7305766428382346068006) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 116558702215196) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 1103496268921569316) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12986944727638820388896) (lf 7453340371076686266388) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522875) (lf 999913478834339920) (lf 3522875) (lf 3522875))) (node (node (lf 368677) (lf 1026922976333447226) (lf 368677) (lf 368677)) (node (lf 15638077637) (lf 7305586267904576503816) (lf 15638077637) (lf 15638077637)) (node (lf 9076843046387410583718) (lf 1044936278686892054) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309935)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 3288653861) (lf 119859653066816) (lf 3288653861) (lf 3288653861)) (node (lf 120410416455883) (lf 8560009900915381501960) (lf 120410416455883) (lf 120410416455883)) (node (lf 15168258218) (lf 828750302701420570) (lf 15168258218) (lf 15168258218))) (node (node (lf 112711552966797) (lf 1035933476472012864) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 1035947767908483158) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 7453151215494289850380) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 828753601907441700) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 954848892909928580) (lf 1144037459715145824) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 1103500665089097736) (lf 12953559213) (lf 12953559213)) (node (lf 122060489179290) (lf 6125012668180596998164) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293455) (lf 7453367404769078444074) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413179532) (lf 9372062967922403770396) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55530505150531) (lf 134704134553680) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789635) (lf 7453178242589612261398) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 8781695118660283990078) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 954848888546885643) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702001000833034) (lf 8412670172889455689804) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 7969741112153366380552) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 999900282681540634) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695919) (lf 1144026464598868044) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 17046683734) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429617172) (lf 6272586616372495335436) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17181868220) (lf 972878685588357156) (lf 17181868220) (lf 17181868220))) (node (node (lf 5972959255) (lf 17046757502) (lf 5972959255) (lf 5972959255)) (node (lf 105565935583406) (lf 1103478675661520916) (lf 105565935583406) (lf 105565935583406)) (node (lf 69825498701911) (lf 7010501419716539875348) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 7453367408067613327408) (lf 3211553) (lf 3211553))) (node (node (lf 6510092321) (lf 116559775957036) (lf 6510092321) (lf 6510092321)) (node (lf 14295801989) (lf 5460866824533992112136) (lf 14295801989) (lf 14295801989)) (node (lf 1099005867797004452) (lf 7969732112650693017622) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539285))) (node (node (node (lf 188423) (lf 1144000076319801372) (lf 188423) (lf 188423)) (node (lf 59926403964941) (lf 8486529206778466173004) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 936849886690279432) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7453250305681208459296) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 1144030862913814612) (lf 14026940557) (lf 14026940557)) (node (lf 4228177943) (lf 9150612004428334268512) (lf 4228177943) (lf 4228177943)) (node (lf 103367511432038939215151126) (lf 8560036924712169029644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061708850118878) (lf 7674638259462424887334) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 85232590957989897410068490) (lf 9371810766343270563868) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 1103492970118201376) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621479630) (lf 7453277320681902964756) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424565) (lf 909834889216999492) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 139649520484396) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 7453151213295266594824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726957799) (lf 7453277321781414592534) (lf 135805726957799) (lf 135805726957799)) (lf 3514795))) (node (node (node (lf 1269899) (lf 102260353220619) (lf 1269899) (lf 1269899)) (node (lf 846773498580123812) (lf 119860995244116) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 8781559980984648679432) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 7453340377673756033056) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 1008926172627337306) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 134704670924888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354476007636) (lf 8781559983183671934988) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 8781505954281794551846) (lf 3318163) (lf 3318163))) (node (node (lf 10478164980977407000588) (lf 1035913683047989276) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1103478676869480486) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 7969876226739257507860) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 1071975470918910040) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 15637979273) (lf 8191029983444245594120) (lf 15637979273) (lf 15637979273)) (node (lf 66527500755045) (lf 7969849206241004863510) (lf 66527500755045) (lf 66527500755045)) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 7046832167) (lf 9150593972437638709312) (lf 7046832167) (lf 7046832167)) (node (lf 13893198019) (lf 7305649318299359805448) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 828753601236353050) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 1116998270033264704) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 1035951066443415638) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8559955859918876213260) (lf 14698586323) (lf 14698586323)) (node (lf 9187586568371679461560) (lf 7969741127546529169444) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 116558702747780) (lf 15301927012) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564735) (lf 1103463281961631756) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 7969687075554907602964) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 8560199070791429079082) (lf 3522841) (lf 3522841))) (node (node (lf 6375612447) (lf 8412580083304722071596) (lf 6375612447) (lf 6375612447)) (node (lf 11953940565910645915652) (lf 134706147819630) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859779) (lf 828750302432985110) (lf 1859779) (lf 1859779)) (node (lf 3342667) (lf 8781560015069509140550) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 85771235803164) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 1035940071327055948) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 7453250292487068925960) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974931) (lf 8560199061995336056858) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 981901276059746388) (lf 2214731789) (lf 2214731789)) (node (lf 105564995961004) (lf 123159932829786) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 7453340379872779288612) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972860937) (lf 1144050654123114616) (lf 5972860937) (lf 5972860937)) (node (lf 139650796044462) (lf 1103473178237517846) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364451415) (lf 8560027921910960783380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 7969903263730184568880) (lf 3522857) (lf 3522857))) (node (node (lf 123708011454621) (lf 1116987273641639980) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 7231754255613330292744) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 1237127) (lf 981879282806915083) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 136353133035596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 1071957875511640072) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7674638256163890004000) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 123154631229526) (lf 11879587985) (lf 11879587985)) (node (lf 170432221659158) (lf 136354475212896) (lf 170432221659158) (lf 170432221659158)) (node (lf 5973401685) (lf 7453277316283856453644) (lf 5973401685) (lf 5973401685)) (node (lf 1148553160883421374) (lf 882806693175001126) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073868947) (lf 8265060165114212745244) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 1103473179177041956) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690051161) (lf 882806691967041556) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359031) (lf 999907981276201030) (lf 3359031) (lf 3359031))) (node (node (lf 11476983971) (lf 9150449853951027707962) (lf 11476983971) (lf 11476983971)) (node (lf 13356277897) (lf 5682272789415183171592) (lf 13356277897) (lf 13356277897)) (node (lf 128108608413863) (lf 8560081966206000955414) (lf 128108608413863) (lf 128108608413863)) (lf 3424613))) (node (node (node (lf 42334217805837) (lf 1008908580441292858) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580074636) (lf 8486511196778003169364) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513254010252525584) (lf 8560289124092278980616) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 17114783975) (lf 7453367399271520305184) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 1117012563415990362) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 1103466580228128776) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 6051207677487115059220) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 7674755353052736733222) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638235) (lf 8265123215508996046876) (lf 103914654638235) (lf 103914654638235)) (node (lf 6644359235) (lf 134702523875376) (lf 6644359235) (lf 6644359235)) (node (lf 141302345375905) (lf 7674755343157132083220) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506497) (lf 7453367415764194721854) (lf 3506497) (lf 3506497))) (node (node (lf 1026915284114751620) (lf 9150611983537613340730) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143113) (lf 828747002958528520) (lf 15638143113) (lf 15638143113)) (node (lf 136904835916005) (lf 7453376400973216923670) (lf 136904835916005) (lf 136904835916005)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p35077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc1b551679dc6459616b8de68f3f1dd43cf51638e061c864048720a2c301b40608259006e02028afc27d22bb0354162515b804e0f0a8acc077228504ae030812aa2af0a9c84c515583ae08028a9c0ad0ab5430e8618238a2a30114813514f819e115c05247158e2a02928a6c0411ff9452e020805d211d45260228ffca28f0d8c171514581c611a405c514381c6450623580b8a15342a40424947864e251a89fc12b002241ea387c29d05891bc605286f10e1d44f602a80730df2447a89dc7230f1d44e60b481c2a26f02dc19f4717814a1c5c3e587ef0d76189a89ac0e3226144ce3c7879b90161e6a898c079052e02e2897c363038544b606a912b80c20a6405c5129815a02dc160512788d6156a892c02f0109448e05287170f961fbc3135121815a0b1288fc45300aa0df41e5511d80aa0f2a38cc7190149446e38780a4a2331e8c23e49f3824e27ca88bc04f022944562b284808ee71fb43b95091849a0af2379c00b014a424437951138f961d227f5c56508ae3faa888c7a309011e263fc8788a21f076413d47978eea1e5a886c351058940860c39020a15342a4052510b809609ac884c1d903f5441e38880a4a1270bc4052909302a144161b182ec9fd702942408feb0e1d440e1938a08a203035415e50ff85d20dba87ec68305d143ee28e849d0a66140a87cc53315b142160309084846701c411950f7856a0d2287ac323068943ce40f876990221da2878c7ed0e8d43be02e90ed808641ea812c05d0086409286dc0d521b543ae06f82c4a1d31eb43ba870ca1cf1d243e5870aa1cb035413882bca1c7037c870c2990589437e03a80d504e242c286ec7ff0ef5436e13882c0841b0a6410650d98d12435e35787fd1022203a86ac22b0eb21cf63f9873ca11b017c846508585324212869c6670d1143460fd8271032d433e40f87bf90221efa3ffc8010ffd433638b80a48f6320443d85063825e0b423b3c34520c61d9a360c6710a6e1b02865c32905e9422606990889037207440d906ca19311b405c50a781a2429a863c05f0251401e1a99006a18b08d4861c0a521221d0a3a0c8090e8104b602f812ca1830b3c82b82f4a17f20743b350bd81c242ee2bd81caa1730b3c85bd06b0d111c1640587049f9f191c3578fcf0fe942d638086c0a1671c0483650b180960262857c80b0e8542b60df8374a15706640b680a5010642a638788090e05429e03a804101314296020804303291be63cb80a50df21c62389c7130149428e05283cb0e261e463fc8790879f0df426a83cea14301ec84fc46701711d4615b86f78dee1d4284ec04b03f5422603a81872111426e152909980c2083284bc7ed0e491c8e40587228f1b20243c6509582a60294849c7232123202c388416580ee0592847c0d100d142360778128a117010403442058536035416041fd83fa004c102416780ee03dc0b3508980920262843c061054a42160eb820ca1073efc343508185363fba83fc015005207ea380c81b0e02203640686aea0fb036c160507b81b201a283cc07702cd3f063338fc08ecb198c1d784c08dff1bfc3b25057a0ae1d9a0f1c1e103c6197283bc20b1b8941d632f84f30c061a62839c6630d6d41c629481b30ad541be046844e82e7053c0b9506d8cce416a824d0490ecd41ae3fe875590221d5237dc7ff0df61dec1a246f18de241a63d1847ea0cf02dc2ac5065a01e00aa831c7010eed418633986c0a0bf06dc1a3505d8eee1d7e40e875ea0b71a8c36047578eae0d1c37d877aa0b3206c82bc81d0ea5415616890118d5e40443ab5053824e0b7a828c20b05b91fde3fb8646a09f1cbc3d9c8010f651ef63de881d0e551c7633d86d88dfb1bf438e504d8f861f5c3b6504b903a1ef2824c81d0ff5411e0df8588a08b1bec3b182dea0871ebc3dcc81d0f714106397903f90021d5a81ec67909c6049c26b503b8c963f5281cc2a1049540de1cd800b0f0a20243775035883a111a3e9c5690ffe20043e950338cc21302818c6e10d3540be339832705b940b60ed81d9061940ae0ec8269049540a61988308a04f0174812c0db00d1408e07981149fcf0e247f3502181de0452350c6e70d41407e08a802504014076189830ca03702b42a950198dca405e18b86b6a02b02b40e245dd8ba6177432e5013816202d401547df8d5e1f7c808c8011025403e0ed81dd0cb9403633d8554a017018c34c867d07ad40264ea8313140d401e06c81c2a00b11e405c4d7b81ea12a2689cd8d1a2613446bd50038dd21a82800c67d0d3d3ffe06c81c49ffb03647fdc05d00d13fe60778116839302a40e44ff789ea1a827fac65f0d413fce32f867b0d393fc61b080df05853fbe06f836305893fb623e878d1fd720243d14fe9853a18e27f3c07b08de10927f2c57f0d6d15d62ba86b69fc7070c0e28fe18dd61ada7efc57708d6155a7eec66d09da1a2a7edc64d1fb30c6c35b4fd78c9a3f5618c86b69fa714047e8c6af0f7a3f3e40e880c9f9b077c1254fcb8d1216ac3fe87dd90221f727e4c6af0e9a1fcc40a4fc78c9a1ada7e2c51d0a053f0e244849101713f0634486bf1f7f1fec7dec81d10353eee33584e50d153ee607f81629f6f3edc54084dd15413ede27084e714d93ed6336868a9f671284251802a9f631a9c19082f2842b077c14f82149f5f14743528533093a14027d6c20b0455) (ReplayFast.packedGroup 6 0x70c0e58b130316466635b86e705d5465e0968cb0a32b08e48c9c2ef066d46460b48080a1e3054487882389d173a0c22c84571d161b54743518fa01e080a8c6c57d0d6d462e32f82e6a31301147fd518785521b5a8c2c12d17e1460e2e2918186f20f2a8bfc46907ad45f66658db522fa34aa847cbc1211e2f5c8bec035010145ee8a58c10a2eb07ec0ee8616a2e7012c0698275031602628b8c6d50ab1451636a82a90679432e2e283cc9e032d1c35b4eff855202e277cd1451ca23be48b84efb902a408c08a85b101ea197434882e89df3032c0cc828322963354128816d22d23a6c0228ffb01ba3bfc8658d45211a370402b81371e020fd41f48ef91df600e421b84552115432e09790caa2e330cc8b5c13b1a8a423409a8dc0a2d300dc0e890e78102439c11a5145814a3b8c89ec35305c544963578781068d0e1e1c383850cb944760d28798a237116423f511585521b2c19e4ff38dc23fca865c12d1b81430616e90b58ebe1d4a859c0431ff542ae0b790a89e3301240c38f18a15303a43934749851a1d22845c06d2151418635190b4a03f02fc855500b819e11fa7fbc45b22791c9e14687269f8b032423e4fc188ae44521e7c45d079d207635190b290331a8c7e048178cbe402a40ac04f203d204606d908a901f018c8a2480b88aa4472404c06d2249200635390c08ff31a9c86547f7809e07ea3f9c6a320c11fc632f8ff68a131a9428445058d4a1412280c6a50a0105460378150810b01b4042408980da022211ac0710469054e037815282af01bc0ab43cb80b60f2a040c06d0101104603984108793016c1e443cd80b60f320aac06f02a9103e039840e882701cc209408380da020a043c06d010d08e60388238882b01cc20a46bd8d461af2179c6a705e5141e35285068a071a9428147ef8d4a3f1217cc6a705f10bde35382f685eb1a9c17a46bf8d461afa361c6a30d8508de03882368fdb20043fb476390021d8a3ebc811101d1cb6408872c80171fe400547999012446a377c8090ddd1e0e40487988f031e0c3c0476f8f061dba3aec7830eb91cfe3c1873e8e671e0c399471f8f061c7a3eac7d70fa91f0e3eb87c28f6b1f5c3da47318fae1cc23f4c7f30fd11e863f987a08fc31fcc3f04647903a191a3bac7750fe11f363ba87cc8f5b1dd43d6478b8eea1e2a3e5c7cb0fdd1f263f687c88e731fb439c478790161e1a357c8190d5d204e40b86ae901f203c35747f5902a1aba37ac8130d5d191e3fa864680171bd400546ef8dde002a106c061041943ee35290fa8d831a8c36050758cfa41d281cc079207140c632f90308d43197c35050018cbe4002811c04f204540ae03c902aa007197c801442580f6109204fc075013d027603a809c8b6f19842db421180c20842107c061041d084e0308212849701e41254fcd80f23f3234cc65f0d31130e33184c2813701d404d409980ea02622dac6610b6916f633085bc8b7319842dc45bb8cc216ea264c6630991131633184c48983198c26044c78cc6131a34dc65f0d351a7e32f869e8d3b197c34e4fb980ee3ee20b1c07702c5058603b8160842b018410a513f8dc61ada876c2a921911d3e02f874ea163165c1c9508f97ae05bc5e0412980be04a400880e71e6941ee2cf802a9f031bb435b42ab8c660aaa3a6c7f30e993c6606980750132070c78c8f7f862e09da79ac0d300ea1c9c0b48099038a070c37583170d6e192c30b40a5825a029278cc0d300ea02640e281c304ea3f82781c069027a3c7271dc0dd07d638f422a8e3a9c73039c07787271b6b36d40b6816b192d36d6665816f1a551d2603882f104721d243e5870b0e4e000c040477180be44fa3a1c251049e333a393c07103460bc48b881508e23010402f908e8a831bac80b40a58a821c9c7788f351c723c546fa8059050a01bc0d081d30ee239dc065914b19d609440b682350e861d2440587cb0e221c2c052808100723dfc1f883df1f1611547c04771842e452475f474f808241ea393c7271daa0b5c6eb4727a2961d3c39382d71b9901a6037805d00d203741fa83e91e363c5c78c8437007211548554727850e01c40e982d71b2e32c40d182f10182094411c87490f961c2c39387711b4a05b4040800302a11dc68a482171b691d3e143805d1d9e38846e08cd500e2068c17880eb04a208dc3a487cb0e4e05440b6816f1ca243b46a245418a8245d2392c06f22e515063a791691daa3b3c6198e211b8201c417881a301d61c940ab81510a8204d4728454182d201c414380d3216215048b58f028a831d0c40587710e221502858c07100ea08e411b81d1049a42c474d472585e201c414387250fda1d1c11c8237039a0744126909d1d3545ae09c916b1e0145e60378169030e05440748d0ca2ef04fc701516b8ae607123a7d17522d645a476a8ecf186638846e08cd5050e01c417880c7034600bc12882370e861d2440587cb0e221d3c3b8870b010205a40b68e510a823c0c8a78341038e15cc09c8f00a29f0a1c15b4541818e015414380a5229e150477f832d068204e40e3857b1e010f5e03183d6a2eb3bc479a821d18c145ce0ab9171a1e208e28b7c5730ab145b680a8558a2d745ac71082d71b2d45ae03781a322d23b547678dc119aa0a1c17880eb04a2055c11b90f1a1e21c928b4c2d71bae08745f843739e52087462a436b86e6)) (q (ReplayFast.packedGroup 6 0x1a466a8f8b18aa01a466a8f8b1c6601a466a8f8b01be424c8a591b505360d5c8dd509381be3bee8a58efb23693e2e1458f8b180245448a68e9b1c3632fc0b486949f170d8c72880df0516074c02c80711f162f5c0e181cb02d246cc14d812d17e206840998c710ae631cc22b8f989f17037c8a8914d1daa3a6c0b48f1f999e3afe67586951d7d333e3938ccf01d21a5464b4e9b81be44ba728c1d318de38f46bf80df229a3b5467790ab1f15335666a8c331d3645ac7284ef1871a0e2c32e4e9b9dc6451c0344dc180e20a348494cd580d2409466a4d4580e20a3417890c299ab01a406d8d4519aa394409791851b81335603491511d36351471081d101b6453466a90ab1de13a8e8a48ea304360ff478f51c9a11a32c28e3c29b2355462e1b181c723163f928e2ce6b23870a6c8e0c351235546fe1b483610d6d04a60e981289c7f452470d83fd043638fa8ded1bd017e033467751bd9996030c74151bb832a0c6c15e51b9a1de31528dbd1b701d21c9c67580bf1ced46de69580bf192d46d67a581d31a7546ce63090a917ad46c65eb816b182146be14d80df06ae0af28d6c16f02da35448778e56a357038c1624ea9a22608d412682be99ef33bc22c845719ee33cc36a8ea8a353115c3cc51a7853645728d2c5770395468e3fb91a1804a04528cfc35d0d6d466e0b78397049a0b1a8cac19504de0b1a69dd19519c9333e66790ab1a75465e82e8344a32b42ac6b151878c621b5a878cbf118aa42348b38bd705de03a48784f999f32441a8c2d0c700223fea8b4c5950b69459e14d8351066d401e0cc81a11b49401614581d300e20164866911323293e8e8a68cb09f37464c8784f99857a42bc12682349e830d8c7194f3f8a3a1bd279ec29d05793ce614e82c09e6f017c05c4f1d8346066473b4f1986ae3c2e14d90ea9df70d5c0e14ef986c642348b34ef19de23b5614d835705893aa614d8d969cbb0d4471dc29b0589375e14d91429b2f18e46c2c59b0c2d355e2b3847c988f0de41e4437380ba2042034c06906e63ca25c3c05f21d90dce03483731e19022623c808896fb11d41eb4b57855240123a2c5950c2d0dce0348e3316fa074c142874504a208d488980c100e201640348373033205b48c390cd072e00e462a8f5707e23d9422a83df1eb51d160348e3300d233941b980692296315409d81351ac602968468de681131b547444069814a2d5c0348ed51e16022472e87451e32311a3a2ccdf1daa0a2c7188e5d02da02fc34a8ea900de01640228b87211a375c7fd80dd1e7a04dc79f83f507d23cdc79c80390e892e1e66f8ed5051638c472e816d017e1a54754804500de01646ab8035027a3fec79f80dd07ea0fa479e8f371e721d1621b8455203d1a5612991688113022462387451aae0d4c5c3821904423aa47a0804f05da3bec34a81890d6d1d16098812d1bad0e5e01780bd21cd02261a98f0b03a60a2c02c8cdf01b2452480381cb1d5209e40b4803704a608d48b487452226030c3858f3d01120fc42bd90ef1e7e3cdc718806f1aae132407484ad0016185c1cb8595136501a65ab80a516fa01641428ef9019601a47158cbf00e2074c1288235215e361468e908d1b2e066c8838e3b026a300271dc2851c5632fc0e98d851a3a010c10f8ffb1c7638fa6c2c0cb02e200d48c2406980d23614781c13b026a3544703d08d1b99361614281d31b0a00bc8c34d858276325c8468135196131a60278115023e00941da820280d3032c142805918d2336c61f80691b9a42348638d5100223c0a034c12f026e354478e804300d133d621b808298d3465c634919b19ea00d401c821f1b0a423470383f71bf536166c283f71ae533d667a8cb1027a423464b4c69a32e00b40e9819900de032c0d6828500b204bc09b8f9917822f5c6388251007208d463290af097e441c08d801f07da03946348c6e9f3304dc67a8039043e3e6c1ff83f71f313e6e7d183f51f35465e0e98285230e2f048cb828503a6461c09b8cf599e2087c1ff8cf4a33b02ac19b519b97822fc401a908d17ad464606e8ffaa30f032c0b6918584a2439a77ccb7d050a2d5c0528ef91c5632fc70c82510182461410e8c00a30b45248038e1b02d245a277cc0a506e644f472b4b7d9c423be47674b57a2962d5c6238b7d1e323972816c2cf0eaa1de41a24f19827604d46ab908d1bad2df65c3812d1e32375c0988d5696af452c5ab8b7d187e30846a8908d1b9a3c6409a8e5698eb14642ad4c21825a04c46e64b57a29602948168217043a087c6108b13180231d40258b5706e545f613a86b696af2d5c5eb908d17e204dc77d8c71031a1a5c176835586aa1ada8bdc13b1a3a423409a8d96a11f04b40988d96a05b3be47104e89855218e273fd02d03f531de0b4811498d3114422a845918d231dc0318efe9c8b1f2c3124b57825e46123a1d187066d0dce77c81d30506029410b821d043e45ec1b98b57199630447228e6b1d1209440608045046a444c385917d1df605a41fb8081007239fa1b9c21f043a085c0e9874321de44f41b94ec587020f5a3a1c2830e8633946b18251018205bc01a90e68e870a0c3a1823522261c2c84780cf01823b145e083fd19e9423e8478ffd2292401c0169191199d1d0e128874322922f02762cc6f22923b128bdc21d22f6466c8a68372a33708741a980d32296) (q (ReplayFast.packedGroup 6 0x42ca34ad02518e6409416b91c318c10dce14581d317ae0dcc1fd8efa86e7017405d88111b6a39748db4155814a000c03491bd02aa0dcc0668c6e814b1a5405291b88d2b029471980a5000602ec66a806916260d5c0e18b470d2a06525a3c29b1fe12c4e8b58c548e4b0d5c0e54695a2963152052c00319aa0294600914d197e030c71f8e3c814b04b40528003017633540e9806906c61a548778bf1238e03ac0e98c6122721c9a34ac3630d2a42ec39246959a1a1a5476a90ab1be91c960758b130e4e3b543924b1382d23a6a392cd6f02663e32052c00300d202940d680cd237a0dcc63740a5800601a40aa80a500061c9403440a5800601a40aa800319aa01a40528c5522962c4a052c0bb1daa0292589cf6501863392392c0bb204a2c4c63780c3178242240c382731fc51a567d18bf082ab30441b991bc814b02ec0e98e5101860d8c0e181692366453464b90a919d5000e34a80a5000645ec70c4003814a1a5466a8069168e000c0aa908d0536471409a91c11bcd05560348cd50d2a02940018b4702aa1c923a4c0e305811c968468f1d03a6016468e8d451b06050409a8e031c0a11841f08dfe8bc700bc0b6808282ab02940348cd50d2a000c0aa8b468bc3168483d4155a11a11ac78e828b03a6347417882390e8e425c3b98d83028204d470185710bc21ae419681b102aa13e42a945e18ae210e623585588007000c5a38439211a0a6c14581d300b201c480385e3026a379c75f85e08bc70a6c14581d300b201c467b8e6b0bc343341a88ea888732d1c846800305360a2c0e9805900e2401c21c90cd222608d412685e3026a17846f345e383a60a2c0388059219a444c11a824d053639ac2f0c351057d10e614d8439026a379c70483510daa0cf221cc451200e0a6c6d28e8b01d639ac1a8833b0ab60bbc392400380062d1a076c5e10bc61972001d08d1e3a074c02c8d1d1a8a000c16b8ebe8007074c1458d1d05e208e4889870b0e8e425c78e80591a8a11442988ba10682360c09a81b11c022d24704872702aa115414e800301da37fc6c380d519621d24041825708723f4a6c3c063017201d46c38cb09b070b5c6d24d1d9cee04d46fa4ba18516074c02c82f11a8a08e42288747212e1dcc19682d70d7236942ad84f902ae055428c80e702d205b424f8117009232c2392c4f90e492d1e02c81d305162d1c1718ba099ef3a0c22b8e86969f0a7405c4b47974204a41a88f1d168e2d3a5d0cd63027639aa5a7cd6f027639da5a3c05f1a8a1144863801f0022039c71c872701aa05a405c82b9013104a60948da502763432094c131026a34aa052c69500d202948478d1d1e8238cc5a780df0386072c0c49198814b01a406f869519aa04a467b8e3b00d2335434a812919ee2e845a380df03a6070c0e581690af6360c0524d87a1221d225a3c0df03a6070c0e58169031215ec6c1908d168d360e07581391b0d33de1ab8d82974301a466a86950252037c14581d317420d5c0e1818719ee037c1ab81c302d20a6c77c8ce499ef04a406f8357038606240e5829b0516074c02c8071211a2d1c0d08f9906ae0a6c06f81c30252061c0b4828b03a6114415e8cf7049a0e5a77cd091072d2e8606f8d831742070c0b48f4b03a61c9c07380eb218e379a5d0c0df0386072c0b481891df22e848cc4ef981be074c02c81a31a8a1c9c075870f1df12d1e5a391989df34234704ce0108b238226c1c3631df23d2a69dc1870092047c33191be8253037c6c18129199f3d2c0e98ccf1a7504a609480df06c63c060e5857b025a3c0409891769e03343409c8d809b0f1c9c7c6412981be04a46c1c29b06ae070c8d391ba98e331c46f341298252074c7a58d3b02523d2c667c1d3051645946b190c701d2004479a4c718262358a094c0df06c604a414d81c32376037c1b1812903960a6c0e1833d0dc604b40c58f01034204c409c8d7f1b0215cc80284571b0504a61b180df0516074c0948c711ade466c6754c7186c6037c8978169232a333a094c36301be31c400881291ade04c48638df482530a2c0e982f1034608e43a381c3212e0b5c094917898e30d8c06f828b03a601646388d871ade2e8409f8f8d225e072c0c5918c9b0f0a2c0e9805905e2068c6a2823908a21d1c84b82d71b0d3afe70084571c09361e03a81c30172017c8bc4c7181be0a740e181cb031631c46b78ba1027e46347c64c718346351479a80e91afe11646c3469599aa0a2c0e9806918e21a546008c1117ae300462a8ebf18c20a6c145819903a60d448468bf101d6397406a8bc102da3e6a75fc2d718e742345f84bd7982206645eb91b1025e43c48d9469599aa0a2c0348c73204a1a52639c0db2166454414581d31d7e31ca77dcd631cd604f47b34ebfa2a2036c02e88111b6a333c72e8ebe8d2b454470c8d1d1c360dcc65f81710d2931ce8a58db5212531c666a806901be3e2c8618c7085870a6c1614c7181be0a2c0e98efb18022f5c78f816923660d5c0e5857b0aee31c46398133034a43c278fce9b18a93bee14591511df6386c78f81690d2a453465f4f1f9d3638ca77dd1510516074c77d81691e3d3fc618d8ff09e3f037c8a68ed51e3d3bee06f8e9b1df545ae8a591b49f1701a406f8f8b218743bc58990c30386072c0c4919918a9451e37386b6a1870d5c77c8c60a127339434a8eb29f17) (ReplayFast.packedGroup 6 0x7c0078115239e01e403b8879105e0b443a9875f1a2e20fa67dc07b00ee474243cc01f001e045405780212132029c7fd91cf00ea01dc6818879024e34045e38cfb043a0d8c6824d03803e003c08a80af004242640538ffb239e01d403c80771a06049c68481c523be06cc46f4d0990e6007c00781151daa4792439c87f10e5340e6818cfb06a6342243fc107021a20e2439c07b00ee21cc43f852d0a3e211416885190a2e1d4c24a883f0a621ee433c812709be135a439c01f001e04548e7807900ee21cc16887530ebe22f468bc679024e340c16f487f803e003c08a80af004242640538ffb239e01e403b887f105e0b443a9875b0ebe1ed468b91df23c22f1c093883ea3c304d40a08d0305be18fc25851df9a462f2c67e82d7043a34a41a88d249a2f0b443ad86fd003e003c08a80a71ff601e403b81ad06a607148f384f523c2478a43fc01f001e045405780212132029c7fd91cf1a2e0b443ad86fd0f6a21fc8ef81ad06c60d4c8f384f523c2340410e8d04a3c3478409c91e985ae351a8f3c14317aa0b5c5e751df80ea01dc67d812710f121fe43f8f1710f1345e00f800f022a02bc0109099239e477c68b4cfb99f632040b68cfca3cb473c05780212132345a8f1cd031a1147865ea81391ae1345e03c807705a21d4c8f08d03024e0b5c46d814f1a2d340e68182f119f547863af90bf05ea053c46d90538cf2414a8efc01f001e045405780a71ff6473c03d80770a2e1464298849523be153419f91db11e60b44194875b1a122f543da81390961477e8ef82d10eb61ed427484b0a3bf476c46f51dd892e137c25851db8a5a19e409384df0212135c82184b0a3b312c48ebc2d123ab1d743db51d380ea01dc0c951d1893e14628e7c01f218d473618b8075001e01e4010901923972c4c13e51c9865224128e3c27b015e029c16251c5801e008410051c1a36e1a22458c745116146f635387d6a37319b48dc5045a08a20828ddd1b705bd46e616f868b236f1bfc403481d8a620ca440e51b58a6a140a8d9d0b505bd46c63f68820a35b02bc05382c09d173a2c25751a7853245e28cdc04d013946663aa87d704ba0b528cac1e503ce19728c5c7bf0fa215aa8bdc071050643328bcc1d7041d45de0718492a2d7172c1e6516780e611743cc516584523baa8a0c29103561c4a89cc0df017144be14b82c0a1e30a5c13290e783b2092a861c29b06ae0cda40dc81b0ff542ee7f180b900ee0c32855c42d0852324a854cc9b02723202849d0cf0a05423e171869ca10303840698c98a0f713f42075033809e046a803c5e7041d401614d83369fe31f544094fe380f20a8405c4fa380a616cc1004fa180a600aa7cdc6e30dad3e6615d8317011e09ea7c6c28303a2093c11a4f8b88c617041e54f6786060a8419b42c7860640e215fc2c701560afa7a5d03f0ef53d061948fb51f7e416a79ac097032d3c7e78f83749e4311e47f44f1f9bae162278ec20b1db93c6e2c685aa9e2f125c26d84b09e2b03c40b04119823e004408c4f0d875e1322781c6570b693c06150833c9df7127c2604ef9854640aa76ac4f11ced3b3e23c86389d7f035c2494ea981ae0272751c6990ca216da74dc75d059d3a2e3da88129d0f06b42c24e838a3a15aa73bc49f098519163d887dd0b5219142574e578a7e1422728c49f098d38fe19182f69c7b0ed42644e3b8dd6160271cc32705bd38ce1dd85ba9c331dac81f82d09c13090c80e4e078b2a1842702c1bf06dd37fe20e85129beb057428a4dcd876a40ca6dac5350a093696333868a9b0f0ec42274d838f0e1e926b7c6610d6d35460db856e9a57044c2634d1d8b32165c0154c118a523042686c6530a2533de18986b697af147c5eb4cf1a1ba0d1a677c1bd017133ae087817699ab13743454ccf89ba30fa665d0bf0e5531ce121861298e31abc31d868a98c3090c1834c3fa1ae1a2a610c6d306113046037806d036a05d2600c7ff0d152f5e24c850697530a84181833e88bf01cc22f8798974301d406980b8970f00440fd4b4f809a026a5a4c7050f1d2d1e07091409627198410048118b361842393c04101351a5607b90c68aff01dc2a7854d017200640b143738a1a3ee2139c5c10c4505562d983c307e6130a094c0f102f60582062c28b03a6439a052c0c3007210dc042406982c2059407f8512800701a40018ecf014a30fc0628f031cad031678680c51c0e0b5c8408f14818b029461f8c211aa102960528e5701b640946a88ffb025e00448638dcc814b01747518f1b014a030c4088cda814b38ac78d80db00ba01bc02c914d1ffa336c76a800f005a011c8d68f151e2e0a440d1843701061c0c3cc845108b22d3c790400380d2335400180bb014a031406480bd02aa3a0c6658e6b03a604a4139908d1b4909ce16b91c31ced04a670c81291a5609cc73b90c722ce004407c901d061a0c5404c427381d2041c393415582aa0dcc71983730afe339469d9089030e012413981c7023e198c7f2457f86e631c46728ccf00ea017c14d8357170e375c0e181cb03160cf42bf86d70c923f921b9c3631e020dcc8e48139217633c21b9d089030e09cc8c5415599de3d945d48363025a380409881391afe3e84844818704e646340e340a5800601a405281551802386402e80bf102232fa0aac0a500063354034815506e61a5462a80030176)))) (q (q (ReplayFast.packedGroup 6 0x17410d822718693b26030805d18f23c1c10c8ec8a42f1b8433d865f00c2017481883f924323b9462b821d1e561adc1b09216a43f018c02f805d1bca314c90ec1351cd1486e10e82191d49486605481cb242f017c02e8de918ae04d4736521180c601842c985eea41f018c02e8c53240f08747935203801a006c10051fd892e477c821903ca3d71ba432f80b30152405c16051df821a3c5a8e5c6b5239547667fd80132131458e07e80f3032103a606181a502de13f467a916301d14746260811a898b005400e802300523ecc26251cf8f121e728e4c59b0c3145fe05681caa2b718b42cd85e8a1ab110c7f8c383084903a6074816f02a5143628690789fbb078c84c4fcf862a1ada77cc4fd02ad389602b81a921990e461c8865c9bfb03ec863474b846a1d2c3ba86229b9f47c43114d858782013c2dd4d39863633660c9819701e241e266ac107021a25aa659c107021a20d2657cd391a7a134467f45a98ffa1f742d4493b8f7a05d248dc3110d6d245633f86d69217101c8bf840a920b13cc3b248fd8c7e4762479c1930322012404e48eb8b2a1d1477c861091bf107422644ff8b2613fa46dc595047a184a46bc4190895234628e85350a01232e18d809704f5230e1d383b90055229e008915a91070c9c1a34873809a027a430c07b00f2361242dc85b00060c5c495820b00ea01e413d827d055a07ac86a82ce90bb082c775485b905e17d442d885d107e24ac2fd893490bb216c2fa80af110620bc8e780b1125617ec49a86e90cf61fc4475833f127624542ac853710c1216e42d867d00f601e449a85fd241d216e2fa8003062e20bc03a8079107e24d433685fd1246164c13e85b503d60b3c1da875d11a223ac4038cd490a719f441fc6e90d3515be81f82ce8007000c44142578f5e1ee426b40038006095c41786eb09ea1a7405880af00f601e4328867d0cf6485212bc257126913fe30085b48007095c49a86e923a2000c2b7882f09fe33ec429883e89ff15bc41f80030ade20bc27f8853816201dc46d8553114d13fe41784ff10a62172001c07b00ee14c428b856f105e345c46d887f00f601dc03c800309fa029c03b88df240620fa2b7c82f0dd221fc8e7807b00ea01e403b885b0a62231c461867b024e1a6c34e83f907e6000c434856f10e5231e03d80770a2d21a64348cb3085232ba439c8af0a6622aa434c42d086237f242dc85b105e473c05888690aa622f2434c31900ea007c007807719f621ca430c07900ee38dc7a882f1024e373a42dc82f016202bc03b88690aa6218433d833f118638dc7a883292392053c42d48c3918623dc29b8904918714cc29f891a90c31ba4417869d09e6218245ec1271bd9229e0a78e3690c320bc434885310c121fe057886580424262430c0b10aa601dc432882b10c2053c2998e3690d320bc67d84ff10d2214e374869b003e003c010860503fe045c43f81ef1a6915be03d807507f20fcc224451b859a197227fc0b100f601dc329867b0ab2146a12ecff10ad5095e8e7882f10d209742b784ff10a647ac057807500f2008403b8523029e1a9c7128cb91b2a095c357876f05ea0b5c84c8e1e89ff21a412e856f10a61a9c03d807909fe231c29687451216207630e86af0eba211227fc86904ba20bc2b7885300f601d403c807709fe1d1442588cb114e187403f852f1972053c46191e30a2e207446b48b18916162227fc86904ba20bc2b788530a5a212c03d807900ee185c32b851909fd212e03d807523f913fe353866d015e01ec03a8079004201dc30b858b0b36083c001884b0c3e01fc7e78cb909fe23f2425c8b1114e3f3c24c88aa8adf478448a425d90d223cc2b7825c908b07d4167456f99f61a9c03d80790ade211428e8fdd0ffa1f5c30e8745109515be03a80770632065408192011fb9097603d807704ba15bc292851d11863f7428b85190ff622f429884950f7240f22b7c55d0d4e20e466c84e70add336603d807923be18743a288ca8adf06b4353807b00ea481c3ea856f08f63ed43fe87d70c3e112c45848398632474a12ec82f0cda1a9c03a807910721494273868b0ffa1d543eb82cf04ba095466c520d8ffa3ed2479d20d0a5221a435392110c3a1f5c3fe88f31f6a138445e48f390d214a435392110c3a1f5c3fe86af0ede33ec47982f5029e3ed427088da91e733ec479814f11f923ce67d88fd06520c7c67d88690a521a9c908861d101a412c2ae80b100f601e487d88f30aa61b9436d86510c2d485631c8618a427154c36e521180f601e4907c7451245483629488690d4e139c904866d0d161ff43eb861d1245482e31086bea41301ec03c8744a40f20147da52059a4e346c0b68c8ea40707140d98e16a4031ff48ffc75505a147f6245844aa3f70b443ae88070d1547e603a807904f547de27784c0a3eb16ac3f0c7e10eb147ce08382d0a3c30c6403a807723c147c63e590cca3df0ca440c4ca3994632d416b8cbaa3db404416751eb99f623f28f3c7fd23cb1d54167482f905e0ba28f1c07b00ee153428b51e1837e064a8efc8c721ae3f72458c07b00f21874458482f8dd220bc8e8c3191099345e18c8d098dd22132681c4e910f31264258487382360652426c65f0d6d20be37491cf10e620bc083801f001e04540578021213213cc41f81271c7a41d44258201109a07cc1058dac905f) (ReplayFast.packedGroup 6 0x46c5e3821f043632cc5f48be3057a09bc872819685b3243405481cb120e13642b6847b00c6018402e81271126237446484f3080a48cc60b8c07181e0e546e385c505ae0b6446692311819312e33d903097e70c545f94c1580be01749104bd58a3a4182486c90709e624345ea860324a12f56483890d0d2e2f54030805f003200346dd81310236350a5eac06100ba30b2486c6e9120e15b423d865f00c6018402f805d003200342798405072a2434349811b17aa30546258229189a3722625c06100be312c6808db902760d8c6ce4c4b80c204d40988c7906c6350260ac06100ba0064006811b179e3f546594bd5920e13cc374806300ba15b423d8405072a2434349865f1a9236a410f821b0032003408d805d1bbe30545e8835105ae2f5260acddf016a0174006801b025e305462590431835305605a805d001a006c1b18c15180a410e2ac901903f5377e00c800d0236017c02e801b178e2fa45f18cb306ba0d8c8684da980be01746268bf89a930064006811b00be088410e8c4d1bbe34541b1813b1b55313600c800d02363134030805d1a9604c461d4c4d8032003408d805d0036308c90882011a922f74613812f042e305c1b18c4c9a9304c410c8d3e9847049c917490d920e136434d86650cfa371c8218d49119a17147bc48cd919a24344718525092e049c61149078ada11ec031805d081218149159229120e0184006801b243208049168da9248a3a7a916c219043a49241b18eaaa457241c171922ca453241c05980a900c20174006801b18f630dc9148dc724961b8434c922b0c0a0b146248201042e3092915c06100ba30dc02f8bf5001a006c3028201184a085c624835105ae318a913c497095d247e030805f027205046ce4907920e15b423d806300ba247c20486912431247e3748699244e4902483c56d08f602a4031805d001a006c0e58409123e1814100922b120d247e23d806300ba1024302891ea45707cc05480b3058a017c02e922b183604e46d8522b80c6017c02e821d17c648ac60f4ed389a236b274cce9904463b4a929c1f311c149461058926a49f085c10c8c48a49b1f84167524b816a1562918d1450be115b62b682e32461492602f805d248f36dc61281351c8d48fe10e813f1a6548de5f4813317a1241e006801b040236a491b923f09c607cc4834da980c2017c02e8c3718db371409a8e528adb31b46e392310ada018402f805d001a006c37486991b52490461b8dc50c0a080474f81351ca649161b182231db1490e030805f00ba490c5f2813f1a01490e030805d027204cc5e7523780c2017c02e9236a483181491f800d00360804030805f09c6241c09381f31b5948fe006801b0402018402f805d11c207cc91bcc19027236b26d4c6e90ada31b46e386991b52489e3019237245d47ae10588cc9b8f02d49134da98dd231b42b680b500ba003400d8dc70ab219ec8f586991892085c6d48c249b8f31b42b68dc6a47b08746ed4dc78dd202d46e392270d31371e006801b0c0a08048f5821d04323aaa636c56d00c2003400d88e717ee31b4784822104323eac7658da98c0a0802636c56d11ce31b46e38bf700be02a40e581411b51371e030805f18da371c2b688e70dd248dc91dc67d2473180c34c523789c648d6105890c98db15b4473813917ef018c02f805d18f62fdc2688c6ca46702a402e81b703963052918c56d243148be10588e2a45713444735229816a48a43708558a45302d49145219816a02a402f9219245a04e40a08ded2456367a916d219016a02a402f8f731bd604d4737922b83961ba4914c69d244f19ec2ac5219816a02a402e921903961ba434e867b0ab2316a90cd21900be0174912cc59026e2faa910d21724422f4c02f805d244704bc5f5522180be485c90cc05d1815485e90b81350276341a90bcd270262367a901c1351ce1384e0548c7f83960c640e24c4b80ba31fc10f8c4a97b7316c6f681311ad115b62b680b50ab2480c2798d4900ba017c5ed8bf70442384a8fec52523f92f6e2b680b50ab2480c279805d0032003490b811b024e2f6c08688b8a42f35240988019001a046c1108d929a93018402f805d0032003461c8dc70262046c6a452038d2e0fe47b751e58b3617ba821c0631ebd3d0e19387f31e6b0d14783c78110493b5e10b8c4c9d930c6c79a4bf382ba0642464c8dd036e224a2b6d2170d2e13642798bf307da15b241ac0b301520b122b6c2e323d615b441a88c89c1b0cc4682c31106e1232600c800d0236017c02e88dd118a04340938d05178e08a468a4835919220d48f287d091930064006811b1c1a04344644e0d83d6018402e8e0d0432086c5ee4835906a14942b44835835a1b8445c81b30cf2049c16788350ea60c643af82df063e47ac1b8456d85c60064006811b1d92043446288c9059e1d6c3ea856c919307ac0f985bd11913b26370865f18f23a761af86b69c1b352c69882251a81362e086886e98f3018402e8d2f1a4608845e54c6b9ab62f441108d40911f23140db888e9847135c82184ae97e702cc054806100be017400c800d18462fcc63c8f071c1a08747a182c506c6046c746812f1b152fce33d921100c6018402f805d1d3a31ac5f98c350b8a049c4714e9d8cbe02cc05480610452088476b82c520320b02611d20300c2017476492191d3a0884611521980c2)) (q (ReplayFast.packedGroup 6 0xc9c816537b893a29ba9bcc49715354dde28f852b148d4dd63e58794949b147c2958a4c8c8b0e6432253738a7e2a729b8c51f0a561494522536f821a4cfa9b6c0d301314dae324864b0bd1476606d91d8a6d30cc49435367a3ae12da9b2c5370d794d8e33b8646a6c3475c78b45118a2219729afc1f526bb479c7da535b8d461aba9acc7b524f94d5e8eb927ca6ab19ec36b53538096027a1c8c38f07214d4676b86aea69f0c44684534d88e602e29a5c4e72693043c99f53478096026a9a2c32722494d0e1568276a683139c99fc8fd23f54cf6193826ea677035c04d506ba0d61a1a99cc10f11fa4c9a99bc1eb059d4cd60f98f1aa667195481453318eb61d743da86af0c8612d22d4c61b0b510af629b82bd1e2d4c169828ad6a65f10040238408a50f4a1c36d532d82c640723efc7df0b554cae04a827aa65314cc352825ca64f4b7c34553258a7e1402991c1b312a54c8629b8a94a63f1f448384c018cce300298ec3171a114c6e0788114a6330c8495f53178dc24a9298ac327257d4c4e49b9311922214dc473529f8cd64a7a19dc2a106754c3e0a682f8a61b009c00a811aa617040c1685309891a02e2983c10d05a1451e32f9146a60b136c555530385da2d9a980c673064e1afa97fc103029a065297ec6e50dad4bce5eb92f30a0d4bee24b8a98a0af415c17952f98d4e415297bc7b50fc54bd633f85f2a5e7127453652f185a2416682c86bea5df0ec427f52ed83d60e542dd52eba3ce1a32953c331254d4ace35192b2a5d306d40bc52e7a3aa12c2821c5ff20854b9633e85e8a5c71d4c16752e18a6a14dc53252df8be21ff296cc10f25b14b7629f8a9ea5b7014c10052d9836a0b447a58348a5af033c37847cfa0961f3a96ad03f0f814b4e00a8200a5a3192435b52cf89ce12da966c2bb04fd4a9e37292a6a5970be482b82ce93e30c8c4f852c9876216ea963c053089d4b161d9844ea587137408792c1a4023ed295fccf11f694af61df92bb83f216ea95ccd5d1ada1aec6b452b79326043c54652b5877e113a959c7d70ffa434a400c32310014ac614b82c4a55f1ff434352ada3ce1a2a955cd651a4e15946b452a9896e47568ea82d4a54f183436e52a58cf61b6a951c1b514592d6e0ec820096b32d642b0856716b54a866968d890aca363286bd0d70d192d665ac8565175d4a7e2708c3e9e8319cc7a0415580a605526e0c1a31b8135160d18d448b5317dc2d4485d8bf621728a0c059228109ce2318272a53b11648054ff781923fda92ec07524b94a6e06f8724a3bf14948ef51d985324762681c51f1a053be60d28ef8a2d7118c8b54cf5818633d294cc29b2271476e24b91da9caf127472b4db58a3a36d27e0c0cd1f810f3e02d83cea4af114c92b523381aa48ca872c03521c93fbe14e8feea00f0a9c8035297864e1fca78bc5251e2d4a5606d9184901302f44045029862240a23f8c6e70fe10bee15082fa9b531b846d4471d8dc21c727e6c29f1f994a4e0ae8516a523145432d830ca51f01bc03882f8a51b11e4945c2a301714a2682082d0a50f1954183528582060b52941c1bf0b0d4a068258506a4ff075c84c527d821a477293dc6710d7949e619886d8a4ef17e40f8861d1e3549d614c8212a4e708b478d87dd0e7549c60128011040149be0eb8210a4db10943a2526b8cb217ba934c5950b6d499e37186daa4cb013c08e52638a3e14b4295895ca4c3485c5f59217026e302a92fc0db0589143607f850ca4bb01740688b56a4b7159c240472781a21c9a7fcc0431ff107fe0ec81fea4b3127c28a41738a4605ca841c66721061af292bc37b0852103a8cfc33f067a0c441864e999d3208748cf5255807e169c1ce525188e2143c2ab52498b3e106c308524583de07cc4a15241848609da91acd5317a6454469a523384ce013404c4d83886e00e4061845506f2360c623878f0f221e1c3d3839b09d211f26c1c4370072030c26f84e30736360c23e46f380de03ac0d086f2a463137c27184e5150504961bc8455086e00e4052908b0e0e0494916c791079123760e28541038516a6334858d0b521a22462c8dd118a138445c48dd89ce137446e522b8926100a914c51f093212ba7dfc6bd1f7e1a2a910c50f02c50bee17d902a8317062c35b52198e0a02028cfc2191d4d43960b880bf010503a601e80e8a1a316d485bc657098d410e2c985b4a0630d948cf501f862a058a76bc75d05a9377e335868a9b9318740fa82d50fc216b240dc81b21a536ae00c800d022936a633d869898df42dc1684bc398de10c45e148798a3e21e20eac1d50c8d35262c985b698773b5c61d4c4d90aa06d444e4c2380de407a2f8c75505a917b62f886510bd9303e33386bc921b10743084907812e113a466c353039523261be840e912f07cc167488f815215b60e58c1484df1d5c1684257921a241c12b86970c06018402f826f1126225c09382d9841636ea137c0a90396018402f826f119206dc09392351b7509be030805f1c9e308c6cf4257920e13cc12b826f026204d448680a903960b6215ec7b10fa20af216cc019001a046c63c42bd8a4a15aa12bc26f121a02a40e5890709b215b423d806300ba0af409d84f3080a223c1ca88c90cf2125c12b84b2857b018402f8dab04423672137c90d0152072c48380b300c2017c02e8019001a0b645fc8be509e6) (q (ReplayFast.packedGroup 6 0x1d1c538830b029a05f40c080b9050218bc9ee86890ffa1fec3df8fbd046e1cd41fe85830a6214146078a3c8e6b431c930423785de3cb47878a35046e1d0439a4a718c023a223a3c55d28b60bbc7968f0f050608dc3a38739222a28d60b4830b1e9e05f47378343019606740dc468d8b2a090c30b861308e610941c185bb098a16d42fa81eb071e00747f3840d06363734055808b04f60ab48bb925f01be29c4315840309b21a343fe87550f7e420c51a9285098d28d651a924aa5e71b4432e524b8326053497950838d1a200c39e8fad159129c6341866114e1373634184c50b2a090c309861708e601ec33093b914e31bb467b44c58b2a090c309861700f619842a0924b14e219842a082430b2a185c3098473149a373432d831b00f6103431084c5084a00741c193b9065e0c2c0a680b9057209ec0c0931d098e4e54566937b0a0e1f0c4118af30ce64e4c35e4a718cc2090c2ca86170c2611cc5268dcd0caa01ec95e88cb083640649e98fe90c024842262c4c50486165430b861308e629346e6865b063601ec2068661084a00741c185b5065e0c2c05c82b904f606042638243063629349dc832f061602e431793dd0bea1a1c3fe87bf029a15043108a352106141c5eb849d14ce36d45385083a7ba1a1c3fe87bf157e509c9ed9082865f0cbc05c524b949a0c6c0ae9291061640649258b56898b131433085411f6d4ee631980b89b9b01ec18d901d060e057419780b9003a10949dc83591195293618d808b057609ea262c4d90b2a090c309861708e60c6c33086b7098a196c6e644c586364074183815d06b2232c13d8425030243542624a3d949a28f2a2dd45d28b55186025809ca8bf0a7436c538783ea4e1aa2ec4dd1531516e2728a64a8b32a3426f8ab4a8af13ac2728a6c8a07126428f8502a8ab10249978ffaa8a707d49d1545182ba1462a27c0ab067951362c085890a9e33ba97dc49925f5512e14d833ca8930c9c1a2508f8dce13d484745038a06203291cc67d0dce13d491c50938ce214fc24e90930d79511e37384f51161292e525851f0a4228ea525ca790a56292aa22c4f525ed4dee24c937aa7930cd49e48306a887123c24380b8a883040c82a524da49a16aaa1fc3a9098d50b6a1690fa98031b0460088209363138427389b0a87b06dc0938d9ea87743a423e543989ba4d729fcc14d27f150de2818752a86b4ef405c51f5a3ea36a23ddc2d10f76135a0a3c219028d50ce55f851f150150c604981968fdb19e43f6542f8a662adaa16c14d032150ae31f87eea85304c46ed518b89c6147487d8533036e462aa13cacf21f62adaa12c525136d4ffe29293fea847149428e8a74a843417ca0fcf4b05a150763aa871aa7970f441c95309890a4c228fac2cf0bea47d297bc67b2795380e77883d69b03380c6c04e85a5ee16b2701ce03025e3a12a0dc1910326012408d52a9821a4aa2a0cc5b500a607eaa0bc6051b5110f62b2843ca42702dc1519212a82b11e42a952138dca484aa09c67f0db1504607081ca8a07412c281540f836e09727d2c0131f495036298940b863e4c5aa04c2e31895501e74d9405809a0652a01c49d0a6640f2681c10d23ae340aa00c8c30b693c061868f0106114ffe28e8a76a7fb009401484a8a6af04349ab53c180524f029fdc0ad0ab11b0e3eb881f0d854fe60818190a7ef14ac52953f58a4e28e29f9c10d1a054dbe275936e8ddf1bbc3c2839c999f19ac66753718a621b6a51ad37114694cce28093330a0d1f4e3e9868a9d3706440ca80d3013928d651a85270a3a28ca51aca350a4229ca638ce9b18e146d624c91b4a7e30eac2dd52b581264ad29f7c66d05b94fb6292851f15814fae15a8344a7d301dc00b93d4a59f14949674fa5804a046a748cfa51d2215947d553c1804a12a49e053e7a7a60c1a9f2c51d14f14f8e29b91fca7c3038483753df9bd631640988d66a7bb199c9c653db8a6e14d454c53d988e211cc9aa5333829a4cca9ebc4710ab13c0e78184c0a79b0c549e653d586120c2c03c93d2a66714c49994f9180ee01e41854e7d814e072c8e94e799cf23e442b38e7c9cf3158c2b08e789f1f39ec7c785651f254f4e16482cb00554f4603b807503294cce99993c2a79f0cc41b753cd8322065406981ca98e3201c63853cb8dc2423a9e4c2a30db14f1e1c9802aa78b02dc2a953c38dca0cc436d53c18cc20b242cc865ca77f17fc34f53bd83760dc29d9c49527654eee32984b90d313cd679a86bea4f714fc93d53b98cc23f3a9dbc10323f54ed629b84e121054ece98584c6a7634cdc2dd53afa01e07ea992c49d26494eb60f782cea7571f5c9d4c77906914e9e0da928902f10af626d82bca74b14dc838536984b20b523ddc7550f754d563709354a54f0c4495386e526d14e8e8f390d2a743012404c539f820613649ced2df0d194e6e3f08f1aa733127428053218a6a4c829cbc5270a3a291a99ec10703624cf29cad3950a42147452a53959582149c52553938a7e14d45514985930a2b04291898a930b14742948984a7233b9410e8c56a71f293c2908abaa71b19a43358ab2a71719641835389820e4a240bb5387a3ea0b529c2d38512ca149c4c553858a5e14a452a5383a706149c2948960a707293c2978986a703127c53dc053009e131a51eca7b0a4228f237dc6fb0d114dfe0f98b66a6fb) (ReplayFast.packedGroup 6 0x420c83b892ea90f2444031806100be24c412b867b0cfa13cc4738537292624bc10594871b89524e03180610a6e1354267892f04163bf2a48c9110152017c00c800d10aa04540e281b3020e33f249ec93d0a6e23b2a47c01912361adc18c8160a91b0ba460a548b985a172c629548987e6131aa43c4cd1b7d52163fe87b1244d31861898c60a79f42dc2dd53a998e6090c9c55369876a13fa952c6e5279d4a0e04b844ca4831bac941523f862649028ccc6e12549049602b8124873f086491f403b80760de42d384ad073d096e9b486a904b646649d453698fae1bd43bc903f26d20d22a41c2bb057202e2a40c5210de951ce3719472a54b19ec36b82a9254951fe27785848c6f19fc31b86d8a8fb043c168547b81c24322a3cc1c128e933c66788688a09f041c8fd4417882e144a0b9c52309320424258904f02e551de14e9138a8eb0ccc05c54738a9a161a9e7c311279d507ea0f921aa8e306d4294856aa8df14d43f952cd81164b32a36c6131f9a17caa35c07500f61132a34c07700f61462a33c45d09fa2322a32c6530caa04029f4c315015e0cf49f4546381a20272a2ec597075a16d2a2dc319037e065aa1cc49f094641e28ddd1bb0055509e2cc81f70b6d506605581caa497065c0c980f1206528c69258a30a44700ac0ac93d4a0b30c8c82c82ce9d0f3a1c1a35217a42e302c9118bd2a7d70eec227521183de48429e6c24f06894ee61d684a1098d4e5635d8eaea71b01dc03c830ca6f71acc0cb4d2d80f634b29bcc32105e9292e0ad8a4aa5d7156428b52e1852e0a743094dcd8b2a16dc6e6929180a616d267ac03919e94a1632c81db28312e1e0128b869a5b0e0c0154c13982634b45ec81351a21304e5608bf50276369a560c12f0262304a1c7c38f084908de2ca823695374e4c54d853715811d5e3ab82cea4c33164796821d1dcd497e152820ea4970c84505521b86460d1a908d3eb1e960b3a901cf4f1ee61aec7bb4a79a6f64de453c4e39859e42d471c51bb822205649e651038cce46ec6d24917864e245a879c61f04c521f643e8c1d24363a5a07dc0fb0cb937362ca8617221216da43ec87d1b9908de11b86129f7f0a9c1074a738cce3efa4efcc5b240637b248bc32913bd24069708a7285ef0c8c82d90f305ed21f61118217185921d648b89010a6623ba437c86f10fa136c43a508391aa136c477502d98ba3eb6798821d1dd53e067398c5d026a37ba787cfb3005604442614e57812e112a539ca670a7e29ca6e6ced12436310a3a3c2cd070d1d06028811a8e6b1d8c410468d81e603d432e42bd821a0af2262c7411da2088462142378b2a08dc2db81f70b6a014c30b8383098a11cc03d831b0cc21a3439a86b70dda1d1c2ca86610cfa18bc908865d005603cc8b180fd174206523a3c4c50b2a185c11b85b50b6e014c0fb868d07061cd4239807b0c7202cc015815b0e8d1a361c1847300f60c6c21290d511960a7416280a901be00ac76480f1032508de34684c5063619842d9823720863e0211bc5950c2e11cc31c81f903ee13142ca861708e601ec31080b3046e108c015815b094e1d1e2ac8514846f17d430281eb146a2bcc56f8acd15de14d4167866f046d13162ca8617003a1a343a384c49a73022c0c94a7199de02e40458d389497129c28a4a3d8d12434c9c64a358cda42e23a3c0971196107414e82c5037a34e2346c31b04fa09dc045870e898b0074330831b0d6e451c2ca861708e607ac0fb81f9098a16d41c184250e6a1a343a34a15864240b23a3ca15076a1d1a50acaf326fa28b23a3c747205a0c848814747942650e4506473588e601ec32984a7005602cc90886388d1b0c6c156827b0116165430b8473003a451c33086b703ee07e426285b507061094172868d0c5e42647fd87350e83087c1148c2c8e6b3bac10e8c5c898b11cc03d84c508461cd4253802b0166180431c4735884611cc03d85950cc21a3431785d70cba0b348b1801919dd1a36239807b0c7202cc015815b0a2a15e434091630cb9131623985950cc21094013838f059a19742eb8680846f1d4c3ae8fbd100e1af43448af2803b0c6c2ca82430c26131400e815d25224514185401d8e6a19842ca82430c26185c239868d084a0e0c2da85bb003a08dc03d840d06361d0431593b9011609ec15680df0bea07ac35b8193032e1b840a68103272a2b3416987590ea61cf48258507093a3eb455847418e6a131433085950486184c30b84730d1a10941c185b506361adc30286ec8e6b19842ca82430c26185c239868d084a0e0c2dd81eb003a08dc262807b081a188418d91470d6e1b8c566873504e20a7467781970326040c0a682d30ea63ef48258af31cae4c0450a47358d1a08dc2ca82430c2e184c2398425070616ec330838f0636451c35b86e303d6007403d862104f6022c39a84c702060604169830b0ea60c7c7de8af30ce61afa39acacd14962bcc05c862105520c2c0a6909315691a3626285950486185c03d86130636025c95e88cb083609f414e81f7058a02a406f802b02b2064a11bc5950486184c30b84730636198421283830b6a1a3435b86e3046e18047f442378486165430984c50cc2185c2398425071e0e0c2da831b0d1a1adc2dd868305ca07ac013801d00f61034126827b01161cd426082368e6b17d426c92ea846f1b8c2ae85f50c42))))) (q (q (q (ReplayFast.packedGroup 6 0x36da0a4c0b503922444031805f029221bc12b86e11fe614c436d889310aa224c12b89110cd61594093806100be01745fa8dc51c16470c91e489381522332437c91109c6049c43748759dce0b5c7a7486f8292017c1748dea829302d40a481270dc2072412b85310db60c7c48885330cf20b7c3b087550f62477c44984f3117e0b440e486e104ae14c436d80a9196621bc6c593c303962fca437c0b305de345c19b42d9863e4dc20a4c0b509ee0b643728149024e524442bc6631fa9052605a84f705b21b9409384d90cf207244888fbb23721ff43fd8805063e1d543af87b90dfa1b6c1708531207a4ecc25f8857029208649ae4857835a523216cc12709b22444054805f03960b9c60a8d9f020606dc16c889c8cd7018c02f8da709aa3a0216cc66b23f502d616c886f11ce215c05a44d389a6191a42bd0fd10dd02d626c89111bbe1fec7de8683016a156402f88a109ee049c6f68875093e215a450c0610a6e228436048d98b3631ca437c2d911c623b4437889380320034279811a90df238c47682d910de043427988b890df238c47688ef03922444030886f1126350c41f8603245d224e47182d911da1a5c46c486f90de224a46cc2e311b2244463c81b31a2e20ea471c8e305b20724488806300c2017c33c812711f2095c29b84f311aa125c08691df1a0e2cbc6858d010f5e1a5c323858b0b9217bc49748f9824e02d42ac891100be24f41748dec91c70b644888019001a046c47184f31279238e12b8930917b19c482286c085b30724488805f00ba0b6445e88e311f2138c9ef48f991da1a74374888e91c7017c02e84ed27bd22f616c80b50ab22444031805f126e23e445e88e3126e23e433382d9016a156449688751cee22e45fbc10d23f524b602f805d1c1e31ec0988d8c91f323e4471c91111c6138c47348e3926e0b6405a855900be017447188ed04ae21d473b88b9021a344460980a900c2072c086835323d235c2471c91100c6017c45ec53717ee383c0988d1285b30b6449b4855899e13342b18da28adb196c18442d98032003416c811a8abf14949a042d9816a156448882d910ea095c2af88ed0ada2152450d0771dd12156081906d23fe207a2b6c4ed1179157e16c8875016a15645fb89110152018402f855f09c63c2470781351d1e072c1b1821d1e89157e031805f1bda3dcc2688f5e85b302d42ac931111ce2fdc12b849f0a2a244402f855f114221542b6817b05b2383a450c019001a31da2afcbf709c2127c28a805f1c1e0064006811502f60b6609a8e8e839324442af82d909b2238c34182570cf6228443a81c91cee040c27188ef10df384ca1041c991c619ec12b88750ca6371c0e48515029a37d448882d90ac6157c34188a1210621bc3fc87690ef2486a0e4c8e30cf602cc2af833d04ae21d416c89110ac613640e48dab1cee420c65984e31c2634a2471c2d911f20b64476856d89c6244216cc55f253e228416c825711c615b247fc6550ca605746fa83151841238e48880a900be23fa2b6d29f05b2095c47642d98abe4a7c45080b300c6018416c88ed0cf619f419e88e311de0c9c2b68f4f1f063bcc34885c51f2915b62af80a9003200342798693023615b247fc1cb05ce50f216cd313253e244449e855f0cfe24b432982e5122214cc47f85310166018c030805f05b2379477082d724a60cdc6fa8c4d039239a216cc06100be135416c53138abe4a7c98988a0a76f3d742e28ee6a6272444054805f039606dc0938d9f0d26369a450c911113a095c33d88a10a6e224a94fc55f0d06199417393b7111d494e031805f1bc213547a44e13864e224a427cf550b963d222d4c3150611157e05a85a90ab2157c70988e70d06017c42748f989da244245ec06100be3c2416b8e0e909f0ba445e48418ed20bd22d4c55f1c26192448880b50dca16a442085530da623e4a4786650ca6213c651c41d0a31213e34588050faa02a4006809b24a615ac8fd8ca3109d494e2948527106548ae18c88e18dca1ada420ce13122216a4372855f0c92194c4709487015200348e08317063202644205063829e43ea420c6650d1620143ea922b0ad6006483c87fb0f7247ec831831f1946210441d849d2079328e030805f02d605c4651522b8a3a14a442050638cca1a2c3fd875f05be1ff43aa9062a3831b9496849258c9240622d4c67f122213842d488e291c31b94324891a8abf2444709855f124a4c4a462c653254e144a2d4c653016a02a4031805d09b223143b288a924560e541da85a911c1249633288f9024e221c41d48f98dca22de18c92d0910f13b4827455f8a622444709865311f221d42af853710af13846ef87fd0f621d548ef88d505a2040c08384c710ae0ebc1da8df5116e249444385270c361a9c94f455f9c2623e433286530abe1a2c3fe875505a2043445c82d1059e040c26383b524a5157e48888ef10ea1364462855f0eca3bec45483b511c217f430d92b291f3384c332867f11f2238c91785fb23820b8247cc67f0a6224442999495292623e2a4ac9111c261384332868b0ff61d7c10582e0a9271b943248653290f523c28a507780be0b5c6f64e13a90e24c44888019001a095c83b86930236305446cce131a1121d648888750a6e14d446c50778cf619f40308019001a41dc45c922f023613a40868d46a0ef018402f85372926) (ReplayFast.packedGroup 6 0x86c1008c1ea95713cc78654a98bfa07cc96f90d2a94f00a401382cca16f0eec85b8e32a94b0a6c05c54a38d5a4c462fe9310a86b0c6ca1a415f8b2a009c12182cb18e61d1480e847302be109295dc3c1257552861218313247e09f4a4fc0d5013552762cc81f71c651d463308750a93710642235499a2a20dd2a4bc2a90c25523e2398e88a8ff1064308537f8c9e1ad40108079001e01d49c691cb00053e56287855296df03240638b88964307cc5434b0783e607bc4e1475184e207f20bec1ef0cc2198c0f989b28217197c09e810b05d22d52085d47f021613ac276813f027a040c0be875112e2523c8a5865f037e52741768b9d164e0ff41f58af9972e360c5ca49718cc2198c0f98a7c8ea303645908af882fb51fc08584eb09da04fc09e81030cbe198c58582ed291e526c533410b827e04f408186610cbe198c4b8937f021a2a1c0f9810b293e1d440dd817d292e0d8c57c8b0f160607f402982010052076446583c295f33fec8a4804716d51d4635a9499032d05f61a086630cbe198454381f30d6a2c845858b0306a60d8c586875102fa442c57f8f95160d1d4658482870cc2198c32f8a8703e62c0c0fe824d02d22be406080810ea21c2a590d14b22922c845b983fd07d62dbc6c18b6ca93f197c1768b551c262c2a9bfc1030cc2197c331949b293a0bb42568b5516162a1c8a4937e92e304344b8549d8cbe526c1769496a93706fca2d9499a2962c02a4bcb9d17260fdc5855435a90650d231ec61d0c7952560df8584a91f198ca4784eb020e259aa49c78d0f093fb67f688928cd7110c1e14445880e10243358445169d524606f827ea91f197c3318a6f021e25eaa46c32911cd521e32f82e7172525c632f8663020e25c2a42ca850bee2a22a3fc65f156a1984a3bc5fd155119ae06b80d1081100f601e866aa8c7193405894690aa550f62cd8612a85707cc9d154219dd637bc16b8f52a817166c3158612a6870c847d8834504624d0a9d9c52d20a94dc63318fd8a6831a34015531b86620db278acf150a3118f60fa863ca62708fc80e4845a07e2112988c1f30c794a7e1dd84c0a4a711e4a3b524d8c564d5276dc41d25253ab6194866d0bf641448db90d29d4311e42388810987719fc31585ea984f3a8461d8c269d433a8410e82191d593a8675082231db52fbe02a805700b62fba91ec5650371489601480210036004c18a93e6a39f0dec20891cf073947ee0209462a3d30144260508386520bca288c51106192f66121830b060e196407e92210c2d05be841816f17b1458607880f50a29420e0b88bd893bb28ac19489dc9f2b08c40a682f1061627b23b3cfb106421d9a783cf071d763cc410b8eea9e0f3c1c112821b1da13c1e752821f1d2d385e29a8fbd209650ac35e4dd78dca51d436d4cb99e0e220a634c58101c21612620c6e709e21a624f8ca1313e22ada5ecccc902d632e20b7c16f1c2d20ae41588658bf617f4572482b95d217e4577482990ca02e21b9c6eb0cc63f5433185411f2a2f6425f908306e631a40e44737a44a050409a8dea86e71bac0d68bd9097e16241f7855d06823e541b98bd9097e06b437585890b0a420c39b80371052094c071882b026a04dc8978c40905720ac8978be6905705041138e10905302fc414882b0102375c3848739037206740cd8bed028237da39bd083035a1bac5ec84bf0b123e548ef873718d20724111822507de2fe2634cc6917b11cde05f8f9517b212fc841805106e60d042ae819b03721cdc3829161234607228efd1df028204d46ed51dfa3d22fa20e4d1df028207228f4c1371891477e612813717c5470e3468114a36303ac0a9509f8c5e09143095083a11a2f626ccc3190325347e8ca824a97b33e540d686eb17b204f427785890b0a347c6094d93860601a25ecc1ad0dd62f648414d7d88e23fc25ecc6eb1f2a06b45ec947f026a15c468f81411a212f660d6947f0ae2347c5ec8bc7826e2f1a68fc5710986128c8634c0383be176c1074bdf9b2613546be42038b66080a25cd19520710dce1b984bf00a205a47ca931b09712f261488798897301440b68169022a03bc25c8141026e2f7a25ccc03026a36621b9c37309de130a1b9c1ad1f2a05c40b681690dd612e42c283731792050468f508389de162283bc07100de32da82dc2d719111d1e01480270e8d41160978c8e9f2b06b43758f94a07b0fc42c44fad9dc20b5c7a44f9587e20fd42c4478b8f161c327c7c0450b6a0802779c31b228d3afe37385889cf339e47c74e8383be0a7c84c4e81a4fe01140558ffa9c73010c08d4e1381b2072a705c46f07120f5a6efc29d22423fa26e3d3750c4536ae23284590ad1369e2a685149b470a9c1094d8b821a47fa31ed0b90c7a4932696c5331d0534a6229847e8407014c1014c0189c23002689c103098531e68d8905a98ef11c42124c4d9f661302610c4230a252fce29792b2965f014c696444188823afa49ec53128160d1a497c4dd290a3692496c065098a3eb2488c6731c7123e62e585c31ec1239e33990450fe5238e03b80e1213d078e0f18210919b0f5c0148210917f118462348a188aa1344623489d80f20a7c05c489388b60df41e4486f8496079c308485581ee4882420c35b069e1ada335c379095a0e6a2e8c5950c25134e2e884d305c1095e42087788293052447341c9826a)) (q (ReplayFast.packedGroup 6 0x322c0388299191a0a9c65080570502033c22c8dcea9af0a6414d8c8929ab0b5c64840fba18e03e407d40e5855a11ec0d680e5299e3e2aa69c1411935534622c8c9898eb1b543068c74a99f0364a66cc8507d2532e09b8c9aa9930f9464c54c780f6005c64b8c9f07fa32641f58b47192944d602e80db01714206038828d0e253e86142828b191a44d464545e7a1021154229845708b2325464b8c9d1942179c7054c03870e3e825a3cc03168e3232601c3f72156324c06d80cd08a60ffc7fd8c9b0022355c3d3879111424eca5a3cb471806016c0398453019a1e643d183ff019a496c64d4c0385020a0c1428289191632246018ca0849f06a40d2824ea9830d446474f0b990e1bce1128c8c8467036c64683eb044a327a0e7cf0b19120a1402d83ff07ee326c6498379191e45247fe8c87005a0ff40e78c9908aa033c45086f30f1e320c85782d7192208cc1a98f6719153c2e44e8ca1054e176c10780131ff922763b88c811e1622746464f0b9e160a64a624f0b9912323c16b83631e16324244ec0d91ff603641fb8c932982118c02e8045190e085c64483ff19360ff46238c990f1e1e4406790af0f4e11fc2408d7f0ac23274238889d1f1a322aa62d0eb29870d8c64754c187fe326c26894bf8ee23202a5ec3ff193552e60678480a96f069c0d1824ea96b49fc643474b851e1d2a5a3c19b0332093e1278c808c4b087c10b821d193e321c5db862507fa3262312c5cb08c6033c1398c9f043a2edc1ff91491936321492d87a70f220f2c1e6837d0c4a133464b94b51939179e23a80630bb2327c00b862f168e02e42f38c89163e52e464894b729770b5c64054b981b2176423a86d522de102c1ed8b1f296e42a41ef8bb6a96f431c6fe80f901d952d60d6819b03323204a56cc8301ee143c42a9079062a065a9d9d0c719013e2e0968c808c4b0df464b83791926001c1bb8273193e0a24067845500b61c6486686f10f5a1dd488984270c4618942df85cb19123e2c64e8d7d0a1605546438f8d042a322a7c5c0cf0902158435d8c9b19220fd41528bb722f2088c64342738512033c22a805b0452087c1128bb71912321c8a49087190a32440ce93b31f16001c38c877504e54ece14487950f9609ca127c695190508ce0e8824f0466386417a52058636022c0cb4e498ace15847244a278c3a186c4d74a0589d613b453e416f82de48124eec9dd06422812500ca27064228024edc3270652276a737c32713b9302e09e81371a0d28c67378c0b0272367a48bc9171461276619489d899fb04e409f814119f932966528253049e32aa652cca504a236c24a0c107021a25026bad0ab1ae935fe9d98d7f086232629d9c4370852325a8e7c4530852473a9c6c3791f1545563309154a4b7115492d537589ee2e62981c01301354bae0c3811ca4d7197c33184f6a45b014c1e152158cbe0bb459351c98cbe4c0a08ec049023919ae02686610cc619aa8d9c4291a5241363d2879b082119ae1c1866a9a5310a469450498cbe0bb459c4b21821625c6330865f164225c426e81f315ad2c86330865f0cc6136c2708b20a05b11dc1eb4e95a1d211fa71ec65f05da2c2a6a5c65f05ca2e72635cc1d1d763bac10c8c5c983b31ac110821b183931ae74b8227185925b6086896c898b13148164c2b985639041108c049857089c10d8c06984f197417f86169837155c61480b897fb31ac5fe8bdd043a352a60cc0fd02c12ff65fe821f179d23966138c2b11ca30646138c2b11ca306a615cc27044a089c10d8c2a9833087c60c4dc1863204626cbc3d90b6932e624b84dd096130f603d807900ee0c3c32d85189873043c9d949239f6a41247d848f7877651aa00bd209002d22be2778e3c802f005c49148ab91ee22bc28e88aa91ef148429388f6802f17f400b4c3599724a5a619c5eb105530be32b8616985302c403d807725d5005e00b80b1004621841eb4bfd844208a46a04bfb86224e325f8d04d0a0d2f9e03d8079239124b632a86590bd124ae18b83110005055e6cb861482a319e409391b2802f054449a801702ae0b8a00bc0170162029c057882902ae17d405780a7058a24b20abc5f502ae20bc429885a82af005c05880a7015e17d4414807900ee52c4198919f0cb2055c90a48e5844208a41138e9482a348240a8487fa4fe3522196c0af00060cda0abc65524d505460a880a7001e3fea0a8c87f295a054405780b10c7201ec03c861482a302bc010820f02a2055c61e85c11255055e35c807b003e01e42e28157218e049c5f38bf117f60a2c22d837d0c524dd47c541578b8a23920a8c1510b8a24aa0a8c01f015e00841078151218e2f920a8c0af0042083c03d8c3306fa116c03a8bbb00ee2ff403c8c290d72016c05880eb034248b461c86d5185e0bc40a884d1186e0cb42a984f902ae1dce394879f08290cb62b88573186a301c061816d1b81054603c8c2900ee2ff461782f1051a0684075807b1866116c03a8bbb0d72016c053806b11261e3c3c987910e461dcc3898151065a02fc0b483410386301a916c07717fa068403d8c3306fa116c26a84fd0a9248b43e35215816202bc03d8079242921fe43f8934a3cb1e441e5487f8bea19f443f91e4a9670c9c62754b180f201dc89dc31106150f3e1e7913b1df152b643094aca95f0b1413c54ad815e003c010820f1862) (q (ReplayFast.packedGroup 6 0x2ec3c980b908d6326220ac025082a322484d8c91082a3224a788c8d0f9204b464081a9004a08442b89098882b04b464082d71922105464685d30f2e14c46478351067a4d541754797825a320414d94d48e470b5c6488c8f06a243aa2e9c415191a04b464083cf19060a742e982d7190a32441ab80df066e05640e145d3882a32340968c81026a411416b8bb7298e324220ac12d190206a40508c9500ae028c3e4821d176e073c64284151942104c38c81370f2e15268c18c9a882b02843128c94882701c403994df19150f3e20983cf194204b46408019003e0a7463a94f3079e32840968c81034201bc0508c9500ae028c228847308f21c6464b8c9d0f2e1052209c3cf194204b464081a100de028464a8057014632343e491930e321e5c209847308f2325c64e841586fa13541e44413991a1f240968c810342028c03780572326441c85785d31912323c16b8c912152053401380110032007c2098c8b2246174c64481d3079e32840518b1f0d9608e4177833706961ada209c0a1192a04b4640814d079e328464690a90ba6322416b8c91191e104c64e84d50f920684051806f00ae464c38c87cd220e1c8c07384150d72152427e94de882b0cfc30682ef0829104e00f8019004e004436a9145067e0d2c9e984130619464e0968c810ba6322416b8c9121520f3c650814d0142325401380110032007c230845b193a325c36a860d22470cfc9e9919ea1530f3c65085d3125b32240968c81055253521e7c5d31912028464a8dcf079e04b4a6b8c80879f028464a85d31912172c0968c8101ce006400f892d01761e4c3e480b91932323416b846b08ce32446478c9d192e0d448c983ce925b028464a85d3191224b46e7c625191924b60968c810ba6322464782d71922028464a84630342028c0378057219a1f2c2e58351067a1ae431445d38ba6203e01282108bab1b548a945d38ba6327c2ed85d51d06184a2e9c12d014205342fa85d3054e1dca2e9d465125a17a432b8100814304b46408123025a32048548c89191e0b5c6488dcf176e0284a6685bf00ae028c01380110032007c58f94cf29ba3234407835119320cf419b87930d7219fc9e98221193e174c2ec865d194203fc641806f224553766e794d1843a2edaa67c29b2993087464650a99b9e2edca6680250bbe083464f82291919373ea6685bf025a320401281cf190a066c8548dcf192142a60968c81299a006400f83d507d6533c64f80b905360a9464685e7843e3222050c0a121523242050c5e7176e0284a6685bf025a32040128dcf85ae322484c8dcf299142a62f38bb708a204b46408019003e533c05c82a919420f94a6845e788a204b46408019003e0094854813529ba3214650900719120b5c64882a90bce02e2a66c02707ae04b401280b7041e322464094cd176e42a411083e7193d53360e794cca9e702e489a80df29b22edaa78c2990ee5534e2df86229f43087c1108c8d226a2eda77cc6cf0cb931d600c801f01761e4c05c846d1931028e14080252132028a3b9c0252131105677c8c96814732241458c8b05223244a7883030ee60a4c65080a3193a104e36a8c75094e156a051cc890516322c1498ca10c1a325c1488c9129e20c0c64182ef050a323400f82810ee644d45db8019253232147d08c990146039c27e8ef90e521e7c20a841306fa42ac64a83db29a553c66448285191a007c14087730522324400c80b90516322c012903905760cda3b9cc890522324414094f1067e0a4c6508473192e11dc64a837d08f232741458c8b0522324405180e705de0c0c64184fd0ee63be2a78c2930c6232827d0c293194211b47d054e98dae4136328861086f7116423d8c971afe53a41bd904c9fd7067c7f554ef8bb645e2a76c459052a1c4aa5bd4b7192153ae2e583ca9f830504642400b992a53ac2df85c10b96327c64483ff234e326c643800b1f8153ae64a837908aa0f2c3c887a71f8153166498c9506f2115402d807b0f2611c4a628ca129da3214a75805d01b644d48959131053632246458c910b9606748f29080a9d753b4a758c84a9db11ec0e780df080615cca6181caa98b0a74a7694c5190953b6238829d226a53ae5db81351f1553a63c9847b192e35fc229847ca9cf11dc14e9135002e0fac64f54c78552443606d910ca1930a748644fef89b204b4854428f851e08d25a3c5bf168e49d46444b47968e2edc2df84550f26016c2e58ca108f20a740448c911fde44c405c8c8b00ee074c6a28c829fdf017c6408c8f1fde53625a3c1cf190a531c5a38c9708e244ac89a8c89053a172c65054e585020a2489a8c8c8f2703240668792a3070ffc1fa8c9f2306324aa71c3f9193553862cd860d0bd5537e3068c968f93032c0638793990a073c5db4547899a22fc2a387c90f2553762318459192a0f8464c54db84ca0b02a6cc1351909532e2388c9ca97f4214643517b81be3cda01fc45306f61042005c03f06f2115402d87a70f2222841e58c810b7e0854645807103a2002c07390c6839f45ec0e78c9f2292321c11291d9191945ee64481cf193e45ec64691510436321a8bdc1cf113b087c64f41cf87d6325444e8ca122f6073ca5f517b991e3fbc64645718b7e373c64c829f19160a6464682a71942015c140917b0f96189c05b86b90d7632742ac85770ae2532c6424dcf853e) (ReplayFast.packedGroup 6 0x2042050c4432335002e050812d1902002c5db8135191e44f464240a1825a3204050800b176e039464680df29b103960968c811922416c05080ab039d028607280a11912002ca6840a180162edc0728229193e104c64a82731926002c5db80e50472088c643824f19320de4937800b176e015405085bf1016431c3c8829f190109ce0058bb70446321c0eb8fa2849f1054072800b04522eda11cc0e5039f002c5db82232969039664681cf193e039411c8c890bbe49d211cc28f193232340728063049e08e422c84531942325c14e807b017108e61278c8f191a0394031823919420a7438780b9105e0d44a584239991a0dec1c68c8b05160a3c64c879300162edc02a83cf00e2433488987190eea074c139829b0c5208e41948c90879f323c6468e5d296d093e1c68c8b03a60a2c0058bb7051e32643c98c8d01ca015405b845108ea11dc64e8ca1049e09ce03890cd222609ca1c6c00b176e08643e4428f871a3232072c1cf082a179c64a837b19320f3c64b828f191601e4898912b1912203c02f8c8100162edc0728ff705221bca072c19b034e0392147c28f0ae232243918f8a8ae3179c030829910510a3e1e78c97192a326414790e119110a3e1bd800b176e447c3c790af03a60a2c7fb870f194252dc147829b21210f3e2f380a100f644ac64483cf058a0a6c2b8480f906a44c2391cc8f06a25352379d4c119211896741908504f90f3e58f83ce8bcf02dc58f82c5079f40c4647438d839e1052072c0e519210dee1c68c89079e1c3c65085cb192a073c64f83cf0e1e32841f183e707ba324c64d85bf1c1632641bd855d0ace072c64243cf871a32242f38f391942172c64a81cf193e002c5db83e7193605041e745e7839e327c2f38c9508270f9c64d800b0825179e0e7838d1912105464c824d193e002c5db8455168e179c64582650432321a2f3cc9d0f26002c5db805500e20a2c0e994c1192206ac862438d8b7e49d20e7c00b176e088411394bf191103961ab8c848017073c2df838d0016179c646400b871a002c650880f193e005c02e80a101ca326423680b9054e0aa4644857199220b5c9d940e5871a073c2df80e5192a002c650880f193e005c02e84550c4a0a9c05c84730ae2325c3d3837d23c90e364078c9f0156036c646838d19120894a5a438d901e327c05680ab002e3e820e7c80f193e005c3918c89039e02ac0568fa0839f039464a880f193e1c8c64485c50016328400b81cf190a0174312838d19191896644880f1139179e0728c95001632844078c9f002e073c642805d071b028c14e8773193202e464b879308aa11e41be8c9d079615943c887a708fa42ac119c0471ff503960058ca129ce323411980dd1932073c0728c848467002c65094e7191a11dc4078c9f002e017405c82a70bcd002e4078c9f002e0174050800b0b8617046448c9507ca32643c984590466321c02281d700560ddc1c08389192646cc64b4233901e327c00585c1192a08cc4078c9f0016170464a83e51932170c6448017039e32141ef83e91926326c2b3837b08de44ac379400b871a32540058c890c4a323494a8c8f19020b5c648829b22191f266468c87052f0a5ca6d400b80161c8e4078c9f24ea49bc785400b871a3254231880f001632641f88c9306f20f2c3c8805b0c42073c64280a10bda1c8c8638c81210a3a0c843819b191a322c64887c921011c8e310880f071a17b47418722925b0a243894723901e327c0058c9907e2321c1c68c9508c6324c1bc83cb0f1e42bc06e8c8b1e16074414c827385820934147400b8e46326c1c68c95101e327c1398c8d0f26073c64283f51926174c0058791193a1e9ca62892c8e47320c494838d192a203c64f879308c6016c00b81cf190a496c3d387ad0f220f2c1e6837d099a134464b8c9d19021c8c23894e50e31320e1c68c95101e327c1398c8d01b61e4c2318621002e073c64285ed2256320c64983f51936496c3d3879107960f341be84cd2996325a641c38d192a188440785ed193e005c1398c8d01b644ac3c981cf190a174c0058791193a1e9c238892d9a52325a1c6c38d07aa0e342348c99039e321423a8c9d0aca2b6c1f48582871b203c64f801700ba02844968c8d043e08946448c87008a075c0158381071a3e3a496c80f193e005c06d913522560a6c644929529763242407c1cf190a04b4640813729791dce239829d22691c8e642819f033252b464e45d388aa46022b8c1cf190a115423c8c9d0aca52e214fc793054a0a7c1538c91191632840d3807129d915262ca85ba882b327ca718c9f07fa2edc7e083f91936073c209cfef176d0f3ea618c8481ff067c8b340a381c64322050cb1f004e028464a83cf190603f407f80a308a2118c230845b08aa328464e8c971932143c21286090cba1b3c245925081471c8c65085711912105464e8019003e028c64281cf24a653245db40a38ee61c8c6508413082a32742e985711912028464a812d1902015c051819b026a1c4c5db81370f221522391c12d190200444078c8d0e46321409a9027176d1c8e3b9880f191a04b464085710e463222407c0a1192a15c43128c888ee715c464480a1192a04b4640877319420b5c648829b1b9d1dce49685718ee6203c14c8c8d0f9204b464082a51922069c2b84c7588f21b548b7479788e23e522e9c019003e)))) (q (q (ReplayFast.packedGroup 6 0x3fc5e985e31a360c0c878894d843234d22f1cbd30516353c03c82851aa60a0469392171e6e03542f1800a81ff01e41f480db1ace3cdc60540079aca4aac6b484571a4e033423e87a30f561f2c3d38791033e016407f87991ac601c403680071a9e002c4a68d6d29d63584031846f239e35ac11085c317a6189c0688fe32571473e1f583e717a605046b3494d80e218346a740ff88a6033407f9118806700cc6a9894d07d62f4a019c5d908ee3fa44ab85a307ba357c1f183eb1aca2f4c0198e0b239e358a4abc60707ce3fca4a6c94d043a350a180c301183125361538229044635aca778d34928f251c4ab894ca6e74dcc56c54bba3ce1a1aa5bc331296b0c441834e8da96a3a342b08e90a68301740219340a96b158c74852d79efa23e47754b5788b24b5a30cc0b10842145c28c8b570cae1862a56c6d924a61b6a389c07105061c4a998d33105a144ce22d91331125525612185d0a86f13342678df2a84f187430d89aaa73707cc44b85f92735507e18d8992a83b128c08a4257829a095a0f4c2410b4207a282ed05d068d05ce0d984e902e546ae97091aaa8030ec48b450dd8cd217ec3444d498c02352282fc32321b90b663e88779036e0b6482f53ed9d6e3cb410b8ee685b30b642b551d78186475a12bc257068d4afe1d88548a3730c8495f812f237130d62988c34a7d311cc2124c35835a30d286ec34721ba434a9f2c9e30c3627f29e3c66d18dd4ef63178810a767509ca004d9787c6365a9c6c14f286e0b424a3c94712af0c841948956a3af10b4229908a9a5f475c43c4d259a5e2f2c1148d24a6cb2a3c2928ae0a69b06c4a0f534b87f6113a146c291051a3b32951cadf2546264a400c1eb10014d26232874a94032634542934915d1276e4ed8a00a68b03e486352f186524bc2568ca9b15a1191630d8644a1db0384876525b819a496a99dc67126c92f661898bd8a6730c649de532d8bfa50aa966c319259945962968cea919308748b2445b88b62322995c429007d4a2e3759494a25b1154623477380f61dca84fc075225930ee2cd8c3a8b3b167484f444188ce110245fc4cd117d008e011928a8c6b1b8c31a4e5d830e397283bc06d20ed4c6e3519344a4470c5491152958a5a4ce2909c33324252b060998ac0a517003c9f451b58a3e46d2932c52d26954946308861708ee4a2a5a7c0d3169d41960279064a463045408c80511df50d361a683590d6d1c5e0d58716a4170ff41fb8906a3cb0a9410951dd8ad2140423d840d088d46ce1909052a3531d8c16e46ef863e414a2c8c58d0b221bba8cfc5a30c0d466e40690bf05e9319e3728c66a3270c1499593d2a31f083c8d385990b6d460e2058ec50811214e3018852a30313c426151679bfa42342614f1f8dd60c6478f8c82a28b164c71946458a5619120b5c32105ea05ac95f47dda702463a2d5c7dd0f6216ac35691dc9ceb39d46f8813518bd44f605c8fc98aa218c497e426380fe14bc7e48262a25f18ac40850c58c2e18446d7c2a30c7132a603890c4994b36bc6528ca8a2572e1c932512381be072a88fc52f2021443609382e09c0b049c70251039d06084c1528306a1c309240f450d59c9e36ec09a8c2ca193049c6f04c6798ce1b6a82ed05d05b942ae33690d8a1530cc463393c2a12307cc8f650878dca0c4498d447f88aa11fa840d20b0c2541ee3c986571945416e8f38da4a08b04344d946f980b61be281ac4db1051407e74b8eaf05ae36ca7f7c113097e4f1a7e5c2a90daa3f2c36a82a908f2156c0ae833e9f97366419e494f820e04344a747238b2a1e4c2a488df009609ac3914dfb8bb6368a31ac67f0a9e18d436b4c678dca0dbc1b692530db13196633842d18c9372e4348dfa9b5f01f46528daf04b2372a4b6c10712d93f06375891a9f7f19fc36d47438e861b6a7ddcfe70806119c212445d88ba41ea7d1c193009206427d0c04f009606527cac24302be00749964f8b80924cea785c0f102c53976069809b8092026a702c107028a50741684df58c2e09f423990d49b9f2a6c5714d298052092c1519248981334a46e78c09043239326e7c223042e301a694ce43180a087472046f9a71a118c37c4ca18606143264fc243062609f264ec3bd098d19063208fca99370c6c0c84c99a03e0c1a64bc027002a045264ac10d020e25ba649c10d020e25a2533d23114de13ac2768a66992301ec03082a72699323e03d847101713236083899294df48c45378aa2957b122c2274a6fa46213a45374a499492186c5614a97952e14dc55e4c8b957e4f6c5674c898632065a643d3df190e341c09f8bea990f04e40998bd2990b3efc3094c838dd60c647024c8186320c440b04a318e6e28c25dbc1eb09ca4d725a3c7fd0eaa4eb258fd01127592a0e3108e06925b0b7c26787f2913b0ca409384e5220520d633f8653101637fa414c497073214ac257480f9bea4f5ca28480b9d4215623e4cd8b0ffa3eea3cfc2430c2d1e4e20e86168e47026406b90348de74fb49f28a828bcf111c226857181ae0262281c31520e5105635285028827115c0d58798879f046490b438d819624b21bdcd9502da32b214fc31906e10a3e22b80c3085a13f40a98729212e1e7c384840f000a020a139c0cd2351093e31c84730c2d08e611c800a839f01d418a81ce84730354133912e839f024c91140e58832) (q (ReplayFast.packedGroup 6 0x2fac10e8219044237446d98def058209c41fc83f3157a32b46f48de3086e22d2031c4ef09b2018402f805d1f6a018c08481271b7608845f54123803200342b9811b1829042626c8fb50ffa1ec42778007016602a4030805f00ba018c0938dbb17d637bc10e821907f20fcc6e88db3248237a46f182c104e22af465684371065018e40286fd0ffa1ec42ae806300be22e448f81090246126c6f282d71261048e0918ded033e0512084c00700be01740818109242e06fc41d449b8aba001c02f805d0032003424d8d6911de277a498c007243e37cc1ab920e923f018c030805f00ba36ec7708c2d1dd2048c098849b88c2126a452c007001a017c02e8c870032229451847bb824e1eea477c1bf022d22a68f588a91171235603092431a8d22a6003806100be006400681271b8a490c452806100be0174093891f17c922960df8114906722944548cb91065234ea148d5891332f9410b8be2911f30248ef8141026e072410b8be4910b08646dc4827988213c432984c28fe330ac7258c1704323952003c2e3000d1f1e07587f0896713e4212449b90f215143e38791188e0f2424d84b28fe313e40a947379f2e3bdc2e28f888b930c849e68fb086ff1a94a4043259f0637e2148c31b012e09fa05ac6e32825001e3f8806300be017400c800d016a12ac08d8c87242e223c85e8573000e23b40868d071ac213546b4400780be017400680190956046c64392170ae61364030810d267e350c2958006816b018402f805d0032003414880b50236321c26c88b926ba049c5f582191b7502d614880b500be01741928a31190e1cdc081866d0152072c371889900c601741688c6f0eaa17d43bc8409080e0d1c8d283b5063e3efc43242918fe2234c148832589de0522148c7f111da02a402f805d1462070c643817b030e062408187f1104e22640318061001a006c1688679024e1d4c5a28de517d636ec6f58cad0ebe132c26680bd20a6191c6f6831f05220c84192837f0b9246947008885080637a46f8830b076a3fdc306820104323aca05ac7f11262226402f805d11aa23bc51884ef016923be05980a900c2017c0e584ef067a23bc43ac8751bd523be059833d1132139402f805d11de52cc19381391bc1235602f805d0032003408d88d5190e485c26c81ad262937ce031806100be37ca49bc67d0d391fc63f88ff3124f13d40a447f181661fc43018899067a018449b8927064e3c726f9cfad1be51fc63f88c4b016953267588e970b963af2a63c59b25eb18ac97a54c5921a195c6ff45918b1e1642a61c223186d53067c18df69a7306ec69c54bf84920c32a02c051280952f61218e090616193c32c86b7222a31ca68fc65d060a347a854c31106623e448545493a8ea319aa33c6110c2e0a8c68f50d187764342a00c3b10b693c0e30283b509e63c0a9a6c6050b794ae632885b8997314b40848cb8a16b42d417051b78b32075c2db5051864241448db90dca55701dc05c41018c9a193c0804fa79f4e339c0678cdc9f4f03040618f2a9d273a4c2b38fa6a5370cdc97e833ea51b10dc01c83790ba6524c1ce4cbf80da01cc65f52558cba48d62858471071d0c3e1879078a39f275c15a8a2e879b118c1e6462788b20a24313517b86260c1a8b5c2b513a943a6229842d08fa43a404250a39f66131a7c9c3791c013cee26884cf1e753e0e7c984d5099e3e0a7c9cf8509a23e4a7f5c4d101fd380602d84632145256e4ad85529bcf03347f54dcb8cba365625384a5005521a65168321140d0dee4348dcb196210dc700428f9b3e36546f38cad1bda0dec0cc828e92b7156c37186d892b325644b2895b24c6333a8a0cf2709a237427cfc45508b2114c7cf511d88b21202876c0450401432e3029400a12b1654805d3bd218935ee25e8d7a9e6f1b8c933858521da16026b1c79f08e631ca6aec04b0401346e6468a07145a4d345794c99a8fa2a12505c6a30d4e282a605cad5155214dc5754b498b42090430947258272394a2f1c2150c2514e6189824304f5117e296810f26a10c3e64c830e81ff44b45a480a4806701e49464007800e35a46b280ff00660fac6b58065043e086c91a428580de4472019cbd300660f9c1108d6a806708e46a98bd30192115c6b3856108fa1e8c14280df17a603240318059044235ac0198d6d0526117c3cc8d6300e211bc8988d4e850b06a40d28d070d2a346a11cc21d17a503fe6b28d6101fe2f4c1428239043a354a11cc0c908ae037c605847d0aba14e42f18791047245043928d5c847301c403682391a9d14e62ae80df00b2135429c85331a0e431c94d80e701ee07146ae8d1b02d20a440379094981701643d387a50f461e443cd85e309aa341c863801f01ee346c03781a50f320a04149917b1ada11cca338d628bc7311c1e68d5f0b8a0fcc6b5428597a6032422b8d67099a158423e87a7043a1e446a9916b112635b46b18c87053a01ec239917a81ff35846b2845701fe1e3c3c887870f4e0a146b3856108fa030c8a5800a850b01941fa83ff1abe35ac1bc9255201648d207fc4570bc5001e6b48d6508ae349c95580cd08fa1e943cd8705000e0a2c1498d4f1ada03fc1428d608bc7178c6af85d3117e17146b383ff1ad5178e1fa83f71ace35ac26690ca850b18346b1837d082103fe1498d6d052235741428d530516353c1408d2708ee) (ReplayFast.packedGroup 6 0x499aa56c9810a422582523c523148d5296330913ea92707bc9ae54838232002a5fbc66d17ed52061d68f0ea8f70c6c6b75479a05a2df436b54758ba21d14318842484eb19841d8913f04ea2af2a36c08f089551362fd8a88a887012c0278196a3070eec2da50d18bea43442de811123051c06293870126754fde3758fd4a7eb4fdc9fa8a80a7ef14949fb5435a1de162424890b2a85303d43a054158bf6274a9eac5fb15e10d5605580b709250d2e1a58354a5c700441e093d5230717d4a2e8661002e16d432b865125c5321608884c6953f08546424a7f815a460a535ca9f14d6138453f4a9f89ce13742fd8a9e94ff17ec53f4a6b8bf629aaa09d2b520de3fea9f3d34704f54f5600b85f50b7a16dc9e9c3c11a394a1632c92850b6d2a56534851f15294f3627284eb14d14ece1d28f0ea75314bc51b538d802202729b9d37315754e2e2958a7ca67f3e8c04e8d989e2b127c78a53198a4225a298acde9026a315a984c2771aba09ea8f4d1e909854b8e83284c68fbb127c3ee50a39bc6428c05c4d2b876e34aa957c49d255d4ac61d1844684c7187c13152af8a464e32955c52d0a3e26027a5c2cf1e9643d279bc6e31e6d4a662a584210a254a2e23c8fe2a4ef044401547dd8cc61f72929c111000d49462938525146d490e1438412a4631f54838522f86264ea2911c0d51169487e1978fd6a41f0c6c8f5c09703252fde2758bf6a2b70ca47de90bf22b61fca45ec1271179456e298915b05e92f5629a8bd4a2b7053492c5133835a326a898c6eb037e0a7a78fc1bf23c23c7c9454e7b8c5a18bc05c4df78c5a456c237881098c737dc63181351cf524ee49d85069eb306dc98c4e058366138c7024f57824e37ba79bcf370dad391e8b0923099cf0c4c8394ce5815a070a671c0330db130160e48c051c8e04e46cd4c05839230125e1c4fd22652f063728357226110c62188bc1085a10a46714bc19eae10dc672400d801a2f0c2148437178110c66738f6508623d626d9cdd11b66088c5f551df865a3f0a8eac2e9190546ee83c8194a34b0ba41ba5193a0f236628c3c2e911690316674802f017a03123ddc6790f75457e33d8f3726a9310618d8c40a2b3457c13b514386621b949e194150db1428e0e08588914b15344524007800e428a019c007006544f600392aaa273001ca494dcb800e372a6cac0071b2942a600390a89e6f001c79b5065800e4192898c007295918660038618a203001c92850bd800e4eca78fc0071e3d42ee003913c98cf001c63350ad800e464a7f7c0071fdd323e0038c8e839f001c0e750a1800e4282601c00718052cbe0038b2e8147001c0514eff800e3bfa7fbc00729493f8e00394349a3b001c68e4c1b800e306a6ebc0071bad31360038c4c9faf001c9f34fd3800e520a7e1c00728e93efe00394789f67001ca3d48e3800e238a7d6c00724a53e6e00392229f2f001c8dd432f800e0cba787c0071e1d3e26003944294e3001c5384f83800e4c2278ec00727a53bde00393d49187001c4614eb3800e44c2745c007227139760038fe29bf3001c85d4df3800e4a625d0c007174133be0038cee9be3001c8ac4deb800e450a05cc0070171378e0038fc28057001c0154d93800e3eca6a0d1d524f934562f08c72997315346ff4cb3800e1b8ca26426f8362041c1374bdf97be3452034c0690a2d32b600380971d92241c94188e3032931ee1a28231055a232a632ce8b0c7e30fa322c645255d31560f9858d26c64b8a3f0c7e124ed311e2cd946c9883025c13e4c2b8ca60e3c91a918698430c4ca5e4c1784864e2c3cf487387823614263409f813e21cc0258548982b4b84880408981120c0c6514089883a1e4c30a859b011130266ff8edb0cae2efa5ffc4790ab12efe20e87931b26145a5dec0071b2a30840154b458a9a195c32885130c122312589c5e10cb9249e16581148bc3001c2f0491f800e15348f18f371189235631588d8918b15347cd48a9866a18cc36c48a5918a4f0a1d4c62b1229052620e8dff0a2e3f5c08ec4a702c104262a686e30b0903fe3528fd280c7001c03a811d00563ecc030c3a90981017e72e8187022a046407a876480bb0c0c0b2401b89aa03fa00cc0df256100366328bbe800f05240318007001a006458981490036249c2648063114a018400383ef1d7e0d7c8a3401b80c2249c03181490032003408d801b2486017426f8603115101760a48063247248ba00dc00d000e006408d89270292006c02f805d1826247c0df8cb302110186493800700c605243748019001a1a6433e8b45023622a4030922f021a23525a2c063124e001c37486990ca6052400c800d09862c4e08a89318632451a030c9270036018402e8019001a12ac26f811b123e2392452c927114a0522493c92700c5006e00380630dd2006a1cdc3790735247e003805f00ba321c1b18c1291df07ac9ae48ed9eba3b9c2e58f769173186c1bf48b58dd60c64856483b9d9631ec10c8f089067085c58240e997a62ffc5de8c5118aa03a462d449b85d20daa00dc00d0036126c0fd406380c60522084c06100ba04244198bcf042e2f42419c2190446350224dc007062e003400d8b130d6d048e33085408213018402e8d31179a087469940b39a822f4410c8d328153198c89f406385d202cc054806100be017445284ef0246018c47681271b76))) (q (ReplayFast.packedGroup 6 0x278e30f89e2aa93082caa346378dca0ccc31b554794ba186c572543d8c563a0ca1e55458462550e2068744a9c3174470386011d0653823efc1f10fbd5506238912eaa7f0ae41b18de30b1154f620e8ca30a2e195c364890caa77195c30855398f5e1d7c1704ab18cee19e45585537937e01fc5215535842253f48db491f876a1522094c1090252247aa99cd6b1bde04c462e51a98802101c23391a8aa6317d48b454ebaa3627524c0c98129d5484e90990e6816b18aca1e80b5047a0cdaa19d4331875543ea878ad4aa5f3e2422554e584865392a96c9930a522b7aa95c391089954a624c80fe85870b0c36e552788e61b5aa92c6170c2218cc8735523a8ea0e0c3a25423841e497ca115305a60a2a1aa8fc6b32a3e161aa90cc770dad256e1259039016e18cc4ad86deaa3f0fe42c243b7876e3942a8ec6130c2a167c212551b8c3e297aa8cc41f2a2f18c43085501a942012464f4f8b81363e2c056950094a72b5430d8a52a9c71b3c63b861094b713dca714a27944e296a510c5e1144200aaa8ac3f70981173e2c685cea9cf539c22355138a024e6424c8a688253194c0948da6a8673f34a0553ffaa1e18744d8537993fa18744ce4cb9a6f2544c7d84bbf8a9a2d1465c8bbf223936ae4fb852513d529ce9ff94329343268430e8a24931706dc0d8898a8a7736ac29d8a7293f7186c35749d993f60c9c4ec55138462053483d4a5b94b6187c4e84da1875600aa606c05100922af25f6cc0d028204dc5f64c0d981a04e46d055118b36184c7e685ea9ae70cf4183437b9ae60034098837aa8b3515ca2c4dcf9b9e2752a87c61d138d54361f785889c2316842f08e1100f2493aa85c3a30836122c223550982ba12942118518aa0f02dc19e4eef8b86170477751a981ba124a694d50915d128866948aca93f727ec1908a20a1e702ac05686389c23178430580af21e51afe33986bf2352208254bca971c210f46a83861b0c3a268a1c4c38907a24312a84c61b14bd0e4e1c983d107a64312a83c9b30c3e28daa42d4851519541630b82a30c2133266648f4e94131a9c5045503824e2ad2522c529148916b62d68f1b07322972a80c3d70805509e35286a713e943e687c8ac6a48f092ca7a50f38b3e493c80986389597106c30b4ab3a84e273430f8a58952f2a5c56585331565384654b8adc9b9f18745744ad1a7ba1a2a54dca9b1b9e2b442998ab89aff106c3a24c7d9b1e384463e4d7580fe43ca636d247043231b26b9cd7f1aea35ca5e7cbcd042e2f3aa7fc47725f922764fe8aeb113a2aa2a7ece831bf61742a7dd42f06d524de3748936a9f33b9c09c8dbaa9ef53dc2e185c51ec553de77085c11dd953d6127861285470a8c12554c3a49e3fa4127859f2025493e309861500f6178276cc20d21360dc2612ced9249e309410e8eaa9db33b64a618e9e91a753d410e88d2a9eb351c0988dc4a9e73d446f682d71dd150be05581c4a7b711ac2c24c8ba7b62a84570853f19154f6e9ed942f191553c60708492a2a7454c2c1497f8a4e1484297897ea9df33bc7d149e193c214bc4a552aba55629d4291896a92bf148c290895e891f422404c848f0b11508e15386d8a79f508c9e751c780f201d48e3549da16e0eeca4e942383f2001a67dc07900ea09f255dc52721b11aae35686aa94fb29f4a11851f157522ae67d88aaa9d72aec2918986a85350a432e54e79c16100a11fc313059208fca72cf0b061952ce46185baa69314cc856420984124d22a1fc1b112a54c8e15a89bc80330a4400c8c40a3bf3a0c13b51338226044468e511d8ca6499a4aec21d1e4525660a6913292ab25644ae495392aa06dc4c4423b92a606c49918a18803f007c11d50518662477a69cc3171a7119a6067911c8c8319a4828463b8c7619026abc0cd1aad48f6066923ca8531954a5950478dd6411a25ec4bd2851305e1898c169af70e146bd4cbf80de32fa8eec4a1287d42b628e91dc9fdf12ec7f7492d8ce224b26facdf50c2531e63518c7885fb0bf48564b5785122d5a7fbc0751fed04960618124a31f0a648c746418d5219022a3c66d209d09ce0cf827288c311842a34d5788aa355a91ec19f24794e5e35391ec9faf3e447eb495392a606dc4c3538fa72e4e3aa71ca671ee952ce32d94b31b4d0f0e02883c2a8bb3e242c34e11826238424c0c51d0a522602971c4d90b12299a53ed42314f937e619a8df8a4a7005c2fa83b528ba4b8c929802aa9bf087c7965499a2925262a6ec1bf28b603c46cc45f7940617dc4fe54db89de0ba478f54d98d6609daa6bc5fb14b952b655485f7155d4c662fe8a84948f52b42978a46a4c717ec5574a33932217dc4c646aba4c61aac29785231465256628e895e8d571aac931931912b153562fd8990a9a313b456a53a9a75225bc2948a80a753149429689889b3f13745544cc99bc204e4627401b9ce239b46648e671cd2006c6cf538b875e113a9b9c3b7009e1322990d32126e508ee189802700223f5c11d80b89cdf17ec4eece6f13b94dde1f08392a5bb4ddc51b852114e9494627389e692c325849d44a97952e14d496e4a4fa4a24e2c52753a9a75225aaa67c9af0a4e27224b0c52d0a56258238bc4650e2d487e188921ea99b0f542a950d1877643429f3d3e704ed4d9e296810f26cd532e069827aa97b0ba48544f159e2a39daa59c54d0602) (q (ReplayFast.packedGroup 6 0x24bc10686e5271a0aec8ad853b0c5622de42d95548a771b9445b86d8865b07b4104892f041a0cb4341862b0c6614ec1748aba8a771a0c31983190dca4e3416081bb21fd0cb629d81ed041224bc10686e50d06293c199832d05d255340f68683157747943038c0b20fa3c1a196c331065a3bdc55d92410a9e0ba4911933e9577035c7548d3f002241e2527c3190dca4e3436c86dd2252192489f85528a77082437281ed125e083418c86830a76293c1998331065a0ba40968abb0da6154485d81bb06ea44d406a81930f2e44bc3038f809817181c9ed4abb949e0824372812d0d060ba40f6892f07524bf430391e50ca63bac7be8def1ef2144c7058f6111f213545574a4f8d0608240f6892f041a1b949c686d90cfe181c93a82e9025a5082497c683105650f4aad420d8412083449789d7062e1b940f6907323aa2b52497c92f13af19b44eb8688925f07b4106866d0d121ff45138755193118ee18b86e5066213b61218bd9250d08360f68ab3262207b433695731399082627685fd03da13b44f0868303da18ec276820d04122b544fe8329180251da106c017125d0826276863b03da1a0c10689e10bfa0822106c5f50a824b348c3864d0c92192c41582b9157637dc8f086171fce10942f780290419082631d84ed03da293c3338a27049a17ec4fe8c99150a26343a98329021e3ef43af90bf20da0bcc9f7820925e1293e31d84ed002e07b4341892fa47e0aec41586ef9cf62362276c6ef09da4c4430d8a608ddf13b40f68aea89db4cb40f68a59149e149c49784ed223e434c3fd81ed0dde4aca527d11f03da2b52497d32d223e07b45278ad514b2199c54284e72566302c55487d3086a24ba276c4ed0c76456e91f8c9f259a01d40488bf3065e358c32c85e102b2382288fc4ed2afe4cb4276863b03da1504966864d22b60ae48f092dd223d47868f092990171456e341918689db07b48ad932d27064acc52984ed0cce413c4c653e5a94255c4a808011002a3944932865902c63822932c79f1ac610928eac98d24ca2a128adc63b144e456c64a94a8a2b707b44b0c961223f4dbc5424c99993226325f9cc17245e11cc7e94abb837e0c5c133819317524752513c6630a811bbe7de8a5327ca456cabd8ac28c7707b431d86ef13c317f457546ef8c7a17f437794d1168e36924a1c4e129251bbe3418ab30dde536c0f793cd26b91bbe351898d14b2447c9d6463d8bfa273231dc1ed0dde250c4f08a2703e618f431d94cf23d927860f686ef2856250a4ebc7fd13531d5444b49439286434c3fe875513ae4eb44d449d7a1a61ff43aa86670d46275c30f8abb160e0b3a4ebc9c30a4e501a4a1d56d13a11bbe37781ed15d618f44eb46efa9021a0ca6d86ef03da514c33189e08ddf434c3fe875503da225c86987fb0ebe1bac34189a91566250c18c81bf05d226e4377836e92872fcc4a1548183da5204a6ecb4721a5520686987fd0eaa225c4d989a90a56501e55992b293c33f044f053dba3ca31aa4cdcead13354e3618c82e906d94cfe69f832f1df14bd6a538390a59f07bc75250e9818643a28f7d3db0b11464e30892350dbd44ce32b9133098d41ae008811323753be683c938d1ded34fe0df8319267d2f7669f8d5b04462f7277bc1bf29ba464a64dc61f13ad291e1f9950c93631b9442b49af87720e9c7cd49a78b2a291c97a48e18632198447049a3a57652024cec2e9242d26661f783f30b0107b648f81ed13323edc2a4957703da49a4a7e956b0cda0c6c6b786890ffa1d5433086832ade0fdc4ce89a32616326a4d1c3f707e61a546128365069a21d24cec36906ce21f24ccc6610d061504a2b956e8a771534aa741ed8d0649a4a7e81ed05ca55a20f6cef70d0655dcac085492ad60c6433686610d6e1b9434487fd0eaa1da43d893ad0a763be44d881ec8a770e544d189a7133226bc96781030ff20534a0341ed8cda1a243fe8755275a20143ea87691df2149c4eb899d0a764e8c8f7908303da3ab43a54ef78d0655dcac08549072a49a4a7e956b0cc23edc8358ef72af941ae336868720d61ff43d889b72452270277bc3152a120574a028ef706960d341fb887cab0319849fb957caaff1a0ca6d557d85ca49a4a7e9568aaf70ca4a375579821e23f4900d2010d0d55deab5866d123e325463755758cc24062835c66d20d64eb2ab9cb470d113be69d689c698b33adc62c82231e591aae34186aa9beb0c4c1218df49b2b10744868793048200ac6ca85191bfe03f477c5571a942013464f556fa4d215241f983f705ca53f475b8ee704323162ab6c1ef1469291e2ec8fe71c0d278686987fb0cce1a8c4f08ab321b1278652389e122b62582ab5c5f524d155a6934854907ee0afc43e53a589c64e92813cc6b204e3c1a4f1c9e313395096a1289c6aacf3e0c22753ff9b9e543c9ff84e715094d2e1fa934aa95f01e403a80a7015e52baab2c04b0131558e9049554a697452c9a55561a296454413d503d808e3ff481e555f89ee5152aaec46d08d61b72622c07f13a930c674c8c31042e31128b5d16b1459556e2fa8c3b10c90aae19a82470555556620c80b8a9c319fc31594e0aaaf290430f89bcaaab18cc31880b8aaa73a0c6e25551a4ea0a7aaa7c6e524821244244905122621b7431982c0aa9b0ea4aa08552a99b19fc48a94cd0bd1552e51c861f136d) (ReplayFast.packedGroup 6 0x10a622984291f89304e9fe900e97c74c8487c4bcb9e8a3cec6ee84cd1ba922164428bcb17c6085c61884d117c92f8e60f84d117c52f2e74c8223043a3b4a5e3d0f303950e7e09f839f02723402560cc1319fa2f1c560813d17c12f1e67e8bc71795318e6318dd51bb232ac6c18dd2998f3b2c7a282171e11318e09b8cc697d33bc4a3c48859d4e13446d8888517d12fb65f68c62864b50dc1924cc79cbe331c72c8d831cb5223e4478c2498fb15cc0b0851498934c8c5094bf9816e4482469cbfd17f2234c099813f17d2087c5f248d391a630dc10f8c4897f331f4099813f17f1524e741927504f13a9e6188ea6a91347946d1871ca90311942318f5ea8ff322c5ed537b9c264deaa36c46d0c71514e0f683bb0b79514685b81eca8570ffca8a40079b26001c1fa84c29af712ec6bd8402a85352242615421856a2732a0ec4d91e3e299aa03d3db27a647da9fcc6011c160e248168e069953074c1458ca8a7df0ed489985b4a7b716640fb85baa7a7195c95d8d92a797532c9f353c98cbe1b847ec53bd876a47da9d9c39503d615229d7c5950a921074a9245538a16154a9c6c59529e9437e86f836aa6db012c9b6533f893e4cfa996c62126594cfe3319381275d4cb62ca890ca62311bc8804ac78d461a9456352fda7a644ca2d7c5af226541060eb8a9e904b4b84a6146c1904a1b020bcd04102f134b685394e68f9f43ec3e78d2ca5e32b7c2928a8c92ab18744aa4c478c56311a969ca1d0a4a2832665d2d305a607ac13f827700fa08c40bc8ccb05e54b4e3a9875b217e1cc41798179046201f413d52c7992e4772962c113280a131a958c41f074a4f2a1d9c3b30126237a94cc4ef1e1a303491943b782260eda787cadf0a4e297a50fc41b25050ef60308f0f077a044c2644a0f941e149450f4ec7809615c2724c31329c925fe6ff890d0f264fec019491592fe2452522ce491d8d255635181f526a124564aa8915148939ee73d8612a517090429d528781ba113a835c09120d5025604a83b3157931369d98c4ca4671d94a0e8f0ca447106c9584ef98eaa1da477c521981264b1a83ec093258941e61208c40a077112c3088617011a00ca7e3c41b00552ffe7c190ff0cae2ffa7c1c3151f063f1c87f4f8382ba54f229dca4b0a751236246906e9efb17cc1f385ea86df0c6437292d113620dbc8548bc103763e0c18c903b1efa0db27c1c3190dca3e0a1b7d2a500060dba20bc551082d0f4e20c846d088d0dbe18c86e506de40ec83e439388360e4a1c4c3d307113f6e62383e32a2137ae64795268c9f473418c86e525a24064327921920763f6c04b8ec91b3203c483c8deb06e141e683c890d0daa37fa90cc6e506320cc49e493c325161b627c1d03b25a23e0c89c42678d06099a83ec33120fa02347c19050a0fb0c6483e81969bd74b4436d86d9053a37ac83c850f089547c63038b9ca3ab19b434451a59fde41925f9cbf30a71461e1f983f9120d44de06e906ea26b492430982490055447e20e9119811a123422550ff883a5142870c6130c22091caac4bff921a2ffc76d5095883a243473d90c4a0fb3664078874111be41e2836c2e917393fde19f82a1292d3fbe01492d2949b29341974ef985a24fe417a4ef79dee3e6a2d4c695218e0b2c2d44d3f9df234fa7c4c3ef07f213027c3c1fd01993e0eaaa947e9e2b107478a47df8c3a1f7a7bed1371dfe39743094ef59f0e172c77a4f71a8163a0c61d4df98626090c64f8095011e22dc03a8f1d1fae37e4aaa84190c2908361898243247e327c45b80951fae541c1064d73848635ca77bc2491fad3a8620e93bd102239ec7c1946c9d1b18ac2cd94cc9cdf18dc31a90a28aff1bac18886b70c92193c1989029296e4f249e186d90afe18347c481c12a5e111c91983709c8f1e0c88c4089883a1e7c60b8657011137de1218c611ac63e641974def9bde147429189889bdf2afc29489829a83090c46c862f1ae532b62a38c0b83d628d2468c40d11a1293e1648a4e925b3ef43af892c8a8f07b42fe8c0b0a8e2aa264cc683279a2802605c5fd03da2632604c39909692d16331849f168a50a22fec5fd13ad02d646a80b4977b1a8c37a4987a3e6261a2a3c4e50a8d2b2e0868d40949f1684870495592fe25524afc31b195924ee2cf9518922b14744af48f98cae184a45bc59f1595018625080608fd704447f747178d7239ba314c5231275018e02480628c330a5438b405f8092017a29dc8c7177902260448c0888a302dc84a432d815a186217ec5311d190a4e03b82fc841b03547fb42099c8e39da066c209019a18ac104832d0a760cc410680cd057622da106c1ed041224bc1068319065a47e406692cd2aa9099e18c86e523490336104832d18161b94066891510c23a847e940cd84121b940f6892f041a0cb429d8331149e302c8618351066605a4341860723ca216c75d8eeb1ce63f4c2288f7d0526093435c8c9908e237ac23a86151ee223e413380cd0c5233a43f58037243132662288f7d0526016435c8f7929d2067c7f3846711f23dc44948629019a47c2605c1ed041224bc106832d0a760c6434191f90dca4b3413f8fc3193211c4308864b1815326618c86830dca4bf43248c0b83164692527c2090a760ccc19681ed125e293c1064abb85d23c1a527d2cd2032473432490ba8a770cb4341820903da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b8c6f88ed101be393c614813b1a8537c614482831be23bb2614c06521e901766ca8ee508ae41e43d2879b0e0a017476880d501be036c6698e4f085a439461450f5a11a435202ecd951dca0a1c1418edd1d9a4254669805d1dbe0f7446483df1859017692b8cf509f213f40b4805d1c3d425606880d314f941e66ca8ee5017611f42168cd301aa52e476844cf9b2a3b947748457099e334c06880d501a63b442a28c2d00aa3654772845701761e8c3e6c28520f243522a2cd9529723b92267cd951dca3ba422b80bb00da04b46dd805703521e6438c87a30f9a11f42138437085a3b7c7718fe709f2151426783db1dcd41e634a8e1ea01730b401780551da201b46ca8ee508ae02ec055842d21d211f412682510f4621f476682850826439c70f83031db93fde6a18ee31fc705a40b68e1f01e2488272bc2511be318347664daba11a36ea6cac0dd185a038465cca731c9d30a641a90d49807387c34a8dba967743946a14a7d9c9e30b4539d0d5027620d68468d42852346dc8ab426196761ada00cc26127ea00649d48a7317fe0a446d592d31be232e4422876a8de7197c3708fce8a4b41fc5c384a884c316549fa829100321ab40f793ad0eb21d3453987930462098415a92d285234fd414885fd0a4a4bbc6f845258a4a0a44a518df08a4b4ea44709365052200642928adb0bf65372292d3a914e623849b2932d05221494a2693b514d90a469d483191a124bc200cd3f5284a4ea400c8319052210745ff8e570de630a453e846d106a1ac4325900b1fee3f8a41ac41d1cae0c645ff86f3185229f4236809711be20046ca8793218a090441a9079059a300a83cd2cd2129365632c86510b42182c6018c4094fb025c46f8801083a24345a486150cae19643258651047a328c6ca8c0304fd1bce3279019239a06ec325955512190a4600c93a927ea509414890790de617f453e5079a84a4c7400cc01927e9283e0ca8231261d27e60ae8c2080330064a1290790bfa4ea450789f90de62ffc9d450cb8c96243283cd3a911ae37c24fcc9f90642095a4fcc9ed0a4a27e277cc1ad1df1006600c94249003056c2538ca2803329cc9d493f5279230a400c93a927ea4f24400401991ae0c6c0ae91eb00323c047f78fa11e393f9618d827f04ee02449454801a7520c6c9698dab1fca14944008ae09fcb0c6c4008a8e9be32a142928ad49baf07acab54da18cfa1a6250fca8d145a264c96c8ade91af0c6c46b8ec923d603c450f4d959cae37c428948d785220c6c33085950d6e365450f868d11ae08dc362861291af365450f88d70cc21654346829102220c6c35b8dd72292099417183b122d21a3c97791872082299c9304a1f943e165495e92091db641e40154a1f8756287a6cac8d71b420c6c04b81952412527446b8595257a198435b801d0522432c3768d9502ce4dec27b8a6705ce4f7a46bd2090cc20c6c1488097227e3f9411b88d7047a33ba6ebc2910031368614883ab27c2072a148c6612032025c18d859524120a448c185b725de492c8df81bb119608f405c841911ae51b470342918b2a4af4904831b05223b248f580f11bae31042a482411b41375e90485b3143e3b6a148c661237e06ec14888cb0b6608f494190a1120d31eea3e8753209642fc5eb954505f1305e97093e697b30c6c04594912409095e12b810305a21d4c3aa90bf0ef231ec1794257812e0c6c7648195035a095a400c323012e20043bc87550ed20b4497f82f49003486c87a81ad055a47ac148814d10010a4e18b8c61048648bc60b8bd9116e19541858f9908e6375c7f48292a54f0c5c121922f182e2f64953847321e63fa49f3532198c2090c32c94f4a5e719cc1948bd482f314a408391f3036605e292ec66127ed47fe299851d102609743e181ad285947e611895430a0d3b5e76b87e48f9f138c3e751a199aa17f495b519f922e17f44ed517d854e0854a7a4885910a3092192c3252981457e27a915e98ef143c63b5121802646827e5d25d1f9543fe27c8554a1f30c5c8fc4c9b814611e42c34a619936298285ac1bb0171415ea2181fa8897038c2254d938226364a4e7c1f303de273a7dcc67d277d3a1e88581949bef0efc2a44d1d9a3a4fc47cd4df5a0ae0b426bfc595257a0c4c1218c730f3e35fc7eb8f1d291e37dc6a048e7824e414c47387630a621dec74347f38b2a007412185491bea1e4cab847358ce60b7439a87f2857b06dc15e4f83841642d49d644ed86620c442764f3b8a4a043427491ff05b13bf62fd8a349de307ac06644ed803a13b2648d4211449303615a89c091f3062418e476589de198c37183af0eca122c2c48f0d0d6e2af432d8c0d088e062418e80d322fa09b46c988f9192207a276dc1f903ee00aa769cefd099e36fa765c65d201e03f45974ea7886e1c1c3c4879106f2174c1ce85bf233d3a660cb819301e238e24cfc1f303de267a4a9c953036650fc50e4e5f8d660afc759827c9cb707bc4d94c85893e34ac626802b07b6321272cc07500f6112a5f1cbe326422ab26eecfa103fd37661988bf29bab3e0c20e9283275d374e70486590f3d15d618a841d21fe3b6c32686570aea40ea6b9c74508a2439a67ec3130cc202242ca949504864af445b8fd71e3a0aa47048d731f724bca655c6eb1add30c62778f0c8e27122c9c540c181821c4a60fc1191a4d) (ReplayFast.packedGroup 6 0x2066ca8ee500ba3ba422b800501764254669806d02a6393c06c80df185a3b4402a802f03324d146dd81b92362387c06081a501023b749218702837300bc02a806d212e1c2438a82af0101069606c8c2d000a0c040bd81311a85066602e8ee9034a133a0a9d09519a63654772805d1dd2115c00280bb035a15949a28dbb01d63b7c86a8137049503ae21b943b19e901760a9819901d6393c00280d119a601740b681711c3e350c60c80fb8086249a02ec05d1dbe365477280d119a610dc06d8ed1033200140758e4f046a33d4381870d0e421eb494e8eed01f64d1418085d51b761f1c70f40fb81b63b440cc800501d6393c32c865516f23b741b5834312a203ec0938dba8333017476f800501d6393c11a8d951dca02ec0b481991c3e054c06d80d11da2334c01c843719ea41bc384870d0e721eb494e8eed1f963b741b58343050e222c0dc8c230ace115477383e91dc106660a9816900ba3b7c0758e4f1b2a3b9405d80db01a23b44669843719ea0304385870d0dee1eb494e8eed1f963b741a1914e80bb0664616805d04970fd47734235833607369a28dba80bb03ac02e419980ca054e07580050cb219545bc80fb21a903ae00286590caa02b45bc80d9185a03ac76f80fb1b7653e4098916f0ae6350c25f84f707e6312a075c0eb1c3e02ac0568ba119a63654772843700da03646168055014e3a2c76880050cb2195432d8b7901f636eca7c8131034215cc6a18b57203603cc7768c751dba0a1c0a9824d04b2094474b8ecd03b6419481195090495054e6ca8ee5086e01b402a8b571dda001432a865916f203ec6dd802f024a475c7708ee31c16176446440eb815602b45d08cd31b2a3b9421b80a71d163b4406c8c2d0182202438181530f0615cc80d879709f203aa0a9c69529f1030600286590caa196c0558b79049a094406040eba4ae3b8a060cd1f1d9901767278137007b04b46dd4005800a30b402e80099dce53e409f8834800b017477380091b2a3b9405d80d101b2334c7278567000a3b7c21b803d02d205c40b68d431c3e3f8c7858ee309f2114c7239256807b03446698d951dca001476f843700ba3b9c06c8e4f0ace02ec67a870d0f5a120a002c00507be3b82002c0d119a60364727805d1dce00246ca8ee5007a3b7c0028427085a3b8c1c18d7d18ee13e470f816d033203040a980e701d6059e8638dba81831ca43d6925a800b3654772845501b2393c0688cd300ba3b9c0048d570f4e1e943c8879b0e0a43946a180c1000a0f242688daa8183034466980d91c9e43946a180bb010603040b4816d09f203b67858e1e807b036472780d119a6365477280bb086e00e46ab87a70f4a1e443c4870511420e6c01e80831b7612ac6a181691ff101760048d951dca02ec02e8ee100b6115484a8cd301da036472781671dbe10dc01c81cd1dba0ffc775847f0f4e1e943c8879b0e0a174c06094f709f217520e6c0d91c9e036c768806d1b2a3b9405d8287033a1bc20b3c3f501db4254669805d1dc2002405680ab014e30b40768e4f1d16059c43e8e4f1b2a3b9422a80bb1d2a029c05680ab1d163b442b9802f01762024041824d04a205a476681c721ce421c8b74167a12a334c6ca8ee5086e3b7c05380ad015603b47278e8b02ab0fcc26240ed835a29f2060c0bb21ca020c22d8ff680bb0f9c02e8cd301a20354262405d96f202b400483db1dbe365477280bb086e017476880df01b630b40aa911b1dda030470186cf1fd1030676f8d951dca10dc03e800901762de407680c11dc6114c23e855d0c564fea0aace4f0f4a1c146148b3a8183113c91a405d87ce0ab41f484c4801336547728ee9001215942b08e4f1dce036406f8c2d1da2017477083e71191017605580ad1b2a3b9477485651c9e2e8466980d9185a037c76885611dce017421b8edf07e6232202ec05d1dc602ac0568d951dca15947278ba119a601b406c8c2d00aa037c768845701820944766860d1dda0a245ab929d0a7a39143d540c1815602b46ca8ee50aca393c5d08cd301b230b422b80bb1d2a202202ecd951dca159472780ab015a2e84669845706fa3654772842d017610443c19068801336547728ee900ba3b842148cd302ce393c06c80df185a3b4401780091dc6402c15790e88013036461680df1da20a146ca8ee508ae02ec004847d0f4a1c1472b88088013037c76880d9185a01b402d8d951dca115c05d80ad084e10dc3068edf1d9a3fc41418009215e444c8838e25034a300a004c25105060e0c02d82351f1a07340048e97165e129c0aa80c1034a06a470f80f71b7505563c883c9119213546d5815482cf01b402d8d951dca379c1428d951dca115c5398c2d01b63b4414382831dba3b342a287a70f4a1e443cd860d1dc60df4216889308ba103c26a8e1f09f236ec181816694e701940d68a72850b3bb414287cd9da2036c61680df19710a16036805b1b2a3b9422b80bb051219a43d18799050a133e0d48c02885301747708ee9099e3b8c0688c2d1b2a3b9477484290f9a3b7a214c4290f4a1e6c99547cd9dc601cc0698e4f01aa3b4402d8d951dca1f3476682831bcd1f3602680d501a221f413581ff0b663732267c0d51da2365477284572972034c068805b1b2a3b9422b80bb0f461f3406a8df080bb3ba4267805d1dc641e461680db1be337c4768507980ba)) (q (ReplayFast.packedGroup 6 0xf1e94885b68743086c5dd439d99a2335c10c8bc487374eb44da437d8b2e16ea1bbd3951d710d86297861f0de90d5e83f910924d90cf60a78c7a860341fc21242fd92ba313a160d4f725ad0ac60f981ef13a10abe19794b48537273c75d42978a5a55e2146cafb16062c8458b42878dda4dc2142c1c10c6e18d405c4283a11a37f42634281863253ea125d183077623dc8994235a56e520a0e6d29b1a7e194c8f041c5a57e07b20dcc5950f3e07dc0fc815f084600aa0d2c3952a6106866ea872283330ed4a984181809203c40c081148313082c000417189e648b2051d129014505b618d8097141e31020b3c3c70b1e17320aac09104f5054e62f821d1e65052ea458c5e823f1c946034117824e3e0a07ec1fd01fa2734176811681fb047c4eb80fc823f03f40fe863d05ca045c9af84e528ed045e15f8c91259d03f615f916b03fa273c1768ea481e7181c48540ed99de03062a688c50552499a051c6e505823f0ca2f4055a05a529c701403f8dca49e201ecd351aa6088c5e9403b85fa3a4c748402f88aa10dc01f4009a6322a32002c4790171000601d8c2d001200bc77280051c9e00042bd81c5005e3b941f68edf07c23b841bc83f91dd6005c0028e4f007a334c01d8c2d017a01b400088c91da2307478c8055052e3b7470f828d014605ec7768d430df204c40604055802e3b8401e8cd3007630b405e806d005e3b940028e4f1e323b7405181a31dda53dc14a8e00807700bc77283fb005e3b940028e4f00aa15dc7748ee707e23b7c1fe83e51dd63b8445f878f0f0e43bc8a48d4300763a5a02ac0051c9e01548778d428107046408a80f50981015608180051c9e3b9c0998dbb1ffe000463f803d0d2a065201ec0051c9e020c0c38d43007a03b40028e4f0106061c0178ee500020fc41fd83fd0992015477340ed800a393c04181871a8600bc772857b1dce04fc0764083805e3b940028e4f0002452c61681c50af63b9ca7c813f0106350a076d14b185901762778118805f00bc8a5805c81070124810405d805e0014727803d1a8642240c3800116f2237201ecc2d026200f201ac42d178500be0968dbb00ba00bc76f8cd308f60014727800101da3b9ca7c8c2d07ee3bac1ef80351dba0a6c1ab833d0386020c89140359dc2134400b803500ae030c03681a701e63ba47d68eed29ee53b407dc791079903ce77080c300da158407987731dc610b47f640f39dda53dc30c40ed805e3b7c02e812d1b760014727800116f20fd461681311a8603b40e1912303124632076c0051c9e00bc76f805d025a36ec1fa8c2d0262350c78c84bf00a203b4641811e81db01740028e4f06d22de40008fd50389020ea7c8cb3185a005c1fb8eea80bb00bc76f8001046630b402e8008810347148d2405d800200bc76f823302a901560e58fb7200629ba01fc0c31d2a020a017ccd3086e0e5423d80051c9e00bc01f8055015e3c6402e90ea80ab00147278035185a10dc02a824d014a1c343d68fc50aba448c0028e4f06c20da45bc86b680ab00147278f191dba00d46168055018601b4000808102d233d438182c105021e640d380c18346300a040c0051c9e3c6476e8035185a015421b80c300da000404087a50f461e6c16082810f32104c0d381a31dd24cac6dd8e1f10aa3b8a040cfc50aba071202ecedd00ee01e403d94b11c3e3b3422482f110d900fe0178c2d19a63b4401f8789005e30b47688cd300ba00fe21b87070f3a1e9c404929d04a23bb4766860d007e3b8a02eced1185a015421b803900da1e44464822910fa088c02e8d43009e02040608ee1211a0f9ca7c40c19a860014727837908aa0f2c1cd912d073a19d4255858d022e42342d5817b1b761f9c70f81a116ae173a040cd4300aa039c07780f11b7653e470f81a116ae0f9c770837908aa0f2c1cd912d073a19d42c885cf0b561f9a02ec13f02623b9c6dd805d07ce3b8202ec379073a168c93890c6805f334c017800f002201140218e971a86017477585a71e0e10dc01c80051c9e00d404080c11dc21e241f483a1095a3b9a060c4370186001472787070f4e33d423e81690aba3ffa040c4370072001472783c506f24a341ce94f70f0a3eb43c68ee9225a13540b3405d87fe0fac7738d831dc100de38d814a806b116422b8eed1f5a3ba2002c00114e630b40028dbb025e42cc6a1402f80023fea002ca73185a4614000c0050002334c0688a7c8003017477480051c9e3654772856508ae02ec03680c108fa1e943d187a90e0a1ce401a923d0106000401b802f04e63a5c61691511da20ac40434035806a350c0028e4f010205a40b680ec81833654772843701823b7a01acd951dca017477480051c9e159422b80bb006a05c40758edf018250ec04140c18102365477280ad084e10b47f88ee2800b03046a180d9185a001409881cc818302ac0568ba119a60364616802f01be001432a865b1b2a3b940538b7901e6030407d81db20ca0ddc262820103f6168c2d9824d1dbe10dc052878b073903ee06c80df10f9030606f80d9009e21f2040c05d000a196c27c85150102425466940818f9a0014040816901fa05841828ecd06023b74146805d1dd206ac1568251018230b406c8e4f02e203ec6a140c19b2a3b9402e8ee908ae001432c86550cb602ec5bc806500aa00bc8eb908b10fa3b8c21b8ecb1dbd) (q (ReplayFast.packedGroup 6 0x2ac7fd803c8503082c000878b23ca084c93a82808f1b49c481944ad84061e1c37489371fea0fdc10580010f16084493792750632004c01281150079080e3748ff50c0a1ba434e8653040612b43c78787126e3fcc3c6824d03fa1e6457382b10c3a2da482a47999fe61a8c3cc8ad30c3a41523ccc6a3049a07f4328865312aa2a9c29b81ef163e3ae43c4900d12fe295a3c7c4c100311e3610187870dd21a7433286510caa24dc7f9878d03e617c4169881f0ea642fc3c78add138a1e644fb832905e608c484047999ac631cc7448c608f1f1e340f9878f09c624dc98e89ba8f1f3adc93887871ace013c25686e90d3a194c8e8478d926e2b92256d31d072a1e1c3748ff50bea24dc30289d31b922b92101c4ad144e1ba434e8653095a13047fa91811e3e014408a80250406459c49b9435042221f452391af13a607bc80f44ad926e2a2478f8937155e12b44c847898c3e274a31ec3991d0a18f23c3c7870f1224dc0868a888f17479493a836c8f131ba47fa8937041600046fd82150422004c012924e8f0f1ba434e86531a251e160f789b88a8b049ca56439f873e1e142a2944706be0b8a3c2c39f186220ac30387850d6a0c6c9fb80fc873f0e7c89f478585d246846b5439f873e20ac303906c873f197c89f40b381660e7c3c28133113102ce0598bcf044608746984785873e48da3c1c60518951dce15a89c68e93318c7308ddb025e356208fc11f1b391ce639c87491c9a089472a47498436085c73147399c86390410f8e4a8e531654309938d21e6305a392c159116e3f3c2f08fd7222a184a391d0c105a10f36278865f0dce1adc76a849f079a3c52390c3af0992122ca1a94e68e3719b438ad03f0ffe0b3c6eb86888107020c264470b9afe13b416146c38a3a14d436147098c36149c84847038ca25002276c6e509d90b7e33682de837348240dc41098dce04220b3c67502cd0abe5fd82ae82ab0c6c0aa42919bf60a42380d26f29251bee1da94068de3128495846db863641aa31ec52b181115d62ba8bfe8c6b19b455840e58c5a039230cc8ab003117fe1b2953e8bab346c4c945cf8dd6428a2e6c06518d9123e024848e8b73194c8c945aba8d6559a2cbc65129c5164635187008b1f269c61d457b940a4c121c4c59f071115362cd8e1080734f6c9e7402f807200ba2a2c4f51fe5133e20692810ea512b62969356890f196c78044838cda4df419381eb2ad61bea1a4cadd064e286a149c293254d0b9e0a78bf11c7d0b0e46b8cfc8553165400a83c1257651d42a490e72a4a0a7605b8424837306e43f94239aa5a4a8c11c93ab145908e651692a30d4a1a9c5668a0701120d2450f877927ca07363aa933682f70ebc24591f709de113c24f93a12112454a094cefb273e394208ec7e1112d042637086e913b103b657983231459017602e854d0dc60ea202ec05d01da13d408440698b6e03f202ec06905ce03b4a39805d02120fec0969216818354dc4bd405d81da042402e86e30182194c6d3818325a10306076947323c603046f140eda3c61534371811d025206f40bd8da70a2e194c0608deb01d904a62a6811d22c201a437181cd0e8604a43298c7c839b15348f186e3039a194c2898da70472160463488e3066a09eeaaa86dc8473017408e41cd823a2d1408c40c3818603aa08ed1e30a9a1b8c08e86dd2aaa04742a692670ca6369c34a9317047201a406c82e70399047611c811d00d21534371827b18d2034c8ce84f500d214e407e427b80d2478c2a6827b1dfe0aa423983372526070a13dc069118a194c3288da71ece184a08ec06923c604745fc8df2823b037c2a686e324ce1b74329829d0a2611cc08e423980d21534371823901be09ec6b7831321861b7414e947b19ca047213dcf3d058508e6034854d0dc608e428b85130ca61b6c7b387448473153411c80690dc61b7446286531b4e3d9c2e84239a3c6153437184730c1a18cc677842307ae047463480e101b2034c27a812d17de1b8c2a68c6901762efc03482e7047207b48bc800104f613bc64a427b9a0e35a40d4800b1aca353c6a98d6908ae0944654423980d20b9c11c84ef256e45ac6a942398b2a09e48208001038213bc95b41c18472354a08ed1e30a9a44f477f911d1b4d01a68f1854d0dc601a408e8fbf038202e431986dc839b181c4159532823b01a408e854d0dc651cc13d81cd0db909eea3984910a9a04740349051262e126ca39811d053a1d220e6c49120a101a608e854d114a1b8c05b80ad04f651cc23384872aba11b40e6806884f7153445281bf084201a208ec54d114a12b4241811d0a2610842a686e3114a12b4241811d0a26478c18b86b70c921b6c06088c521763efc30682bb28e6035c13d4483a3c6153492084830666378a256c6e31b4e193480b44838dc644c4aae8fd288a713cc566845309b213cc2418ab50a3a4ca2241c4f309b2114c0d98483283e12b428e86a520aa040c8ff8ab4895b06cc4c9448388a606dc0d981ad09e6264c28e86a509e6120c0f582e9139e0ed425691d3025a44cc2dc83ff2882485a256c3190b76227c89944838a3a117635291ec88b7555468a445389de13cc56f444987ce311a216c127154510a671981ec882707ac0819450882311d4a7f440f8dca38321f6c5ff1b410f8646f849f1ca2060465143cd8306328a1e4d2e122b9) (ReplayFast.packedGroup 6 0x6cc9224055822a013401e865f1b5219ec98b9355278604b41a88dfb00aa22141fb803d022a4c5c1a8804d0cf604b46d493551bf6197c9e18055110a104626483d98086020a1d0ccc71b6e135476140558822176402a4115807a026c374865f022a127c2aa901b07420d4438e90171e710e8604d8115093e4f142aa86e90ca61a641d0927f21320f6489084c88743026c08a849f0aaa1ba4329869920361284251865f088a405c1d044458dd201343d2812d07b2221485984c887b3013409686e907ee0f743cc8884874307f488b85b30991045601e804d025a026c37491e90986325c08a9121263a2e1c1d084c324761e941088885216650ac6d493fa8743197c818437392da082c0938dc51b7e36f46538d831b850d7608c85cc828b325408fcbdf0436351c2668ed2822f0cbc184409b8dd2197c3f3809b0147405c0fe409b8f9a1f9c1ec86e9022e16142c4804d007a04b491c865f01361a445238373074222141ae8351095a028c3e39017007a0d441ae91271df604640c9815d023e3014026803d056211145f6814504160ca426f89e8823f0134602811f024e08645f043a18dd20e743e343738dd2045c2c48491247202641b98787260608421b9c03d0f9a0f64026812d0cbe40c4442409b8f9a1f9c2ff86e9022e162424892390132197c34c890b0ca6209c261839d06e64fdc04d439d8f0e448410843738fe20dcc1ce83a11772088466643a1844e0e82413c12d01320f0c56047cd8fce0f6437481170b0a14c42c48491009a04b491c80990cbe01948a5943523120ff4413945b202e0b5e55982d70f991f9e37481170b1212443f3903d102f46249a647e7822e048c781812d0fce2e1c8198ac08fcf181493445ff802a1ba408b858909223fec3e38931192d028e37481170b12124401e85ff01450f6637481170b1204b440b83e507b2009c00a838b23a22b0208bc6e9007a045c1af860525a21a6208bc7e7022d205e91c86e9102d1f9e0df803d06c61ba4026812d247250d464b9121102a084444288e50f4a0f8c71d41178dd204b491c81170fc21f9c40bc7a507ae122471d47e7807a00547f78ffd01651f8610980b71199045e374865f202e045a3e6ccaf12da335410587e0822f06fc026812d247207f43f387cd195e25044b68679022d1f363e682d7024e08b42668d0a8fcf1ba401e812d247213243f3903d291202ca3f3c6e9007a04b491c84c9104e39dc81e89990ab602cc05b82128f3348eca4447039b1a383c0978e8e81331ba401e80990cbe3a74a2345cd992a32ba16bc1f3248a476c72d40998dd24c7404c870303f90266374923b263a345c04c87e70b9a00f493a8351009a202409687db1d823a7c16b8db68b9b4c7468b8799013201343ed85cc8fcf181475145cd809a1f9c0f789411ab208946c786050b9920269228e05160d1f9e64a8d3c8fcb3a0c93a82768fb7137c2718a808f9b07bc0f990448f53197c33d8be88f4b11d45be8603102d1e6604c8d1702311bf608c914b21de3a622e6c1ef03e62c1c9b089b28133345c04c41c983de07cc4e64143a29643bca1c819281333c0c98e8f0d211a040c3749075013244841088143009a4234890821109c600f40fe804d184a0d8c0a2c1270b9a2fd20a1cf0303fa013458382d30eb61bf40e48127028a013401e81c9024e366c0a183630f491e3e00c8e050e774d5c54047239bb607ac10b955304f108b60938d10823b01fc0bc404d809a1ba491d404d8f9a1ea4557822d02061f343748677041601348779025023a0c5c1b8831f0e450136105803d1a2e08b489082110f9a04b4222811f06c6013408e44458392111461b813717c9013602685f1862e09fa222c0650446111461283630b99111609c81411b3a0d8c6dc422d807a345c02684450f9a04b43cc83530fb60d7c3c789790bf207cc0838cff1a7a17c409c873b04591f6e4bb8a3f154e041c0f9800b19fe34dc03f82d713761c0469847999a2e1f3409687db12ee2a9c08381f30f311f862fc92728fb7345c02687cd025a1f6c08389788fb71e643c287010416348c6a381371a011f3630292691a2e3c0c08c8445009a1f344bc8a41020e002c03f89bc8f9b00f49378d171e06046430287cd06c604b48a488d28f9b1ba430286991e06345c08c94170f561f1e0968ac08f570c5c328812d2ac2454403c8371217a2ea4a3244458dd21114381c6050e061a62222d31d023a2aba04cc119008648ca026cd170dd2452c222804d042a0844937821324ea004c0558f7f013111163028699088a1944a0085b71b2e29fc9a3404d809a1ea698e81fc809b452c68b804d025a1ea4786804924651ea668b803d023202ce0598ac0809b04b48a58d170f522d3c026949f111d1ea601e914b1a2e1ea43d580b386c602ca3d5cac10f53325c7c547a5827236b410e8db08f3b01645e4479b8e92085c3cccd211a7a04dc67f478f8dd235bc55440b3816630923c5c59b0bb23f9c30845ad95ca2a24aa381f3021a3b5c2d6478583e61e12116c20b04591e1e8f29550823b26f408e8aa88e7f368c2f143a383e628e433b820b074512b67c8882e8747186c78d87db0fca1d7c39f875d05c208b409882d287273fbc916890a8503452c8c4827e84070e8c1c9403d895a080c3c386e90d3a194c49b82811e3e130408c8189042249bc10992750026)))) (q (q (ReplayFast.packedGroup 6 0x4f240c543a3874638222a6d28f10d5062e0c5806f00e6244c44d893911f636d429a87c310464a5a0c5c9131272226c037807113f2062a244c54d0f3d062e4408e3f064623a43b786c08307022c048809713f20564121923f0dde08b42a6882482ff3bcc1f885cd247213d437391470bb212240bf85850316060c34a8ac107fa1a646d4855b0ca2143c862418b89ea0c5491c818b031a47ec7548011218e2b020c5c92900de01b40388cb7197e3f343068cb5198a172c2e18cbd07c6330a0bfc48900d6451c373865f00de01b40388577031605fc677915f198232dc65f82a10c1a32ec66286bb127117668a3831512521b9c32f806f00da01c475f8581037a062c0bf8cb7197e00cc7e68cc5196a172c7058cbc8b9b1b9c27a88b10cbe01b48a38fcf031623e4389800b021a233a1f8c3f1126616b627a803a8acb14b4037806d19d5158e5eb87bd22c9137e1218a4c89573864947449180de01cc5eb8faf11750fc61f889330dd2197c24884ab00323f5426f840910b24f8c41e44df80de01b49c488468923244c24883110dd2197c839806d02f23f5441b449191024a3c3b5903f263a102e9d6886687e3244c49983f110a21026036817887e3197c91543ed8cae128c24f84a1045a499436d802a87b31a0c07e43a38596116a1d0c31b1fca510c29d439d893e203a1c9c447089e024c09243819aa637440988c4286e73a04000437180f201ec05780b102ad0d76116820084770bac0e38e73254617f411d433fa21e09fa116c0290b4208b216bc079023d077610081dd045b090408f420995ae2b1457692f313fd07c60158f1d2625051653d8200824b01ec7e3411f8c264fa430b41159e4e3d241a18e68816728b456f92e91325028e3598fa08137014c0228402813316342fc87de80cf17f4502405599aa07c44a0404d96721ada023cea7014900ee374923b007500f60eb8d5c807700ec023811f009a011c02a8da907d60ff41fb9489013600ec3ed812d229600f41b9822c807b00f402380550632019c1a980d90e3a12b4aaa40678632452c0cb4055807a011c8a5806706c640946448047007a019c06d8ffb002a013404d803b0fb601541198351204a47648a88363025a452c03280990dd2028c38180b307ca0ff40a2835c81671ba401e804d0132026c01d804700ca452c09687db00ce0d448a891d9204a036c11980551ff60054051802d06c602cc70583d71b0244a41268c950016362495090e881671ba401e804d0132026c01d804700ca452c09687db00ce0d448a891d9204a036c11980551ff600540518363067e4cba051c5310f4a10e479082d706e63644126800b1a2236246bb8d791ae20a540924067809a026c01d87db008e04b48a586e900ce42cc7fd82332312004c00a821101461e9421c8d171ffe0dcc3cd8d468147011c0338ffb00260844026809b00761f6c8c486e9198e0454374804d0132026c023812d00761f6c03382331ff6004c1089189198e0154059914b265e0e842fa80a30a6e0ac4093872281670f941fe8699235202ca08ac3eb1c161a64059c6530229019e026809b008e00ec3ed914b0dd202ac05680dd00ce03649fd90f3042602cc1048c8906e2181434c87ab221217421b8c04d013600ec3ed8047025a452c04c8fef245a0f5c200833f86e617d495080a28413046471c9271149618146458fab1e12087c7a240b3808e00ec059811f9b821bf2059c0ab0426013404d803b0fb64fec663804701b204b48a580b307be0fdc1d0811f19123252059c0ab0426013404d803b0fb64fec663804701b2037405680b31c160f5c1c5811481674d34026809b00761f6c6638047025a452c04c840107421d242fa82170146394c2b28f0480ab08cc40b4047808e1814026809b0076011c2fa8019016608242c6833f092e49f402a87af0d524d8a19fc03b0132011c2fa80b30746082601d8a85009a026c01d815180324d5a059c0990076011c2fa85ac81472a04529849701462b4c52881f3021a18f2051c0190cea49f4093820b2a71015600c933526b21f8a023c03b0136026401e86e9008e01541c988e5025a028c8bb8469080e229c3a080b2822b144c64540a38dd200f404c809b0076011c02a8393025a10242058381078602ca02ac15104260d542044047a63a49a401d926f170e431c8198114807700ec3748856807700ec374865f008e01542d980a280ab00ec02386e9277601542614115807a2b041b188d280ab448498e87f6808f00ec7818815099100ee01d84c900760f647818047009a423408a820900aa301419f81f30206026c04c8915158e2f8c41d84e314a6415219fd121013601343748ed9073a0c5c1f68808808f00f48908c97009a423404d86e906c650bc80a909924760f5c442403b807a197c818803b007a1ba48b38047067e1a4491d809b0cbe078c10984bd285e2b0219fc6e90d324eec33e82112242130a0a8c7e10cfa177c34c4047a2ce00ec02688e507ba221201dc055022a082404d8099009a1ba48a5812d07be0fc41fb8047046648ec78183a527763ff405580ad01b643cc10984250e720cfc682831f0986040c0a883710076322c1128bca86e3026c0f98ad482a301340a882d2867f084c02a811501360134374833f06e20c9418b886f088a0e8424889f70652049c65289c88923158c5224445960e) (ReplayFast.packedGroup 6 0x4bd421240098012094c12c8b7a80132d841288b62800f4c7418b914b001252648c491511d02011437580a700020cfc052821b000e13dc53394df14b5086e37e80bf876a45a2052d14b0012454418b833f21d900268a585f105763fec021823305ce4c7405283fb017e086c08684c90011086e739813d1ee902fe98e8d351672359c0f98541099215ea052d14b0be20aec7fd8043002608cc173931d049a0e646b58d271a6a357c0058d651056086c2d380a5017e10dc2df8001251a1c346b087ad200e446c6b64399a29617c415d8ffb008608cc173931d07324e2c83e91a087334c740668d29021a2a34728839907d213221ccc45308010b9e15d9151046616f2137cc812381097e33f867b15de194449282e50e7e0622106cad51552250c4e641ff83d607120f3c18915dd079696481ec83733de42e28f5e836b0cc46ec922f030b022caaa417fa7664cc20b6c05d14cd01a6081816c80a319249fb867b05d61b8c7ec92d10ca2161c2c48e590d9e153c096903b0c2605fc227921700a2361c1f981ff00d105fe0c6808d030a110c05c9465048a0e4a0bbcdf9041905d620c83d30c21022632d82d10206477464e8f1c80e74cdc2a3406fa66e1fca036c1b91f2901ae035806f00d601b43368fb50d1254c41da88cf09ba23a2036c06d00d601be2fe892080db1ff43aa872d081601ac037806d059e0b440f5810303da235c85b885122ca233a038c2430e161ca2035c3f1113601c4035886680e307bc15a826f00da01c412f81b10e9a1df487b406b926605fc039808902ee1b840358175036a210c423883d1f5e1f143b7928f19ce20b20dac06b011201b40da817911e906d61f8889b02ee01ac49989130a4601bc0398c11036a1cac398904b0efe24f4282417582ea01ac04483f103ca2304540889109221ef460841e580de01b421e417580d60064044817f00de01cc4218847106e1a945eb87c10f8640fc1cc881280d702240bf817500d60794421851f106d0796291852d118101ae035893302ee19ec0ba84f11e6e14c437080890cbe05fc0f28cf7105a148c43d41e5926605fc0378073251e12ac3b681030f86460424a8509020e210a0bac93302ee1b8433d80890cbe05fc035806f00e607942788cf71e6e14c40ba87c50a0a210c0f3887a82eb05dc49986e10cbe33dc0bf83f10e661dbc2a6928f00de01b441681b102e90796037807303ca1cbc395903f20960b9c044817f108651f446041e582fe079442842e797ae141c24e88ba83cb1594467417782ee05fc42c83f111460224481806f00e601b4478849d087d05de1e6891303ca24cc137806f00e601b4038839d0a4612e426d84091c7e0b9c3b684950e6205dc0819181119d102649986e70cbe102435b44db873a01bc039806d0ac512e60378073093a01b421fc1b10c5110261898876879b09bc1f8808900de01cc03683cd1206228c0da8629093a23c21e6c06f00e60794608872b209636d41cec8fb01130e7449983f100de01b41e680890dc21024435831320e6224421ed165021e4a22204c3cd081224cc04486e1073a197c60881b50e5e1ccc398903f0fb21dfc168947d068e040c18f93170a6251c426c8e7719ee21c2204c93301121b8402e83cd073a01bc03689f7062647cc3ad873122ca41cc5404089879a02242048919073a02244448313228e24ca1e6c39d011224cc0bf8859105a1b84189907307e205fc418808910b2017442389330dc219ec79d8836873b079c1374399859e20f40f587b3092e136c3f692270b1616941ca85bb1091079e08384aa81130fc444d81e70d4601bc038826f0a5230443958733217e38fc04488b313f622040dc8920811301bc03881e704de304439590bf1c7e0224440426f82fe21420f3c9330cbe05fc1f8806f00da079c41888950dce33dc435928f0eda1cc48b288911daa0f34081888d0a5e05da0f3c6a3126605fc0f38313011206e48a388ad1212186c423852f00de01cc03687f50d5e1e84399843f02ee0e541cc81031ca22a020f3c881064605fc137885083cb0fc444d417f82fe24ca0c5c4ef189905fe1f8817f03ca1bcc44d818b03ce246443182f7864e48420f3c18b1136079c1ce885f05ee48421cec939064e01bc0398db5219e51ba17bc3271205079e0f283150cbe079c37086b683cf07940c5857511360e7400c891310ce079c49c88b30d46187c3fa41e780e601b43d0893911660c9c339861f20c210f498d41e583ca01bc03881e71272226c44082f70ce223a20f3c1e5122624e429b88e883cb01ac0f293d903ce4c5c9aa919d1dfd079e0f381e5031601bc03884b920ee14342a98e1501a65064647455380e201bc713806f00e20afc7118343113514360f2818b03ce12e436a807100de38b4309806f00e2166c2d089291c1638a42e5925f1c3912e69ec867b0cbe183438e85530971079e0f28797262e466419b41e58dc2062c32f81e50a1a01cc03780711c56062c2ad903903b2386c0f38fcd1c42079460a85848ab7062c0f2806f00e601c438e855b1c563f34151860b1c42076460a8e1b0b0b085c718455b83160794370865f0a1b061435b41e58cf6197c039806d00e2336c65f81e5262e1c74286860b28cd0796370867b00da01cc0388cdb197e197c81c84b903ca3284679924d17d21a5467682bf196213546248cde8317)) (q (ReplayFast.packedGroup 6 0x19ec01d82a30dca216c6d18bc12aaa3ecc06c803506be1a5c47286330c622e840fe8fef24e20cfc0b882cd0f52101201ac33310b655540dd80d90c663ecc33d8bc11b4618c45d0803b05461b94625895707e604b4279811910fa00040fe9271062e4f2c0b0836d0c1a1b5401a9391043a03a201acf2b1e5e33747948e2f1e4e374426a803486671c74372834f10990a8eaba86611082165433082a30c0a4c5c33d928524aa3732151c003053f2bbca9a82e90311023e318893b2a42545a001c0032aea000c04781c484f70a5c9148982811f000c2ca808f04de302a080cec71a59034e26483f91bfa4d2c174921726da113a047c0d30006198404786e503da04042ca952518564bd4807895b28e905ce5c38c130a4a146a080c0d321fa42a2069c003020207b483f8003020207b4328808f01a60f1c884947481a705cc001810103da034c047868305d209ec95290f128e909ee372836b06ea1b4ca8f417381a6000c08081ed037e195404786e520fe2e1c0b1902928ea439c0ec82a30666099a080c00301a619444708101076216ec9b68abc82031b9406980031ade24ac47086510d0604040b985bb157a0ba486f41738762000a080c6e506661b4ca2e40d3a382000c0e28b87218e023c0b992130ba2558c328907f28ea09bc368868301a6040406d849a82030ba41b580e301aa113c2d98f8081a7000c0e28b87218e023c0b992130ba2558c83f94750c66040490486530d063ffc1af80d31f6609ec9f584f684f74a7c8958fb727bd09be2fa940082e7000c32a9029038a2e1c137410191c2000e080800306321a0c37281730d6e4dfc174836e82e73e1c080c1010006023c372817310720a7c3278fd30c6224ec36c82678b2e1b720b9c68305d2000c0dd83190dca0db415c827b19f605cc05c410180061b9419881010376430c87c81731f85040600186e5107204040b9c0ad1fb25554324864b0dae11c4a8b41019fa6099c001c5fd070e023c0b981010c6218cc20b839f0006173a1cfc08f0bfa05cc08084170c6618c451389611096173a080c1730bfa0e1c047839f062e289c5a48119279a0524924884b012a44fc0b2812d020200aa1cfc173070e000c1cf44178d720b9c34184d909de46846978a84873f0e1c3728f87073e19fca1984491cdd0e7e1cf811909de1c820b9c08f0dca55342fe808f13020e1c35c82e70d4a1b94336843f02e6198ca68868b0ff6405c3dc950f209e500c4ba41738bfa19b43418417290a28cc2fb817315a910fe37a90d9207e47cc51944178d06019c8d09200870f18ec2fe833129623e1c2bf820c84f70c5c8e291c1178106861c3952a82db47cc4a5408f84f60c5c0b681a100ba1b942fe808f029241cc502414991de151a047c16d00ba17f40a4827b062e15443729073239a4b445028fd326ba07ac13b827f011e3f0c671427b82da01742fe820c83430c640a4855104f6068437291cd25a255547e186d8834305240d0816d1f0d0e863cb930b032109ee0a486e5037605b40d0827b053e1b5402e8fd50c9618443cb8d391f0d09ee15d8f8683430c642a8805d0dca10fc20e86b70c661244a3180b926720234225414983421b940a4816d082e12fc13d8f870376231c18c8fd301160cfc1d0427b897e231c3728fc304f512fe2108d0d1f91105e2fe816d0dca068402e84170292151c9c181eb0b322acc3ee84be8b331b940d081490a8e07ac0b6805d0bfa4e0c1d48683062e41cc25f8a5326ba139ca428a34897f31c48f686a724a227da20bc92502da194c6ff852283430cc461e83110d060ba48e08c6682db1b943308fd5034232540d0868302da105c0f5866d264d105e0f683b10cc207b40d0868302da16ec32b85990b26105c25f85af025a43f42dd86510dca164c2cc942310e916be80c834b069a497c828887d01a24a1a25fc05d09ed068625f81ed0776068225fd3812aea1b9425f8e7710ae468a25fc4bf076a394225fc5af097e45a22d7d3812aea1b942d98857234639422d2c0190e75156e1928aaf0ab61cda2c5c20b15dd16160d9814f0f9d15d62ca815f2179159619387810eba1bfc1a282cf042e40ba214d4530b5e10a22b1c6a51e7d156e7778ef48aa7033c22b84aa8a9f0c5477b44d78cf2049c3af87b920a6503426b454d85ca079a269c20b0cea0b3c3ac87530fd21d7c2694529894242c20fcc1f9257a07b2291c1fd0a8d01ae035879c8a1b01ac81b450980d63e4a283c06b0df10e36035838c84e701ac139450580d6389226dc06b0e3112e60359106895701ac866449188f245c2221ce5d0c26192c7ec443fa1961ada17cc523217e412c0a791f905f110f693787e4884b541c2ac440b8c0a0ec42da86510d3d1026278803a879b303450b42e7959e02661738acd013213d401d9444813302645618f0307990fc69ab8a98813302641e9c03b09e60f3204cc3d315922afc04c942707e229dc50b86e10cf63cea1f8c58d0b46225c9cd8a990ea6292433a8647092a241204cc3d315921634370865f079a13cc0f983f120e63f3c1898def013227021f8c6a923e90f4e37086031d190f3654c815114ed0e7655f839914ee139c9ae4399833228d2173c5fd158607145db8a988527043c9e342538ffa1d540ff82ce84a317f45614233815602b453841b5866206d446a8292843725a43c78a64814b) (q (ReplayFast.packedGroup 6 0x7d4aaa807b185e51a20bcc07902f202e20fcc9f714a646f20fac06d0bfa02d43368a050d1620143ea87fd0eaa14c400c856b035a040418d83a10c29040605a810082f317f43368a050d161ff400c823d156646f44fe4173813200d420e880102e6447c0bc86110c2a195c32c864b00f20ecc58941798aa218cc05c803300ee41ea0b9c41d118e531488c9554816b026403680350b2a02d40b9841d2a4a4afa0b9c06d03da05ae0f5868314ce4d7205ad2090b2a198418d947b11ae07e40f681f70a76372c36482cd0ba2381c3cb868d1d0d02660368099016a05ac46b81ed045a42640f5858f26ba05c65358a3482d717f40018a2500ce483405a806702d61dec3ff8fb482d717f43b4831b26ba07ac9a189fc80cf01b403340b58d06000c07e8595016a17d4336868923ce07ac0f240b58b2a198404c803522d249a48738747280251d204cc0350c66026405a816b0ba209144ad416b800618cc04c83d9016b02dc5a4823d11b6547448392db18810266319806d00060d5404c86b3016a025ca0c8cd8816b1ae4173806d006a3f6c05a85950ba2381c0f281d908821fdc5c391ba816b01b42fe8ad500da19b400186a5003202d461f9379134205ac8dc855e816b006434180b481331ae4055806d016e0b9c352847b0c661a0c0018019006a1b643a1954d0542110c29885d10c2a19b420680990fa602d69ff84e7290a42aa04cc0191502543ca94406d80da02640b886e31fb2000c05a947b0d060bac8f841718dc63f6400180b528f61a0c175812d0a8a2d0a04cc17100bb017404c41718d4a017401a817102f2147c0fa86610b2a05cc0e241f583ea19b400185fd13fa27349e68a2521b20a1451a41f582f2000c2fa943303ea17dc2fe94ad139a4f34512829b199d07d602e80350cc216540b9956a82f3000c50689eb136e0c84908417180da05240b5851f00da05249b7816b8bfa2a120a4c66103fd040600183d8811f26dc4de92c3128901b62fe805d00da023a052c683140101b6001806d0dc602946b7831d00ba00d40e283b1157a4f0484e40a5814a01b402e86b9020205ac0a484dd05ce1a94336825e82d717f42a381eb1b3e4d72080c5fd0a8e07ac036805d020228dc53a83d10ade0dfa080c0a50a8e07ac036805d0d720524aa58a350d0a0b9c35287150de9029602e86aa80db01b42fe805d011f4aac64c406d82f200d42ca86e3038a4824330805d0bea09bc2ba808f014a23ac35b40518e1601b201ac17103ea099c01a8649227e19441d892c909162af4a09917300a100d613a826703ea05c433f8651006a13641d892c902022af201ac17100ba05ac01a82670cca4d7434581eb0ffa55ac2a487b1072a09ea13ac17104ce07d401a82750389099e0b8803502d601742fe8267152a4dba14dd35d050b09544914267806a1f240b541f5806a05ac275803502e21b8c332864903ea3f642a381eb255907d6133803502d605c402e866526ba0a1496e852b0a3e07d44d242858d161ffc55986b90dea1a941734267806a07b40f5816b0cfe0db426e8efd155d097e38a95570de900d6142829b02e2017437180350a9249a41d383f307de165c2c0403582e2017414d82850ca200d48b483c72a46097c884403582e20a6c142803502e2192489f40358dc6017401a85d104d20bec83f8266806b19fca9a867b0d9e547c01a854c85370a140b88651294a50041d892c9157a45cc885951f0d9e184a0ffc315227d05e60ff8a3482d705ac33f866502f207140f5944d217105e633d8a8c82d705c402e867b0cfe05ac5778a7902f22a1a0b5c5fd02d605c4371805d0c924b7453a86a5053628d485581eb07a23f642a3429b8cfe19eca42416b8bfa4f3400185fd141a1994345935d25821ff440387690f0205ac4f382a31cb505ae0b583210b9225ac12b89b282e30a6c19885fd150a0a6c0b8866504a61a2a198c331053617f40b8835306d60db647781ec86d7125c5544353803205c414d85fd06620db41a981710536006433d85fd06620dac33f8ac314022b9447f864113f90d4e00c817106a60a6a1b6d20d00061ec42578395144a19940f6953103d652ea1b5c6650ca212641b5868b06da1ff21b5c4990cca1a2c3fe87b10f7e12bc56a86a50cca30fc5548a59085e3eba198c29b0bfa05c400c8665066212641b5868b0ffa20143d887bf0faa12bc1ca8ad526922aa21b5c01902e20a6c2fe833109320d4e332868b0ffa1d543d884af072a0d4a198c3310ca20dac97d920d06db1d543d884af25da0b3a1b5c33115850d4e32893b0869f00d420742a38ca219541514333806a4a92198c6510ca624343678dfe854731843688c72853719ec54680190cf64d5c55a4285850a19ec57442858cf619fc577817914f2190c0f9858d0ca20a1424b939b09a6186c310890d14750a1633d8ab482f33154354939a82e319ec53340358dca00d433f862b0db20d4c42980350cfe1b9431586d906a60d3c198831f17ce2f041428003053606ec9c2817902e2290a0bcc1ad191a2b7c4c98a0702f2332c622429b8cfe1b943158be70752550489c417194aa38144b240e988a613da01ac2a3006a03a40b8882b00061b945ce901703fa0a6a0b8c0350546181a074c2e9006b0a8c372803b0cf600d419894b12152522436c8bc12aaa1a5c0da80d903fa239201ac3330c66) (ReplayFast.packedGroup 6 0x3c5c78b890192011c5b180310cc21ad432f807d04fe03f44e780cd084e113c1f98b8b010a3a0c0044085810a1c1c27280fa808f003c330865f00a6455401e81fd170600b4591824d008d030e00786610d6a07c400780f701862c22029c05322a903de114800f0cc21ad411281f11605017e00781c300be03dc5848225160504ae325866300ce45f42f140f780be08a40e1805f001e030e1138b62817b198432586490cbe17a4415405f80be0fe413a405f8c96030c0e1805f04f62dc202fc0bd0386003c02f80f716c6042e10e8b5e81ef003c11180c784322dda02fc1c300be02f406380f703be426a07bc2a507de003c35a82770556050400786610cbe088c5a98ba1139e0a1407e40c388ce11b430840bd83862c0c0078b091066070c581800f0cc21ad432f80bd09162c2c741827701860b9205ec1c31606037c58b405f80be02f41fc8b1a817b017c00780bd07f20a6a05ec05f03860fe45b9405f83860aac133825f0b7e003c32486b104f6017c5848b1b161a2c441f7805b161e0de410b8b050bb61b6458e846307961e4405e8b1903561aec06f855d08c102f60078b09017a0e34580857701bd02f623581c30cc606740d381a316022bf457f80e11fbe15dc07b850f09260a34975844c80bf099c007805f04462e1202fc00f00be0fbc14d405f84be099c13d800f080e017c1118b8280bf16fc0078223170208645bb85db172205045a9812b017a017c59b8b21021615dc2668b8c82570a540078509034e04fc5a08b3701de04aa13dc00f162e088c5c5426783860f8c13340c785762dca05ec00f018e02f4591425f8386003c13d825e85f7093407e42bb801e0a6e1118b8e84f7198432f860684eb070c133c00f04bf2c6c5c7824584462dca0ffc65f0cc651620fcc00f0cc21ad40f8c1d71d06079698481fc8387197c174800f16fe2c2c0e18b9d07f22e640f2821d0001079635a86b102fa04fc02641c3801e08a45bf40c39f0e273a007c0c3001e01e40108075239646b20bec04f22a9037e330865f0cc625c40f98a051555030e35a86b10cc60794061811901be0d8c64a804c81bf037c0e140c383ca05f40fc81f102d2037c32f82ed1c7a072c3878b9f01862c9c3a891c90432438c00040c38cbe0bb406181ff1731030e2ae83e707f20fcc2b99481172e030c5c941ff8d6a1ac409c813f048907e632f866306c607e20f8c65f0cc60fdc1ff83eb07fa452c0f88363283a2e620f8c65f05da521c90a8af91731079635a866303ca07c48a58e9883e3197c17481fe83cb198c08c86b50d62197c0f282e9009907963318c9482fb197c0f8910503e205f432f866303ca0a6c0fcc1bf283a4dd20f8c1f102fa198432581f5173a4b8405c826710c907d632f82e883e3197c0be866103e2273c0fa80b9058a07e4174825e84cf05f4358865f0cc60f549b5846d1936557a12fc00703ff2d5412f8b0a83f3197c330864b0c921ad4358866306c62e744158a8d07aa04342f7804d1a7618920f8c65f02fa198435a86b10cc607d416281f106c62d9c546927103fd07c60be81f50172197c358866303e213648f78a6683e3197c0be86610d6a198c05c81f121b649c48c490332496431c0fc92b704cd07c633086b10cbe198c5b98b71105613dc1ea8c9b26d505f632f86610d62198c05680db01be038c97181f1057609ec0be89cf16a22c0c13a813b211a2cca0bec6610cc6019c15582b11b4a1ff43aa930702f90aae32f82e916cd07c606f80db0cbe0bb45aa8e3d027607c48469048854717bc415429b8c964b8416242858b56033213dc661238a3f4c0fe42758cc2198c09d8135165a1e3459e41f183e22d0a133cafb026a2cc212fc6b50d6204ec09a8245809a42345a141e58cc21ad4358865f0cc604640f241ffa066043402641f98cc2197c33191a1165907d632592e083e32c2c09a8b5483cb468402641dd85a21d54193876120a506862b286ae80e30dc41898070830b0ddc75e4171946a104c9e3406d857e3a92033c06700da06140b888ef038905c60e281eb02e105ae0b58546830b5384033c06d00ce029600c85fd140a02920bcc07900f6185a0b9c08d27c2064a080c2c9297d02d6049815902ba01dc18a80532432510c22693e111c65554123833521c2196418740a382b201dc18a872504920c140d0802a80cf019c04c831500061a0c01a80fd057e198490480b529fa0aac0808fcf014605640b9872504920c0c8848d1c82e70efc04985aa8147000c34180fd062a05cc0518df682e7000c34180fd0b2a39fc0f241018006019c04c868301fa07b40f58035016a17d451a40b5a4121654330831522d249a41e392851b9a2e1c884924f061a144431887251fe1026618a816900061a0c126801d13f2090c46a80910a7209f48d3860710ca0b946a591c71fde49c47898ce900020a2c0e9839718ba01140ee872503e1024603a808b01220e8c0ac845a80cf040418d80b50cda019c04c8173118e000c01a868b0ffa1d540bc81f503f24d740f5818504f907e652586df249e40140aa41f58c1a08f419b86de82f3231c28986570c2255549ae81f505a105ce03685fd016a05cc3368a050d161ff43aa88050faa006429881f90ad606b40bc82d10206481408041f583d6040c5ec4179816a01b42fe8099140a19b4345801902e61ff40fc855102f2))))) (q (q (q (ReplayFast.packedGroup 6 0x265a030c061075e03ca085c1d9023d04160938a3e81f71d54167876915b2270c4fb90830ff23d0412a84fb237903de5568f4113dd037e002854081930cfc0154087a05653d2007c0c9001e13d401d80868193003c1e98087942e021c1738327117a2a62043c08705ce003c1938abf0dce13c44738a98810f29dc08682e703ba2a6202bc3270ead003e04380c9159a285c00783cd09060b9a007cacd0cda032450b859500ae235c00e81ed13ea07ac38d8321142a1dac179800f05cd032e695818a81932b342fe8057159a2b0c0e281eb24ba0e72063c595023e439c14e8d72818716543a2811f0706107c00a83570a9102f6242949a80b300a4124947480af260c1738057267a285a02bc05700b2021e1288acc80b3015c56680590a8e07ac4c18a35033229dc9618a9880b3260c02c805f876254c202cc171052629da02bc03b09e613d417384d90436324c02b8059092e1eea02cca9312e629946c5931e80af00641f8890080ab05ec61840538b42009412481010f26058a023c0470bfa2892023c0530b7e1a0c303868300aa019c02b8053008e4f1c0818c310475015e2a381eb00a6011c51a405380a601644f0805680b324bc02bc5fd15ca28d40f585470cda17f434487fd0ed21d543418055281608c47d8816d1bf203f202ac5fd15d6014e2fe805500ae017c19380591106032c336891d043e0acc029405fa89201663bd87ff1f6a1ddc193892d28ed015e02a83270cda1a2440c881b0ff6201c3af8781068a0a2423283271106067c06586230eea1f2c26d850500b20b6a02ac5fd064e16fc3368683105626340d88cf080131ae44ed89fd00121a0c17d40538d7e417439a84650c46067c3e584aa8013289400480478b7e2192004c66715ca166c004800f05e637d4491876b0ec604cc16f400f8462184c3109059042e1afa004c6671e6a3d2c3b38f4308ca07443a540058cc6001432f9458800b0014004865f07fe0ba45cc4005808e003c0298b8b1762015402380531762001400486610c96192432f8e811865014e00486610c961ad41fa80571f1e014c0fe405780120fd41fd8057000a00241f480bc80af00243888b7317462eb40078b8f0d6a113c13f8b2b086e09644d54047800a011c00780090cc2192c32486b50cbe015c1f586070be63a045b88e8303de07cc13b89cc80af011c32f8bb10cc220ac002800f17162ec4004864b0c9217ac7408055844a2dc2023c047000a0024330865f00aa017c9b583fb24d615742b9882b000a003c5da8b4d171e2eb45d38b5d00ae066c1448669019e1154042c7ad09b5017e1ff800880ab0fa400440478012011c1fd805f0012011c5a58baf07ca2ec40028bb3174a4dac02a405f80120ff4023c009008e017c1ff80050012198432f83e9174e4dac415405f808e001400786b10c921b5c3268bb317162d2c2c08baf17562e94144846500ae06a42a987cb1916144ca698e0a808f00141e2805f26d6011c5d98b4b175e2ec402ac4d50b822aba023c65f0cc613dc00483c507ea001402f936b001e1ac433086b50cbe198c2c380d9010a4524877882b008e0a04130805516e50216002800f173e2d0c5cd8b97173a2e4c5bf82890352033c283405f80120ffc2fa805b000a003c35880090cc2197c3318bb317162bdc5a58581175e2eac1448465003206a426a80cf09722aa455a866d14da2a843828645103a0a5c5ac8087229a2ca2029c1d92ac1011e004865f2296516c1764031a29609fa002c1f50009005e0868a80800b00240028017008e0fa45ce800f16fe0024330864b0c92197c41580310bdd011e00b8b9d001e2dfc0048b9901be087c1b98b66802f002432f866307fe299c5cc4005808e2e5c0048005173a0fac1ff83f7172a2e645c98d8322962c9a002c00f16fe011c5cb80cf0aba0024330865f000a0fa41fa8b951726115410f848100021e9c740879116ce174c2d385bf02562ba2002c00f16fe011c00b80090d6216242c080d9000a0a9c026c21f0001011e00486610c96192432f83fd07ca2e74151800907fa2e740078b7f00633a041128b66805f0434082850c801300240178031008e07d458540478cc249c4331821d0f1a2cd409890c7167d00c600781f516fd00be017803102162c0a018c223106500be0078b09018e2d8a004c00f0cc2197c00486071056085458d8b8f048a003c33086b503ae0792004c661006200bc0fe800903922c0a004c0c3006200bc00480470cc207f402685db0489013633081fd0c9619242f483f3044607fc5b840478cbe1984018802f01fa0d040fe800900be10142ed8047001e017c5b785bf08061364026822316e90136144822316da2bd45b585d30a121e543c886f70f961e9c15b8627253a19a430f84330a7a06bc12e40318012030c2ef8b1b044607e45b9402f8012030c2df805f001e192c35a802f1636176c58e803100a6021413f4031962a0a245888455161e371c2e9402f801200bc11181f916d900be02f8031008e002433086b50d62088c0fa8b67172600f40be8b27009a041c01740478cbe0ba45cb4031801e1ad402991de8013030c02f800f0d6a2e3c5c485df170a011c8ef800f00be16fc0618b09171e177c5c285db17222e240048b23008e2d8c330864b0cbe03f44e780cd084e00c45c180858cd61842018c0c90ba61e443d3847e8013) (ReplayFast.packedGroup 6 0x166c033867f0c563dc4010943d298e3df41ee8efb0f15091610d86831f0e03f211fc2690636151a074c3130f3e090c074423b8ff63ef43fe87bf0bfa003c5f18501081a20443108c0f15d505e62cd8179015608f473d421b9a9207ac33692ad26d2515a034d0d30ffa1da43aa93a300d23bc210cc5fd15d5082627b840283ff17f456a41f982ba07d20d2d0d7034a31920fac3151f4239fa0f8c49f0942195c16b83ec83cf09dc1e4827c83cb394400741e38a26003a0efd259001d042e0109373189a00a42d0810a83bb288c2b28ae683a3008429141c3a5f227b20d8c49d2676424c40f814d0f7e23446e941afa32e414a0d5c25b274d06a63eb86af272e1de43b785c8834f1a8c28e853517aa203431f904b0fdd068e0ac824309121e7c30a81550b36377a0cfc15d048627e489d8d39065a0cba0cec091193d066e05a818c81470c6c9254069859e0b440f58068800b0014051418d800a1c92040c0050101062e0028fe0830f00145894181800a0e420bec0050bb905ee002834a82e300149fb4163800a41920a1c005268104d6002834c826300147e04113800a309a07dc005227d03a6002851081a700147ec40bd800a078a049c0050d1902260028fce810700148184075800a3f72038c0052329018e002901880c30014807404f800a1ada024c0050cb9008601084f30076013c97b8048809f0084279803b120a194c8474049804213cc01d82e3004213cc01d8049009e0ce41d782832956044c48286530d3e12343018ffb29ce0f8c5188cc928322f1c4f889d913ba084c27188ec809f0084a55811309e600ec48284a100e2008c7cb4049800a0084a5589050ca6195c8e1804f094613cc8908063075e104401d938b0092180c171900080ab19e4886404980762a7c17191ab10f90086010807509b201540cc92ef0c6a1a1c3fe8755075e4cdc2a4402180aa00840248003008d012602480550bfa19b401081631302534400783af00c205c203ac021075e130478680830cae361202ac049004201540b1800f140e264c56f8585156901266188713009213bc919802180aa0ebc141802109de30c42459047157a0baca3581870eca0ce403a919f1cca378409b8f4e80eb30c41d78abd031a47dc24584ef25de050ca734021875e0a0c0b18021099201d412582e907fe02242aa947e81130ebc01084c70cae01d471984c904960a0c17483ff25de235c0f5863521a2136447082bf070252ec8b54075875e008426384950992136402a8163001e01d404480030bfa19b434587fd0ff620143df875f0faa024c9a48a111eb227ba049c9f7143246cc54e4089875e008426384a3099201540b180e901120c6c6e74089a376025c6e7407582c601541d78021098e128c2aa806101260c648dd8097092a132426c800f00ea17f47da87fd100a1efc3ea90ad01f501d60078dcf041201d44fb842d291a2b8a03ac6a523fe158c42289be8043022403a802102060ebc97790d1226638cc31a82e903ae31bc0f3408982c602f4030855500ea0ebc14182e91bda044c24680891ff6316c09a8e71030e16742d540938672024a05ec9b100ea008408981110bc20ebc05e8097120e0c6c09840bd9362034c05e80fc81a7040c2fe80d329a24b02069c0750042040c97790d1085218d434481eb25bd02f617592ef2a6a079a03ac11302220ebc03a80d280c3018454d40758226044402a8075012e2882049c2eb233e3d42030c5fd17c5015602a806102f600141d7848d28d63f3c26391dd0cae128c04980bd0a9e44d4197911481270ebc263865b091a0c5483e8093286212140ca913d0396091c157417b875e0154a358111022601c41de8d930056106c91185e126ed034e092844c80e3001408983af091a51ac18a8029017a153c1248101065e1c92030c055062a0ebc618848b157a04441c98181020101560b183af00c201c42778c3100aa47dc55e823f0946018a038c07102c6018454d83af0506155417495031bd90226303882b05d23de2038c005075e51ac030807119ee246c02392ef0a9216548b481990d0228f40f587fd0eaa022416a865d0206034a038c0610d6617f41d7816300a605ec977854900e245a40fd937300960fe49c5417b8cda003c4c08be329a205c67da87fd0eaa1efca6889870fa611ec223840d2732221c4ba4061875e05c4030800328d605ec161804682f705c4030817b2716000c1d7828305d6071c0be8411146105f6001818a82f700140be86b3075e05c4030946b0006429c0bd8283258e0bac0e39217097601240c08f1d0bce0c34184860f0d8e19720bec17100c2000c1d7817d05060bac0e3819b214e485c89080fd0fee15220cdc003075e4e2c0c5c3f922d2011a0bec3af0982194c45485ab02f70ebc26084a30cae3c34a3580490ae2429c89a862b29cd05c600283af09de30c489f86e3157a0c4c247406180c205c4977829e80c34a640b183af00c2131c329914305d64a8c0e38c8d1a4d01860bd816300c237e48118e4880c30ebc0be938b00c20fec208417d8b46058c02492331b9e114a030c5a302c6373c074806082f7058c4c285a3001e1a941d7912f11aa10346e780e9102613043e18495266603f20b8cad7155638144c7416d8fa24e944c94163875e0f82098d1ab067d04ae7b98c5b028239c2079c7530eb63ef43ea86bd20e2)) (q (ReplayFast.packedGroup 6 0x235c0f68a3d039a1ff2006c02d005e1654004804711ae07b4820868305ca0004001823704d6099400683390bfa277417e8f2319c2087c7a985b307fa0fac7a38f4d251a3d22017c02f005a000c0068047001217f4341882b15d601a44fe402f8bfa0034023802d0636000c004868310562bac4fe8a25147a0c8c82f8ef90ff900b601680090bfa2b940178b4721b900be0168003001a00242fe89d11336272a016c00300121654016826f04a628f2016c0090d06000c0e2800d005a41fc340933f018d00b6023802d24ba0064017800300124f74006805900be0204530405f800600349598a0921b10166001800914ba2bc43c492b2805f011c016925d001a00242fd941529ae06645358a0315122b6c30f85270d4e0692016c0030d0600240e281eb057e003419c953505ca0004016802f1e46087c51a402f801a002438b8a34805b0afc19c91cf1e46082c4ee4003805a019c001800d008e1a0c010802f076e0aa407e402f80ce00843418003005a03f42ca81c503320ed40f5907f221204a408f402d808e019c00180090d060c6c9b891c705ca008421e83ed1a5600b40e283b503d6130426c935c805b181c813814516921b14030400d808e017c04c808b008e0c5402f80670006002434180fd057e48242ca8149038a06641da93ef208207e483f8b87021607d48ea869505da003c02c811f00560fe41f383ff058e200c3fd8bef000219b435287f720ae442c0168d2b0fd20e048bf84950b723124025821d071e0754310816717a63144006802e8117017c010806680bf011c02f81c501160c54027801d0b2a48240fc907f170e023c0618249048e442482b88c31bc601140de857d01363eec880408f803a07d492e9209062a0ec42458abd256a442c0c6408b80be07140239209011e003c04584d902163eda047c05f038a011c00e81f881170024341804700be00749048ad10ffa1ec4047887909f21d5404581c503d6165482081f5014a008408593ef01864fe434083f907fe0ba418280491af6070400040a580120e6c2fd939c811f040c04780a509f21a0c023805f038a00242ca9041062a056402786ed06ce06ec86391890aaa2f6c0c48a96814b1a0c023805f003a48240e28595062a41fc05280890762065ca188175091a1bb4885921e814b011c27c805f038a007418a80c30492415a047c05f038a011c00e81f48117017c0e28047003a4824894859525c202e407190db1b0e07e400483012189017e02380090d06017c303807301160afc8948fe903fa011c18a80cd149e0224010924906ca0d641b481cf1d3231aa045c009008e01cc341860700be07f455d40739d0608448f2922480bf090c023816900121a0c415860706e2067c51e88030e7a017c8ad8073119605541ae407383d6090c12682ad057209c4115822f26420d440628f1280bf1a0c004882b0bfa28f44038607008e0c5421e82e510ba0772023c05f008e482405286fb0012019c045854703d6023ca6a8072811f019c00493dd0116151c0f582cf011e1d7494a880709ba498c34440a5808e02940cc808b19590296045816a812b4f54535905a811f0024045854703d6513403380728117011c0e2802100ce1654a0085f503d60024039d1e71479011e00485fd008e2a9c2fd93c7146a02ec0f5808a808f017c023831703160294023805f001217f451380210a8e07ac03984e11dfa2b4a039cfb50ffa1d54010807280bf017c0fe8095011e07bc2fe8683023233541748d34817725d40878a68811f023c04ac05f03a1022e010854680bf022c0f7805f0732019a02fc00927ba02ec02f809527a902eeab6808a812b1a8c04581ef001228d438a94d506c2535a045c009038a274c4a281eb21ba1ff43aa810705a9020675689e28097274c15a8a288013012c00482448097086c2fe804b0042019c44e404b8012086c34180fd043617f4098820d001321840048243009602047cc86ee8103166c125800911b218bc025879f0626086c0bb8d4124e2196c32a82c9165e02044af80468097002446c862f0b360c4c121808b24fe086c4308fef24ca067c02388610b363fbc932819f048623646b183131fa614e498487270096076c7eb80e902f6175c262408b819a079a004c24b00120c5c0c585fd043608640458095065227f204ac5fd18022aa2045c21b03fd002610d804704960254045821b0bfa08b407589db001203242fe866d045a003c430859b0c261844118840d1fce17b42f985f50ca61a243fe87690f7e032c96e9513043214fc05d40c98d061bb49b880c881d7166c74190990c5e184a064c5fd271e003c3418be30af603dc7da849d04750256045824b04361a0c02380d30dda0c6c04b817901ca218404a8cef2a1608cc764920f058a03c4064408b90c23a8410d824b0bfa276c04580098c42086400488188177284c7d889ee8117166c3098e8304362184125823d047e1844210817d0cca09442f683390bfa276c023859b0c2210842118613047e08f45a4824b10c2086c3418169190a013c376855d19de378c05c80bb011648141e182e51e8e3d347aa8ce108b203aa128c6830bea1a243fe8755008e013c3768cef01724c2c902417d8b36184421086131d0608fc11e8b490496086c43085eb0be63df41f18251008e33bc2c1850b02fa458c1664251847e1a0c376804e8497) (q (ReplayFast.packedGroup 6 0x10146ee85db10f9025e002807902ae0bfc18a8fa30322003c1b8809701de023c4ef4097830e178486286110bae17942624093862a00141b88079216a06447d181010612153c32c82cb283631341c487ea805f00740028371013a045c011c65b03a23c72007c005005e01ec05380af0162008c0078171183500be18a804f000a00bc0b88093020200d404b865b03f20c24186802b054253ba04bc315006a040400e802d045615e410d81931f460274a278f9a812705c418a80050406121c016402f862a013c0028079005e0864007822b08f254ea03cc315048e0c341858659292d00be01a8315020200bc7d18f9b1e3a00ac186800d27f63972017d0b50dd9001618a80fb005e025c002815d0202013c01a807904360864705807b01be50147d190a529e2082203cc15d062a003c11586cd0ad900d60ff820d045500160178035003a01e4071816b02fa022400286cb0d9a17447038249058e024a002c8e1062a16540898309060e091c124813502ea16ec05c80b5011a0012089c2c9022604d61d583bf1f35044e16588e1062a16542dd8113060a066a089c3150b2a16ec1858fa102e501e60c081690d4a00bc18a80fb003204d40aa86af0eba103432c861700f200d432d8113059226bc9d84181805e00d4a5e4155862a03ec09a840d005e00640c0830902aa1b2c04441558d4a05520c0c31501f6029418a802f01f6006435288130f86053487d80ca82e7092403c88c31cfe15220b4c01d01f905567038145a12206f209ac31501f600bc00c86a504a1024e0178035012e007418a8249048e01e4306860f0dbe0bfc0248181026a12cc04a824b01263e8485294050a92181c2024135883202e40b9808d097a0652049d01301263a6a04bc01d007e025c07e40df8a9e00ac366800c812f502c123860110fe30ea048c01d00b100be00e8059003a00840be831501f626c401780a50ac640fc9d6402f862a39f40ae800904560404962820d1f2d0076017801d049a0c540b488d5033a090c048882b087a181c8e28539036a0b940008f1319d20a2c0e9839722a23172017c09701be05540ac8145005e034c011944b222a04d20a2c09701be068c0aa801d062a090c18392250cb605140c141a78a3e019a0d1c09702aa05740a680df034e1f0441081a3245e10343108bd701164c0450641a7a07e025c0aa80df266e060e0118183193d055604b80df1841025e04b815d062a090c6e980d3061601ec10c84df0dd9025e04d86a3003a0c540aa8097048638241858659063e31cc05281790c421b0a0aac0a50a3a026c0a686a3003a025c0bc81a7245e18840aa41a7803a025c0bc809b029a0c7c0d341559c2e203209ac1551a29025e12180970112232c3768135039d07169e981c4847708ec7b2400f82ba003a12ac2570191094e8258fbd0b3602940658235081a184489786212676026a0d8c0a511aa23640d8809a84a33f4411a4087a0aa190c9734003824608fc0df925d010e247c95f809f0262000a043c23f0b2a4974091825119560ec40988087157a02acab24251847e497409186eb009e07ac0df831102ce05f40e193508247048c11f424b815a02c498842459db652ca11fc0df1056065c0de81bf02d616349c38058840b0be43a94099977a02620ccc1bf0262030605d8069255e032a001c1c302fa06640019357018106fe0df8205192906fe08181bf06320644a2d85ad0d2a452c4ce4205848a040c11f945b116a320c06f8204848b1024174423f8812041a097cde9025e39b211dcf6f09fa38d211cc0091a2508de8258235814a3ebc0654233864e22f2075c0090985025623384b2811f03ac04785330129030e28e85210185009610d9505045600940b0422f89f212a2116c4f90aad059627c8164801f145c007422b8a32003a10dc41d001d0866210800e841b108c00742038a96003a0aec15d001d07fe252800e83f3129c00741178622045a0fbc59527f107d620494da80a3482402841ed875a14a20f3c92b095907762cf86f083ab1a948ff41d18b3e080a0e7d4b117e50736353919a838b268c260403f8c5619fc01f41c3838a00840e141c5818a14bc05d41c380ce14b405d41b18c4206c20e0c4d9281d056e0ad800e8007000c0e141bd80062ba2079c00301e505b6001816c8377000c2c540b3800602ca076c00301d906960018f0e8183000c060419f800608e20ccc0030469065e0018aee831b000ca8d418b8006262a0bec00329d505e60018d2882d7000c6e741678006282a0a4c00322d504a60018868823f000c2ea410f80064ada085c003283d041e0018c8c81ef000c48b40eb80064e4a074c0032011038e0018934819b000c49f40cb80062ad2064c0031459031e00189ac818b000c52f40c38006295205dc003132502960018ade8137000c57940998006298a04ac0031571023e0018ae28117000c548408180062792034c003140d019e0018a8c80c3043497c405f85d20cca02cc00313a9011e1d5837c805f0c0c19d402d8a2a003a006ca4b001d002624f800e800700bc016804711ae07b40fb81eb0006003492993a2800700bc016804711ae07b40f582cf0eba201c5fb802f005a011c46b81ed03ee000c0048a3d21ba494c545400d805e011c01688d703da07ac0018009001a497404a8058801b00342fd805980060024016802f008e) (ReplayFast.packedGroup 6 0x78a02fc07900c216c483f8023076a00842e88e072212361445781e5011e43fc04a8fa91f3a33e421b805e80fb008c05f806080bf017c011407980ce008a030c02300c2019e010800e80c3026c351823f037a008c052870900bf0084062405d8136029406581c302da46f40344051963e031a011c05f0046001402880a50032019c03c86a310261ed4065810f1e2d008e0348067004602ec35380791871008e0288023037a01a400c807903e64e5a011c079004601a4028801911ae1a9c03e405180ba019c0b881c300a1008e043824d00ce03142958079001e026c351802301220184034402380f2008a043c067018a14ac03c800f00ff026c351807d963e016202ec07f049a01740e18079021e4be4944806901d2007407d819f01660ab403e853880ff03f402e810f0176019c0e1807900fe117c043808b14cd01fe02e810f00ce070c03c817e80bb0014033805d01ee01fc064921100b101fe064805d01ee01a403c8255018a14ac97c810300fd017603486a700f2019c02e81450192003c46b80590d4e06a202ec0190a3e017203fc6a7039a256489240798196019c356935680bf017c04d406f8436431202fc0cb00ce054402e81a726ae019a007c05f0aba003c00c806700a34d5c065400f819601bc083805100de070c00792f880df031402f852700de0c642718051001e4be49cb810300f20ed40f981bc80f307540f2406f80be157402886a7001e03140d291ed0dea07ac3d9806f00ce032c5338829244e06f41ca854880df01bc02f855d00a2069400786a720aa040c06480eb00f214c40e0407980de017c2ae8051034a003c35382ef101a42fc0ef814d02520bd2037c05f0aba01440d2800f0d4e4154081880d2096032c83180bb0112042c0ea84d914ce07c4261405f818a029402e852100a21a9c007901100be4eb402c405f814a1b8c06980a500ba03142908051001e041c97c405180a201a4062805f000a01bc15f8059017607bc131807f26a62d92037c2ad069e0522028c0690626235421e806305ca06ec000400f81c605e40be859500de003c03480510f3e057c164820d0489003e0be806305de003c16887550ef2032403c81ad02520d1a03cc00f05a21d6c3ea80c9018a01bc02e80a50d5a028403380cb09c606dc6a880a7086a0bb4733400f8206003c0bc817d01c6029c01c406f80f205f4037875b0f6a02a4033831b01f64fcc052407980de1d6c3da87310ea602a40338499018a05f40bc818d0d5a02ec08782f9096a01a4074843b09da03ec059406f8152019c0be817900f21b8c06980bb00de0cf40344079814a01e4054c0c502f205f405780a900d2053c05d810b01f6029405a82cf03d6029c2a440b5819614cc2ca80e30d5a1d4c3ad904b0faa08d4206842b0c2e15a412084d9038902a62ca879f062601bc20680a9016308dc3a940af819612740bc859502fa1ab405880af0f3e133c03740b182fa0c6c4d880fb0192462c05240af80d2032c24e8179017608140bc82cf03d6247a053c3b502f102869b080ca813f4c240eb94d88047070c0879054803b007401140998436111a04bc1c3017603240d580a481272e1c8a240818102069497c408d80b20314297817d01164d4413181bf0291022e35186a500ba026a03fc07f057e0524045408982fa031402c81a5011203f415f814903de4e5c03480050176027c03f808b964a098a044c05903de06940be80c5011201a400280bb275a1d643ae874d1aea0ab41a7935b0135022602c81ef034a05f49cb40799a06019a01fc06901da032c096833905d64322011c0c901364cf405d400f821a019a002c03f02e2008c0a6801100ce003c0028091013602949d692d5236900fe064809105ee001404d4011802207bc048401181220044010818c802300840088171012611740074011801e0084008802f8a420312008c503000a1bb400786a50022040c9a840118a06003c017801d000a0dc418a93b900223a6c0ac859500f1004600883c125fa13242dd857d288500be0b4808d037a0244017800f01121b94047861d0046053420a802100cd00be04881bd0c3a4eb49cd803f0eb61ed481f875d012e02340498091003a06f430e80cb013222e435790350d460334017808a812f0234052403f807e065a049c093003101ee03d822a812700740618619005d02360b8816880f300ac124924f0c2e011e23984b2806b41fc023402f862a057400492c5062a057401a810124ee3a6a007c15d001d008e00e83150202003c01780ad00f206447d188f300460c240bd80e5000a0dc487f808f0d02023408884f714ce3dca046c5e10056061c1c28174804700141b8802280f300141b88315009e023403c8101001e0d6c1b383090b521964308862d08f2083c04794f2811b02b400e83150832107c233846f11e60d6c184854f0cb6501485292c5041100be002801d00f20c540078371216a064c7d1802f0882024c04680d1045a12cc0138097061205ec04790c713bd027673a80010296172c90e8de4812f0c5400e800506e201e485a81931f4600bc220809301a2003c11680d5093605ec047934513bd024e18a81010142027408b82cb072500be002800f21fe001400e807902ae0c541b890b503223e8c0c98101001e00bc06b80d501a2024c0bd80970cae364c07a90c50c2208bc1c2838b02e6)))) (q (q (ReplayFast.packedGroup 6 0xde00180570076136401b89788017000c351803b000e0fec028812d229600fc02b8119192a002c0238075087610dc61c8d0f024e25e203ac0030b5a015c01f89630f1e2902023c0030b5a011a028c0030b5a00fc540805712de381453640078006001c02b85ad00a1018e00185ad00ae00fc4c4878f1541017e00185ad00ae00fc4ca878f156d011e02b80030076001c34b934b008d015600187b70eba0b4c38f87af0ebe00ec26c8127028e015202ec0030076136426b400780ae00fc64a80770006015c01f811900ea358401d85ad00be018c09084d51ad24fec8b68d27079e0ffc1fa9189000e01742228d3480ef015c01f8119025a341a03ac003007601dc02b803f02320fa41f38bd31ad608a41108d5324ea000202fc05f021a000c03a85ad00f2181441f931d0ca2500455089bd023a290203cc003263a015c01f811903fa1e1469a407790a6000a01bc1b3006d018e0018063007e312c02b803b10a61e0c1ff8119192a52240fe8bd3129a000203ac05712f101a63378671155d019e29b8ada80c31814001405f807e29b202ec003257220fa02cc003189618e425982c10862041414740579a2e000a029c4b304750146001803b0d2e011e001817b01064d3c98e8d0906be00fc08c804700a2014c4fb81b31a49014e02881e7007e04645fe805300ae2f7411482251799015e93781fd170e075c46184fe80a72ff47418d5b17a235546a6822705e234cc68c8b8702c1011e0238051807e3252023c03f003200fc08c82d10ea61d7c023896700aa081c5fe404780060b443ad87b50ea61d7c01f811900761a4c26c88fd0962125424b894917fa081c03a80bd05ba18dc194897c807f000c279803a8073071c4a98c1e8057000c2fa8c4b005600e402880350bf200fc00c80570ca21a7c02985bd072a0ee41fa8047204e0894113918f1885015e0018c4b0b6e16d40f58395008d014e9378188808f014c506804714d9014e27492a8806f04346c5803680a3000c2fa8039003200ac625802f007e07cc0288a13156e06dc02b4051808e28349f18a2e808f2b2c1198a8e807f2a145548a25057a2baa01cc003005617d401c803509e6400201cc0030bea312c2fc8f0315d62aa41198a24806b000c6258af1145208cc557402f800619f4800859320860f6c2f7829125c900ae0018a1d0bea312c5708aa1064e049c0d78225122100967ae8023828239a2010cbeb18a6052c00ec4d1155d006e6278eaf04463c8a008c3892059003e001803b067227c473c8aa0801317e44ed4005800600ec0e389530035000e01180050012000c07186fa8007003c0018023001200ac35c8286801f000c004802b0d7200d2004c025004200240078059017607bc046400f801200840078023003a000c002805901361a8c1da81e50206062c04b40098046001448f8023000a007400483b503c90026011801d0012004403b807a8023008400780230022059c0f5800302060074004800502fa0b8c0a482bf076a4ef49f78f2501023e2479584330121007600e802102f90076010802f0042032c007801d0a7e026a00ec49d0d4a20347de800f01fe007493d809a803b10345418005800a000c03c801d007d00d600e811e80430084011402b80f2026a012c0030191001607e80038046019c00281310006166c01c8167004600d40048005037e016401581c3004a07bc04840398046289c00240358056032c002809b0a7e0662015c02303ea0016011802100064da40bc802b018600140b380468057008c010808900a20c640118009025a34ac0018053020608e426393d107ea0e9401a8219007200ac2ce90b5133900e60ad800d1a7200e2029c023004206940118003000a00849b4817902ce4152028c02300420014001936902f2017201cd067191d00d64058086800b008c010803500060dc446c86210b361e7c011800527ca070c04d80cb014a03140d88591041a05e40af8eda806b00d40be8038806b00d43288653000a00e40118311000605ac439914500a607ea01cc005038601fa01ac0050386000c01180e3013601643518b1f275a05f40b58753228a0eec049803504a600e2023c253101900e6004816303c9000e001802300c201e41da81f722d1000e0308003004601e409183b527b60c5c023803924124f4c48f81eb2852040c0288edb03da083420680b105a9014601183b527b648249e984c109b2040c48f81eb0c4200840cb8677022203c4394860d05aa08ac052808f01e500e6030800300460ed490480390006048c011806100f216546398e0700a2023c48f85d1221608c40f5920911b6017c0888edb03ba42d46cc814d259601a202fc10301810146011891f03d60ed49ed920927a6079410684c102063b6c26c811101e2077c16a8531014a1d6c91880ba808f02fc0114003804601841da802100f2065c03e80030c42165448f85d103ee381c820907f170e44240ec8d85008a22bc0f284b3016e491c002901505d2431c04e400380f2000c030802300f2017c48f907f03d643cc1da802100a207ec884917503b611cc02382af03ca059c08181a5012305f49a840518046008403c90f300c2247ca308b8720fe16540be83b51b0a01140f286a50186011c228946d218e0dec028405f8046018402f891f2216174202fc07d0046018402f891e8117128426040878012) (q (ReplayFast.packedGroup 6 0x3e0318061007a0004033802500d2006400795490051003e03183f707fa113c031920b006201a400c83fd002e0fdc1f58005007a0004016800f006e48fc00b80a9008243fc04c40418152020c01c8025030a02f42b082171e5d00de01c80670152040c6d780c5202a02f42b385611ce1003e03380250152536413b80650626111c328840d006e093c239806f285e05940074037a9b20412016c041006201a400c806307fa0fdc0028067004a02a43a78695009219543288091009e4074223840d0c26003e3108103005a00dc007404f84da013a024c06529b2111c038807b0c1e012203dc0f9024900c6002865300ca1acc018406980c60fdc00280c3007a130426486530cae196c25081e90285018e002803d1e0d0016022919100ce001404b805b07be028401c806d0caa00f40549455025a43cc05393fb0ab60b0407484e3155d016e036865100ce10047c78e0b03b2185a002c04500c208040ec80050d665582002c045000a3fea02ac20b0169014e7a78f4919c23d1c7f58de0800b0fdc03286530982018493883fd07d6093405480ad01a2036486380a30b121564002403d80a63a0c02a805b011e032c032803d29b1016e1088da31691015606a909e80a73a0c380808f019601943598625013d00a6351909100aa0202012c0250152019c93a800104162bc2012c06701522bc40548053016e00a403680a10ca2009407a85b51d8a008c2068450804b00a404b86b3004a10f40c440298312014c15280b700b602a47918f2d04220784014821500c200948bd83d7025a450405d405b80a6084415380a9169203b2029c213031100ee00081530296172c9034025815207f4158803a804702a4012802308720d547b490a101ba038409540238152019c011802500a6005c067845500c6016c034810327ae3daa034cf7b1ed21824306824e80b702a403380690002016c8338f7b1ed21834a478f111ea2074c6a28e370d2a53ca034c0a900d2419c1538f7a80d3019c1094063815200e40338023004a014c03180690002084c83382a51ea101a62e58aaf09c62b6a031c0670152018c03d832715e1018e00b806300d2172c000806701de084a034c0a91ce24f5c735406380ce02a401c856715c22a840318adb00d2132c1a185c718f1014e79493d71e5d00960338023007213345578025002e1584550402580ce02a41aa946d0426000416085cb07fa054a011c03900a6005c1aa80251eb6428406e80e10046314a012c067081a0d54054946d004a4134036402587fa314c06f802480a700e405480530ace158404e8e6880a73c9c06780a915c22a84031890f0566014c73480a508ae150c0428480814b02a404ecf5f014a1562029cf2700c60acc48780cf015206b408a809d00a63d7a04ec45704e6444203fc4cd01e500e601c806780f20272026d26124de316201cc0a900723dcc9fd906700fe040c0268e070c2a085493093ed008a2d6a026c0a927ad00e60548039155e019c5784039809a3dd401c80a91bf643cc058926123124fb201cc53101d623b401c91e5240500e60268f7500c202a410a8039020b0194328861280731acc10a80390fca469c04f40eb8fc20622026c04d01d63ddc2e085c31eba233400040eb8152368c00893b6809b02dc06a8213009a3cb201ac03515b503a618f86b301d603a418382150581040e8338ece82033d8c35d8f4881ff024c2c040fd8ee6018a05ec083017a0c94550408b8d661bf2015c3d71d8a022a003c007005500d600380348013001c00440fb800e4562025c0070095000e26b800281ef1e0c00140f58816000a079c007189103be003941881db001c8e740eb8212000a074c007069103960038e5e81c7001c64840df800e504206bc007224503560038bf8819b001c5e340cb9f72000a064c00726f5031ea448002818b001c0bb40c3800e52ba060c007134102fe0039506817b001c4ec40bb800e27c205cc007128d02d600389dc8167001c4cf40b1800e377a057cef3000502a67f98002814f001ca2740a5800e45fa050c6a1000502768008002813713d400140979fea000a04ac6e10005024e373800281231a3c001408f8cfa000a046c67b000502262798002810f001c5064083800e0ce2040c007144901fe00382c480fb001c0e5407b800e28a203cc603000501de00382be80eb1a6c001406d8d3e000a032c69d0005018e0038a1c80bf001c515405d800e512a02bc0072812000a02ac6a30341014e003842480a3001c509404780061b9c2c48c350b01005e00b805118ad005e02b8e6d002e3db409b813d00aa37a200bc003008e015c1fa84f307fe312c00b812f1aca010c71c930d02323fec07880ad091a4fec029800c802f000c00384f3008e452c02b8e6d211a1a546b2818f002e06dc4a740578006001c87787711aca37a40998f6d09ea384a028c00700ae39b4023941922460144795405780ca04ec98a8055a11a3592028c0652722088c93f8eb4808f000c27a8f6d008e35948468de9026e04e462b90ef1cd9011e09e813f026639b462b87711bd100fe00382e28077001c8e7806c8073001c0fe82b1239e0afc7554037a64a433c93d400b800e325401c40078006001c01f85ad0032015c01d84d9192a01449b384b700aa25e2003c00700ca015c01f805100c6002c02f8c95006e125c78b805d0f5d) (ReplayFast.packedGroup 5 0x2400280890032004c55793571515004e006800b0cee082c0c4905d24ea49bc039832113e636ca008c53700a2003e557800184160c9c0078000801b002c004914b001a032400880d300ed004600283ff0022004c10880451e0d004600280091ff60ffc1f480ab015a015c1098639058200d2006c00507f6005c8a583f50016002402190ef01120ffc1f48ffb1c723e949868057015602b49fd80e701e20034108913700b1002e00280890015003e8f2927524de006a005c00b0013026c002c0050012028403081fd001e0ff41f1801500ce0724026801f1d6204b42688db2801302a400780050072002403083e303fa007c0e48eb1099a10e475c40098072003c054801d00120f142668011000210e400a8067000a06e40258f2e8023007401c8009099a134403380a9042604b48338dec801301b432a80970d66019c0028025015200440258021042608448f287e11b46440c83391b702023e140048f60804300440008021043e3d82010c015001e0f94262401180da194400a80670152004200ec06d0ca20054033800501522abc0798f31003a00467938e0b0022184200ec01500ce17142e080011b463cca00ac00500ed003e0338005004a01dc00780a100c207f400a801d03e63a94025939b008e030200fc00503fa01dc3c280f31d49005604985310b01003e00b8015000a01dc007806101ea008c2068dcc801f0054007800503fa01dc01280a9003a07cc75c8ea520ce040c0258213299100760718f430101005600280770fc200541eb907f1e0e0fac43e401588ee11d405480bf1c16001400a80611b99005601c8005004a07f40c280b3160e0c9c2b08f50801f00140fe803900ee15845838eb100fe3a92002c12d000a019c01e80a9001e02fc744805d0002498400f83d700760084557821d2281003e00280670152003c00a80cd1461005600780a900ce02c4002803d014202bc0308c87102a21f2007c00500ce003c00e802b07ae009c00a811b190d007e262887d00c23fba00ec00f000a02b400e807d1461007623a846901fd003e01e8067245e0072002c067007a02a400280d50162036c02e8eb32296003c00f801d22f61954164806500da039403090ec803f452c00280db01aa019c76283eb07ca025c02d80e4803b000405480551bc2213c7a4801d1e9d003e8a5800501b60354054805d00ce02c401e8001211a1a543b890c7031e05bc013801f01720f5c4278990800b003c049855d00c60ff400b83f707d6001412680a922963e9c13c85890b020364019802d00521dc40294029802e00f40008025047a323c7cf843108fa00a43d1402d817e3972014c32b00d5))) (q (ReplayFast.packedGroup 3 0x3406b80071f0100360db80071ce603bc006400fa296022c064400d98ba1314798822324fe3aea001c0010012001c03c8f5700a100060048005001a0224008800f000201448fe808680030024006800f00022abc119801280030024006800f0002000a007c005011200640074011801200140448019001a0044007ca81002a005c2d2800e802f4d5c0284015802e2a9400a8aae802f001404485a480230034008800380120014044801900260144043800509b2000a00ac0c70311000e33c8497024e49f46c587af0ec2000c170820b00bd004e0db8009000a022400c84d90026023404a80f71e760b644d48a848027) (q (ReplayFast.packedGroup 1 0x1acc003800d098a31ac06b8271249500363598e83013e0a6484280fa800f01dc0fe8b0701fa3a92001c009001600140448001011e01e403a800f0006) (ReplayFast.packedGroup 0 0x7e04b40048005001600040478003011201e40178075001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35077 : (runProg 6 (evenMask 217) (s35077,get4 s35077 0) p35077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h26 h27 h28 h30 h56 h64 h76 h79 h84 h90 h91 h100 h107 h110 h117 h118 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5576,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1865 100),Z6773,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u100 Z2695 100),Z7278,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z268,(R (R Z4411 u56 56) u120 120),Z268,Z268⟩,⟨Z1129,(R (R Z5771 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2055 u36 36) u56 56),Z6884,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7470,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z436,Z4646,Z436,Z436⟩,⟨Z1485,Z5970,Z1485,Z1485⟩,⟨Z2316,Z7040,Z2316,Z2316⟩,⟨Z3341,Z7619,Z3341,Z3341⟩⟩,⟨⟨Z683,Z5030,Z683,Z683⟩,⟨(R u65 Z1689 65),Z6498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u110 110),Z7159,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3619,Z7776,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),Z5637,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u117 Z1911 117),Z6800,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2825,Z7326,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z4466,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6900,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3123,Z7499,Z3123,Z3123⟩⟩,⟨⟨Z493,(R (R Z4683 u56 56) u120 120),Z493,Z493⟩,⟨(R u27 Z1554 27),Z6046,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u62 Z2356 62),Z7068,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3441,Z7677,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5244 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1738 u36 36),Z6578,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7193,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3675,Z7833,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4090,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z6825,Z1954,Z1954⟩,⟨(R u57 Z2942 57),Z7398,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4559,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5821,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2183 u110 110),Z6929,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3234 u64 64),Z7535,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z4927,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1606,Z6190,Z1606,Z1606⟩,⟨Z2415,Z7096,Z2415,Z2415⟩,⟨Z3517,Z7721,Z3517,Z3517⟩⟩,⟨⟨Z804,(R (R Z5289 u56 56) u120 120),Z804,Z804⟩,⟨Z1758,Z6725,Z1758,Z1758⟩,⟨Z2619,Z7221,Z2619,Z2619⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4224,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5751 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),Z6850,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7440,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4598 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R Z5851 u56 56) u120 120),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2248,(R Z6992 u28 28),Z2248,Z2248⟩,⟨(R u126 Z3291 126),(R Z7590 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z646 u79 79),Z5006,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1646,Z6354,Z1646,Z1646⟩,⟨Z2459,(R Z7130 u28 28),Z2459,Z2459⟩,⟨Z3574,(R Z7752 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z851 65),Z5536,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1849 100),Z6749,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2651,(R Z7248 u28 28),Z2651,Z2651⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 (R u20 Z919 20) 27),(R (R Z5585 u56 56) u120 120),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u100 Z1869 100),Z6782,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u117 Z2757 117),Z7282,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z272,Z4419,Z272,Z272⟩,⟨(R u7 Z1139 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z6888,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7477,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4651,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1496 u125 125),Z5986,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2321,Z7044,Z2321,Z2321⟩,⟨Z3376,Z7627,Z3376,Z3376⟩⟩,⟨⟨Z690,(R (R Z5039 u56 56) u120 120),Z690,Z690⟩,⟨(R u65 Z1698 65),Z6514,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u110 110),Z7163,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3635,Z7781,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z989 20),(R (R Z5644 u56 56) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1925,Z6806,Z1925,Z1925⟩,⟨(R Z2851 u53 53),Z7336,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4518 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),Z6905,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3181 62),Z7516,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z4699 u56 56) u120 120),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u27 Z1566 27),Z6086,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u62 Z2364 62),Z7073,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,(R Z7691 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),Z5262,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z6654,Z1743,Z1743⟩,⟨(R Z2581 u58 58),Z7199,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3692,Z7847,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R (R Z5729 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),Z6835,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2949 121),Z7408,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4566,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R Z5829 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),(R Z6936 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3245,Z7559,Z3245,Z3245⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4970 u107 107),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6211,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2427,Z7104,Z2427,Z2427⟩,⟨Z3524,(R Z7734 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z808 u79 79),Z5297,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1787 u36 36),Z6732,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2629,Z7225,Z2629,Z2629⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4244 u56 56) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1107,(R Z5755 u107 107),Z1107,Z1107⟩,⟨(R u71 Z2010 71),Z6863,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z7446 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5860 u56 56) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2255 12),(R Z6999 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3303 126),(R Z7594 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨Z1652,(R Z6363 u28 28),Z1652,Z1652⟩,⟨(R Z2475 u64 64),(R Z7134 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3591,(R Z7756 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z859,Z5546,Z859,Z859⟩,⟨(R u100 Z1853 100),Z6753,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2660,(R Z7252 u28 28),Z2660,Z2660⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5619 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1894 u53 53),Z6787,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7288,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z290,Z4431,Z290,Z290⟩,⟨(R u7 Z1146 7),Z5788,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),Z6892,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3106,Z7484,Z3106,Z3106⟩⟩,⟨⟨Z473,(R (R Z4662 u56 56) u120 120),Z473,Z473⟩,⟨(R u126 Z1530 126),Z6002,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,Z7049,Z2339,Z2339⟩,⟨Z3384,(R Z7649 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5048 u56 56) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1704 65),Z6530,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z7169,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,Z7788,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5652,Z1023,Z1023⟩,⟨Z1931,Z6811,Z1931,Z1931⟩,⟨(R u117 Z2865 117),Z7347,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4532,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R Z5809 u107 107),Z1184,Z1184⟩,⟨(R Z2159 u58 58),Z6911,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3200 126),(R Z7524 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4722 u56 56) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1583,Z6110,Z1583,Z1583⟩,⟨Z2401,Z7082,Z2401,Z2401⟩,⟨Z3456,(R Z7695 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z770 12),(R Z5268 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1750 100),Z6694,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2590,Z7204,Z2590,Z2590⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4111 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5733,Z1079,Z1079⟩,⟨Z1977,(R Z6840 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7417,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4580 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5837,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6957,Z2198,Z2198⟩,⟨Z3255,(R Z7578 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z620,(R Z4982 u107 107),Z620,Z620⟩,⟨Z1637,Z6294,Z1637,Z1637⟩,⟨Z2441,Z7112,Z2441,Z2441⟩,⟨Z3550,(R Z7738 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z5302,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1792 100),Z6737,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2639,(R Z7238 u28 28),Z2639,Z2639⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4383,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5760 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6870,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),(R Z7450 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4619 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5867 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2280,Z7023,Z2280,Z2280⟩,⟨Z3318,Z7599,Z3318,Z3318⟩⟩,⟨⟨Z663,Z5019,Z663,Z663⟩,⟨Z1656,Z6386,Z1656,Z1656⟩,⟨Z2485,Z7141,Z2485,Z2485⟩,⟨Z3608,(R Z7761 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1857 100),Z6758,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2664,(R Z7256 u28 28),Z2664,Z2664⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),Z5632,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1900 117),Z6793,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7301,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4458 u56 56) u120 120),Z294,Z294⟩,⟨(R u71 Z1161 71),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6896,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3118,Z7494,Z3118,Z3118⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4671,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),Z6018,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7057,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3390,Z7667,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z5224,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6554 u28 28),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7184,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,Z7804,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u53 53),(R (R Z5714 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1939,Z6815,Z1939,Z1939⟩,⟨(R Z2876 u120 120),Z7364,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4554 u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1210,(R Z5816 u107 107),Z1210,Z1210⟩,⟨Z2164,(R Z6922 u28 28),Z2164,Z2164⟩,⟨Z3211,(R Z7528 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4727 u56 56) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z6130 u28 28),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2408,Z7088,Z2408,Z2408⟩,⟨Z3472,Z7712,Z3472,Z3472⟩⟩,⟨⟨Z782,(R Z5279 u107 107),Z782,Z782⟩,⟨(R u100 Z1754 100),Z6717,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2610,Z7216,Z2610,Z2610⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4119,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5740 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z6844 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z7436,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4590 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u27 Z1361 27),Z5842,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2242,(R Z6972 u28 28),Z2242,Z2242⟩,⟨(R Z3259 u125 125),Z7584,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z631,Z5002,Z631,Z631⟩,⟨Z1641,Z6334,Z1641,Z1641⟩,⟨(R (R Z2452 u79 79) u107 107),Z7124,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3568,(R Z7743 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),Z5514,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1845 100),Z6744,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2645,Z7243,Z2645,Z2645⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),Z5766,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z6876,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7456,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4630,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u25 25) u30 30),Z5954,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2295,Z7035,Z2295,Z2295⟩,⟨Z3328,Z7606,Z3328,Z3328⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),(R Z6410 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,Z7154,Z2490,Z2490⟩,⟨Z3615,(R Z7766 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z909,Z5570,Z909,Z909⟩,⟨(R u100 Z1861 100),Z6762,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u20 Z2670 20),Z7262,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R Z5578 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1866 100),Z6775,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2700 100),Z7279,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z269,(R (R Z4412 u56 56) u120 120),Z269,Z269⟩,⟨(R u7 Z1132 7),Z5772,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6885,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3071,Z7474,Z3071,Z3071⟩⟩,⟨⟨Z440,Z4647,Z440,Z440⟩,⟨Z1487,Z5974,Z1487,Z1487⟩,⟨Z2318,Z7041,Z2318,Z2318⟩,⟨Z3372,Z7620,Z3372,Z3372⟩⟩,⟨⟨Z684,(R (R Z5033 u56 56) u120 120),Z684,Z684⟩,⟨(R u65 Z1692 65),Z6502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2502 u110 110),Z7160,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3620,Z7778,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),Z5638,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u117 Z1914 117),Z6801,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7332,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4467,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5800 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6901,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7506,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R (R Z4684 u56 56) u120 120),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨Z1557,Z6058,Z1557,Z1557⟩,⟨(R u62 Z2358 62),Z7069,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3443,(R Z7688 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z5258,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1739 100),Z6622,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2560,Z7195,Z2560,Z2560⟩,⟨Z3689,Z7838,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4091,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1058 117),(R Z5723 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z6829 u28 28),Z1957,Z1957⟩,⟨(R u57 Z2943 57),Z7400,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4560,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),(R (R Z5825 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2185 u110 110),Z6930,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3235 u64 64),Z7548,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4931,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨Z1614,(R Z6194 u28 28),Z1614,Z1614⟩,⟨Z2420,(R Z7097 u28 28),Z2420,Z2420⟩,⟨Z3519,Z7725,Z3519,Z3519⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5292,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1763,Z6726,Z1763,Z1763⟩,⟨Z2620,Z7222,Z2620,Z2620⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4227,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),Z5752,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),Z6852,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7442,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4602 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5852,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2249 12),(R Z6993 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3293 126),(R Z7591 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z5009 u56 56) u120 120),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1649,Z6358,Z1649,Z1649⟩,⟨Z2461,(R Z7131 u28 28),Z2461,Z2461⟩,⟨Z3575,(R Z7753 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5539 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1850 100),Z6750,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2656,(R Z7249 u28 28),Z2656,Z2656⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 (R u20 Z926 20) 27),Z5586,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u100 Z1870 100),(R Z6783 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u117 Z2758 117),Z7283,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z287,Z4425,Z287,Z287⟩,⟨(R u7 Z1141 7),Z5782,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),Z6889,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7478,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4652,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R Z1497 u125 125),(R Z5990 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z7046,Z2332,Z2332⟩,⟨Z3378,Z7637,Z3378,Z3378⟩⟩,⟨⟨Z692,Z5040,Z692,Z692⟩,⟨(R u65 Z1700 65),Z6518,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z7165,Z2507,Z2507⟩,⟨Z3641,Z7782,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5646,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1927,Z6807,Z1927,Z1927⟩,⟨(R u117 Z2862 117),Z7337,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4524,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,(R Z5805 u107 107),Z1177,Z1177⟩,⟨Z2136,Z6906,Z2136,Z2136⟩,⟨(R u62 Z3182 62),Z7518,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4700 u56 56) u120 120),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u27 Z1572 27),Z6094,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u62 Z2365 62),Z7076,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R Z7692 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5265 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z6674,Z1744,Z1744⟩,⟨(R Z2582 u58 58),Z7200,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3694,Z7849,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,Z5730,Z1070,Z1070⟩,⟨(R (R Z1974 u110 110) u118 118),Z6836,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2951 121),Z7409,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4568,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5831,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,Z6940,Z2191,Z2191⟩,⟨Z3246,Z7561,Z3246,Z3246⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4973,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1633,Z6218,Z1633,Z1633⟩,⟨Z2429,Z7105,Z2429,Z2429⟩,⟨Z3525,(R Z7735 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5298,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1788 u36 36),Z6733,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2632,Z7227,Z2632,Z2632⟩,Z3756⟩⟩,⟨⟨⟨Z194,Z4371,Z194,Z194⟩,⟨Z1108,(R Z5756 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),(R Z7447 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5861 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2258 12),Z7003,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3306 126),(R Z7595 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,Z5015,Z653,Z653⟩,⟨Z1653,Z6370,Z1653,Z1653⟩,⟨(R Z2477 u64 64),(R Z7135 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3593,(R Z7758 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z864,(R (R Z5548 u56 56) u120 120),Z864,Z864⟩,⟨(R u100 Z1854 100),(R Z6754 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2661,(R Z7253 u28 28),Z2661,Z2661⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1895 u53 53),Z6789,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7290,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z291,(R Z4434 u107 107),Z291,Z291⟩,⟨(R u7 Z1148 7),(R Z5789 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),Z6893,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3107,Z7486,Z3107,Z3107⟩⟩,⟨⟨Z484,(R (R Z4663 u56 56) u120 120),Z484,Z484⟩,⟨(R u126 Z1535 126),Z6006,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7050,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3385,(R Z7650 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5054 u56 56) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1706,(R Z6538 u28 28),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z7170,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7791,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5709,Z1044,Z1044⟩,⟨Z1935,Z6812,Z1935,Z1935⟩,⟨(R u117 Z2866 117),(R Z7356 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4543 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1187 20),(R Z5810 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2160 u58 58),Z6912,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3203 126),(R Z7525 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4723 u56 56) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1588,Z6114,Z1588,Z1588⟩,⟨Z2402,Z7084,Z2402,Z2402⟩,⟨Z3458,(R Z7696 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z771 12),Z5271,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1751 100),Z6698,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2602,(R Z7205 u28 28),Z2602,Z2602⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4112 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5735 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z6841 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7419,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4582,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5838,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2204,(R Z6961 u28 28),Z2204,Z2204⟩,⟨Z3256,Z7581,Z3256,Z3256⟩⟩,⟨⟨Z621,Z4985,Z621,Z621⟩,⟨Z1638,Z6306,Z1638,Z1638⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z7118 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3563,(R Z7739 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5304 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1794 100),(R Z6738 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2642,Z7240,Z2642,Z2642⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4384,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,Z5761,Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6871,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7451 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4620 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u25 25) u30 30),(R (R Z5872 u56 56) u120 120),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u100 Z2282 100),Z7024,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3319,Z7601,Z3319,Z3319⟩⟩,⟨⟨(R Z675 u30 30),(R Z5021 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1657,Z6394,Z1657,Z1657⟩,⟨Z2487,Z7146,Z2487,Z2487⟩,⟨Z3610,(R Z7763 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5558 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u100 Z1858 100),Z6759,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2665,Z7258,Z2665,Z2665⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z974 20),Z5633,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u117 Z1903 117),Z6795,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2789 62),Z7314,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z295,(R (R Z4459 u56 56) u120 120),Z295,Z295⟩,⟨(R u71 Z1163 71),(R Z5794 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z6897,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3119,Z7495,Z3119,Z3119⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4672,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),Z6022,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),(R Z7058 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,Z7673,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),Z5229,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),(R Z6558 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7188,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3663,Z7806,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z5715,Z1051,Z1051⟩,⟨Z1943,Z6816,Z1943,Z1943⟩,⟨(R u57 Z2938 57),Z7377,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,(R Z4555 u107 107),Z334,Z334⟩,⟨Z1222,Z5817,Z1222,Z1222⟩,⟨Z2166,Z6923,Z2166,Z2166⟩,⟨Z3231,(R Z7529 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4728 u56 56) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1603 u79 79),Z6162,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2409,Z7089,Z2409,Z2409⟩,⟨Z3509,Z7715,Z3509,Z3509⟩⟩,⟨⟨Z798,(R Z5280 u107 107),Z798,Z798⟩,⟨Z1755,Z6718,Z1755,Z1755⟩,⟨(R Z2611 u118 118),(R Z7217 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4120,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,Z5742,Z1092,Z1092⟩,⟨(R u7 Z1990 7),(R Z6845 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7437,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4592 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R Z5844 u56 56) u120 120),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨Z2243,Z6976,Z2243,Z2243⟩,⟨(R Z3260 u125 125),Z7586,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z632,(R Z5003 u107 107),Z632,Z632⟩,⟨Z1642,Z6338,Z1642,Z1642⟩,⟨(R (R Z2453 u79 79) u107 107),Z7126,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3569,(R Z7748 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),Z5515,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1846 100),Z6745,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2646,Z7244,Z2646,Z2646⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4391,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u118 118),Z5767,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z6878,Z2030,Z2030⟩,⟨(R u121 Z3045 121),Z7457,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4639 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,Z5958,Z1475,Z1475⟩,⟨Z2299,Z7037,Z2299,Z2299⟩,⟨Z3333,Z7612,Z3333,Z3333⟩⟩,⟨⟨Z679,(R Z5027 u107 107),Z679,Z679⟩,⟨(R u1 Z1666 1),Z6450,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,Z7155,Z2498,Z2498⟩,⟨Z3616,(R Z7767 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5571,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1862 100),Z6763,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u20 Z2675 20),Z7266,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5580,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1867 100),Z6779,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2706 100),Z7280,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z270,Z4414,Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),Z6886,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3079,Z7475,Z3079,Z3079⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4648,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1490,Z5978,Z1490,Z1490⟩,⟨Z2319,Z7042,Z2319,Z2319⟩,⟨Z3373,Z7623,Z3373,Z3373⟩⟩,⟨⟨Z686,Z5034,Z686,Z686⟩,⟨(R u65 Z1694 65),Z6506,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u110 110),Z7161,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3632,Z7779,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z983 20),(R (R Z5640 u56 56) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1919,Z6802,Z1919,Z1919⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7333 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4514,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5801 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6903,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z500 12),Z4690,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u27 Z1559 27),Z6059,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u62 Z2360 62),Z7071,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z7689 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),Z5260,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1740 100),Z6638,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2567,Z7196,Z2567,Z2567⟩,⟨Z3690,Z7844,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1062 117),Z5725,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z6832,Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z7405,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4562,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5826,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2186,Z6931,Z2186,Z2186⟩,⟨Z3242,Z7552,Z3242,Z3242⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4934 u56 56) u120 120),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6195 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z7101,Z2423,Z2423⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5293,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1765,Z6729,Z1765,Z1765⟩,⟨Z2623,Z7223,Z2623,Z2623⟩,Z3741⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨Z1103,(R Z5753 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6857,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7444 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z386,(R Z4604 u107 107),Z386,Z386⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5854 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2252 12),(R Z6995 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3294 126),(R Z7592 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z649 u79 79),Z5010,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1650,Z6359,Z1650,Z1650⟩,⟨Z2463,(R Z7132 u28 28),Z2463,Z2463⟩,⟨Z3579,(R Z7754 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z854 65),Z5540,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1851 100),Z6751,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2657,(R Z7250 u28 28),Z2657,Z2657⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5614 u56 56) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1871,Z6784,Z1871,Z1871⟩,⟨(R u117 Z2761 117),Z7285,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z288,Z4427,Z288,Z288⟩,⟨(R u7 Z1143 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2069 100),Z6890,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7481,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4654,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R Z1498 u125 125),Z5994,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z7047,Z2334,Z2334⟩,⟨Z3380,(R Z7646 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z695,(R (R Z5044 u56 56) u120 120),Z695,Z695⟩,⟨(R u65 Z1701 65),Z6522,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z7167,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7783,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z4067,Z35,Z35⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5650 u56 56) u120 120),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1928,(R Z6808 u28 28),Z1928,Z1928⟩,⟨(R u117 Z2863 117),Z7342,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4527,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5806 u107 107),Z1182,Z1182⟩,⟨Z2151,(R Z6907 u28 28),Z2151,Z2151⟩,⟨(R u62 Z3191 62),Z7520,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),Z4702,(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨Z1577,Z6102,Z1577,Z1577⟩,⟨(R u62 Z2367 62),Z7078,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,(R Z7693 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z758,Z5266,Z758,Z758⟩,⟨Z1746,Z6682,Z1746,Z1746⟩,⟨(R Z2586 u58 58),Z7202,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5731,Z1076,Z1076⟩,⟨(R (R Z1975 u110 110) u118 118),Z6837,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2952 121),Z7412,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4570,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5835 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2194,Z6946,Z2194,Z2194⟩,⟨Z3247,(R Z7568 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z599,Z4978,Z599,Z599⟩,⟨Z1634,Z6226,Z1634,Z1634⟩,⟨Z2430,Z7107,Z2430,Z2430⟩,⟨Z3531,(R Z7736 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z811,(R (R Z5300 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1790 u36 36),Z6734,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2634,Z7232,Z2634,Z2634⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4380,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1110,Z1110⟩,⟨(R u71 Z2013 71),Z6866,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7448 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4614 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5862,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2261 12),Z7016,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3315 u120 120),(R Z7596 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z654,Z5016,Z654,Z654⟩,⟨Z1654,Z6374,Z1654,Z1654⟩,⟨(R Z2479 u64 64),(R Z7136 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3595,(R Z7759 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5549,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u100 Z1855 100),Z6755,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2662,(R Z7254 u28 28),Z2662,Z2662⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R Z5623 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1897 u53 53),Z6790,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7295,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,Z4443,Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5790 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,⟨Z3115,Z7490,Z3115,Z3115⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4664 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),Z6010,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7051,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3386,Z7654,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5055 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,(R Z6542 u28 28),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7178 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3649,Z7792,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),Z5710,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1936,Z6813,Z1936,Z1936⟩,⟨Z2868,(R Z7357 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z329 71),Z4546,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2161 u58 58),Z6919,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3206 126),(R Z7526 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4724 u56 56) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1594,Z6118,Z1594,Z1594⟩,⟨Z2404,(R Z7085 u28 28),Z2404,Z2404⟩,⟨Z3469,Z7699,Z3469,Z3469⟩⟩,⟨⟨Z774,Z5272,Z774,Z774⟩,⟨(R u100 Z1752 100),Z6710,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2607 u118 118),Z7209,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1083,Z5736,Z1083,Z1083⟩,⟨(R u7 Z1984 7),(R Z6842 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z7421,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4586,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5840 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6965,Z2207,Z2207⟩,⟨Z3257,Z7582,Z3257,Z3257⟩⟩,⟨⟨Z623,(R (R Z4988 u56 56) u120 120),Z623,Z623⟩,⟨Z1639,(R Z6310 u28 28),Z1639,Z1639⟩,⟨(R (R Z2450 u79 79) u107 107),Z7119,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3564,(R Z7740 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5310 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1797 100),Z6739,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2643,Z7241,Z2643,Z2643⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,Z5762,Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6872,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),(R Z7452 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4623,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5899,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u100 Z2285 100),Z7025,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3321,Z7603,Z3321,Z3321⟩⟩,⟨⟨(R Z676 u30 30),(R Z5023 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1658,Z6398,Z1658,Z1658⟩,⟨Z2488,Z7147,Z2488,Z2488⟩,⟨Z3613,(R Z7764 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5563 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u100 Z1859 100),Z6760,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2666,Z7259,Z2666,Z2666⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R (R Z5635 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u117 Z1905 117),(R Z6796 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2790 62),Z7320,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,Z4462,Z296,Z296⟩,⟨(R u71 Z1165 71),(R Z5796 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3120,Z7496,Z3120,Z3120⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4681 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1547 u90 90),Z6026,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2351 62),Z7062,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3437,Z7674,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5232 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),(R Z6562 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2548 121),Z7189,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7816,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4087 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1053 117),Z5716,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1948,Z6817,Z1948,Z1948⟩,⟨(R u57 Z2939 57),Z7383,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4556 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),Z5818,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,Z6925,Z2171,Z2171⟩,⟨(R Z3232 u64 64),(R Z7530 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4730,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1604 u79 79) u91 91),Z6178,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2411,Z7091,Z2411,Z2411⟩,⟨Z3512,Z7718,Z3512,Z3512⟩⟩,⟨⟨Z799,(R (R (R Z5282 u56 56) u107 107) u120 120),Z799,Z799⟩,⟨Z1756,(R Z6721 u28 28),Z1756,Z1756⟩,⟨(R Z2612 u118 118),Z7219,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4220 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,(R (R Z5744 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u7 Z1992 7),(R Z6846 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7438,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4594 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z5846,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2245,(R Z6982 u28 28),Z2245,Z2245⟩,⟨(R Z3261 u125 125),(R Z7588 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z635,Z5004,Z635,Z635⟩,⟨Z1643,Z6342,Z1643,Z1643⟩,⟨Z2454,(R Z7128 u28 28),Z2454,Z2454⟩,⟨Z3570,(R Z7750 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),Z5516,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1847 100),Z6746,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2647,Z7245,Z2647,Z2647⟩,Z3776⟩⟩,⟨⟨⟨Z247,Z4394,Z247,Z247⟩,⟨(R Z1127 u118 118),Z5768,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2052 u36 36),Z6879,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),Z7458,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4640 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,Z5962,Z1479,Z1479⟩,⟨Z2310,Z7038,Z2310,Z2310⟩,⟨Z3337,Z7614,Z3337,Z3337⟩⟩,⟨⟨Z680,(R Z5028 u107 107),Z680,Z680⟩,⟨(R u1 Z1672 1),Z6470,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2499,Z7156,Z2499,Z2499⟩,⟨Z3617,(R Z7768 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5574 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1863 100),Z6766,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u20 Z2681 20),Z7267,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5584 u56 56) u120 120),Z917,Z917⟩,⟨(R u100 Z1868 100),Z6780,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7281,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z271,Z4418,Z271,Z271⟩,⟨(R u7 Z1137 7),Z5777,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6887,Z2058,Z2058⟩,⟨(R (R Z3092 u58 58) u64 64),Z7476,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4650,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R Z1495 u125 125),Z5982,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2320,(R Z7043 u28 28),Z2320,Z2320⟩,⟨Z3375,Z7625,Z3375,Z3375⟩⟩,⟨⟨Z689,Z5036,Z689,Z689⟩,⟨(R u65 Z1695 65),Z6510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u110 110),Z7162,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3633,Z7780,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z986 20),Z5642,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1924,Z6804,Z1924,Z1924⟩,⟨(R Z2850 u56 56),Z7334,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4516,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5802 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6904,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7515,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R (R Z4698 u56 56) u120 120),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨(R u27 Z1560 27),(R Z6062 u28 28),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u62 Z2362 62),(R Z7072 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,(R Z7690 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),Z5261,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1741 100),Z6646,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2576,Z7198,Z2576,Z2576⟩,⟨Z3691,Z7846,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1064 117),Z5726,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6833,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z7407,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z4564,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5827,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),Z6935,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3244,Z7558,Z3244,Z3244⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4966,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6210,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2426,Z7103,Z2426,Z2426⟩,⟨Z3522,(R Z7733 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5295 u56 56) u120 120),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1779,Z6731,Z1779,Z1779⟩,⟨Z2625,Z7224,Z2625,Z2625⟩,Z3753⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4243 u56 56) u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1105,(R Z5754 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6858,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),(R Z7445 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R (R (R Z4610 u56 56) u107 107) u120 120),Z387,Z387⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5856,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2254,(R Z6996 u28 28),Z2254,Z2254⟩,⟨(R u126 Z3302 126),(R Z7593 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z651 u79 79),(R Z5012 u107 107),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1651,(R Z6362 u28 28),Z1651,Z1651⟩,⟨Z2472,(R Z7133 u28 28),Z2472,Z2472⟩,⟨Z3589,(R Z7755 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),Z5545,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1852 100),Z6752,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2658,(R Z7251 u28 28),Z2658,Z2658⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z5615,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6786,Z1893,Z1893⟩,⟨(R u117 Z2764 117),Z7287,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z289,Z4430,Z289,Z289⟩,⟨(R u7 Z1145 7),(R (R Z5787 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R Z6891 u28 28),Z2071,Z2071⟩,⟨Z3102,Z7483,Z3102,Z3102⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4661 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1499 u125 125),Z5998,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z7048,Z2336,Z2336⟩,⟨Z3382,(R Z7648 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),Z5045,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),Z6526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z7168,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,Z7787,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5651 u56 56) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1930,Z6809,Z1930,Z1930⟩,⟨(R u117 Z2864 117),(R Z7343 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4528,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1183 20),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2157 u58 58),Z6909,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7522 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4706,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1581,Z6103,Z1581,Z1581⟩,⟨(R u62 Z2368 62),Z7080,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3454,(R Z7694 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z765 12),Z5267,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u100 Z1749 100),Z6690,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2589,Z7203,Z2589,Z2589⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4110 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5732,Z1077,Z1077⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6839 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2953 121),(R Z7413 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4579 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5836 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6953,Z2196,Z2196⟩,⟨Z3254,Z7572,Z3254,Z3254⟩⟩,⟨⟨Z609,Z4981,Z609,Z609⟩,⟨Z1635,Z6270,Z1635,Z1635⟩,⟨Z2435,(R Z7108 u28 28),Z2435,Z2435⟩,⟨Z3546,(R Z7737 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z6735,Z1791,Z1791⟩,⟨Z2635,Z7235,Z2635,Z2635⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4382,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R Z5759 u107 107),Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z6869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),(R Z7449 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4618 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R (R Z5866 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u100 Z2279 100),Z7022,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3317,Z7598,Z3317,Z3317⟩⟩,⟨⟨Z657,(R (R Z5018 u56 56) u120 120),Z657,Z657⟩,⟨Z1655,Z6382,Z1655,Z1655⟩,⟨(R Z2480 u64 64),Z7139,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3596,(R Z7760 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5553 u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u100 Z1856 100),Z6757,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2663,(R Z7255 u28 28),Z2663,Z2663⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),(R (R Z5629 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1899,Z6791,Z1899,Z1899⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7297 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z293,Z4450,Z293,Z293⟩,⟨(R u71 Z1158 71),(R Z5791 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3117,(R Z7491 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z488 u76 76),Z4670,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1541 126),Z6014,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7055,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3388,Z7661,Z3388,Z3388⟩⟩,⟨⟨(R Z704 u110 110),Z5056,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1718,(R Z6550 u28 28),Z1718,Z1718⟩,⟨(R u121 Z2541 121),Z7182,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7796,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4083,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u53 53),Z5711,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,Z6814,Z1937,Z1937⟩,⟨Z2869,(R Z7359 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z332 71),Z4550,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2162 u58 58),Z6920,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z7527 u28 28),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4726 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1600 u79 79) u91 91),Z6126,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2407,Z7086,Z2407,Z2407⟩,⟨Z3470,Z7706,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5274 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1753 100),Z6713,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2608 u118 118),Z7211,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4118,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,Z5738,Z1086,Z1086⟩,⟨(R u7 Z1986 7),(R Z6843 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7428,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4588,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1358 27),Z5841,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2212,Z6969,Z2212,Z2212⟩,⟨(R Z3258 u125 125),Z7583,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z625,Z4990,Z625,Z625⟩,⟨Z1640,Z6326,Z1640,Z1640⟩,⟨(R Z2451 u79 79),Z7122,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3566,(R Z7742 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5311 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),Z6742,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2644,Z7242,Z2644,Z2644⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z5765 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),Z6873,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7455,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4624,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),Z5939,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7026,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3326,Z7604,Z3326,Z3326⟩⟩,⟨⟨(R Z677 u30 30),(R Z5024 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,Z6406,Z1659,Z1659⟩,⟨Z2489,Z7148,Z2489,Z2489⟩,⟨Z3614,(R Z7765 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z897,(R (R Z5569 u56 56) u120 120),Z897,Z897⟩,⟨(R u100 Z1860 100),Z6761,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2668,Z7261,Z2668,Z2668⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z977 20),Z5636,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u117 Z1909 117),Z6799,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 Z2792 62),(R Z7322 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,Z4464,Z298,Z298⟩,⟨(R u71 Z1167 71),(R Z5797 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6899,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3121,Z7497,Z3121,Z3121⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4682 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u62 Z2354 62),Z7064,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3439,Z7676,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z714 7),Z5241,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1736 u36 36),(R Z6566 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7192 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3670,Z7822,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4088 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,(R Z5720 u107 107),Z1054,Z1054⟩,⟨Z1949,Z6823,Z1949,Z1949⟩,⟨(R u57 Z2940 57),Z7386,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4558,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5820 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,⟨(R Z3233 u64 64),Z7533,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4732,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6182,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2413,Z7093,Z2413,Z2413⟩,⟨Z3515,Z7719,Z3515,Z3515⟩⟩,⟨⟨Z800,(R Z5283 u107 107),Z800,Z800⟩,⟨Z1757,Z6723,Z1757,Z1757⟩,⟨Z2613,Z7220,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4223,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5750 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6847 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7439,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4596 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z5850 u56 56) u120 120),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R u12 Z2246 12),Z6986,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3263 u125 125),(R Z7589 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z644,Z5005,Z644,Z644⟩,⟨Z1644,Z6350,Z1644,Z1644⟩,⟨Z2455,(R Z7129 u28 28),Z2455,Z2455⟩,⟨Z3572,(R Z7751 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z849 65),Z5519,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1848 100),Z6748,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2649,Z7246,Z2649,Z2649⟩,Z3778⟩⟩,⟨⟨⟨Z267,Z4396,Z267,Z267⟩,⟨(R Z1128 u118 118),Z5769,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6881,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z3055 121),Z7462,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4642,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z5966,Z1484,Z1484⟩,⟨Z2313,Z7039,Z2313,Z2313⟩,⟨Z3339,Z7618,Z3339,Z3339⟩⟩,⟨⟨Z681,Z5029,Z681,Z681⟩,⟨(R u1 Z1675 1),(R Z6494 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2500,Z7158,Z2500,Z2500⟩,⟨Z3618,Z7770,Z3618,Z3618⟩⟩,⟨⟨(R Z913 u84 84),Z5575,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1864 100),(R Z6769 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2694,Z7272,Z2694,Z2694⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35077 ok35077)
