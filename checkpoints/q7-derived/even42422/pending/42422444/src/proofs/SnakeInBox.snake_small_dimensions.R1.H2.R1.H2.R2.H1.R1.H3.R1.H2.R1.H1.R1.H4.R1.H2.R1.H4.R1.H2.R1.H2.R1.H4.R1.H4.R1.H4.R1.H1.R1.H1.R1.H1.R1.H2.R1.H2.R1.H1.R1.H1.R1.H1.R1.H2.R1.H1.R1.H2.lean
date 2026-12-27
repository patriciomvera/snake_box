import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 1044931879968833548) (lf 57349)) (node (lf 88858040197222780681601030) (lf 11543150636) (lf 1071984269159415896) (lf 88858040197222780681601030)) (node (lf 128107668906181) (lf 112156897542196) (lf 128107668906181) (lf 128107668906181)) (node (lf 909415) (lf 134705744920602) (lf 909415) (lf 909415))) (node (node (lf 106507) (lf 1105931) (lf 882786895523250196) (lf 106507)) (node (lf 12819243183) (lf 14227898452) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 9150539925943575281722) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 1130534359494672422) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 94561490010123) (lf 107764488110112) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1008892085149630492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 8634085152666482901082) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 16443572304) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 1008916276754251848) (lf 855785096081817648) (lf 1279039888305586188)) (node (lf 106115691389105) (lf 1053968763756265512) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604257418382426180) (lf 1130494775330652172) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424565) (lf 127555697967112) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3457381) (lf 127552744636428) (lf 1597573)) (node (lf 1333091880732508196) (lf 13422362676) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410416455883) (lf 1117021358502264884) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315529777) (lf 16442327072) (lf 7315529777) (lf 7315529777))) (node (node (lf 112711552835717) (lf 12885426183) (lf 747680006213517334) (lf 112711552835717)) (node (lf 4362477609) (lf 128658296356966) (lf 4362477609) (lf 4362477609)) (node (lf 14295916739) (lf 8265096213702441074752) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185273) (lf 104465953628222) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981059645083369476) (lf 109960223064116) (lf 127557845057568) (lf 10182981059645083369476)) (node (lf 172627285393434) (lf 1053936877918584872) (lf 172627285393434) (lf 172627285393434)) (node (lf 122610245066907) (lf 16845283360) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 1044912088490803208) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 1053958868151468043) (lf 1044953872617635888) (lf 6375596055)) (node (lf 6644359235) (lf 9150449846254446313516) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526567) (lf 1130488178797658132) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277119) (lf 1044957168468213768) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 792714901499150356) (lf 4630683653)) (node (lf 128655344124066) (lf 126456051843126) (lf 128655344124066) (lf 128655344124066)) (node (lf 44535388921925) (lf 918834386253217846) (lf 44535388921925) (lf 44535388921925)) (node (lf 13651122103079349665842) (lf 1103489671851704356) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723245044590002182) (lf 15435874315) (lf 855768595756744730) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 900805692213329948) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 918844281857867848) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105533) (lf 1130511271360757822) (lf 2105533) (lf 2105533))) (node (node (lf 12282224791) (lf 918834384642424843) (lf 127555698196516) (lf 12282224791)) (node (lf 35738356244535) (lf 900822184887795752) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 1103473177297993736) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 828744803935240200) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 136347495727115) (lf 127556906319946) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 9150593961442522431532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076801099) (lf 1130488178931875862) (lf 61030076801099) (lf 61030076801099)) (node (lf 3260743) (lf 1044916486805815308) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3187075) (lf 1044925283435839508) (lf 581639)) (node (lf 103915728511141) (lf 12885721152) (lf 103915728511141) (lf 103915728511141)) (node (lf 129756131049668) (lf 7527136375461634375738) (lf 129756131049668) (lf 129756131049668)) (node (lf 9224480056518695862450) (lf 134702523793446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 94560953106443) (lf 855768596964950042) (lf 5435957261)) (node (lf 65424633159703) (lf 9150422815860589019164) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621060246) (lf 1008918473428697164) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162371) (lf 138002265882694) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 102261292744715) (lf 909828290939273254) (lf 120407194820755)) (node (lf 105015911309487) (lf 109957874253864) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589668568) (lf 1103500665089097736) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326247) (lf 1044925282630533128) (lf 3326247) (lf 3326247))) (node (node (lf 55528894308389) (lf 128653330300956) (lf 1044953873557159998) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 1008908577555300404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 134705744887830) (lf 7315742765) (lf 7315742765)) (node (lf 3260753) (lf 101164465258508) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548869) (lf 3277151) (lf 909828289194442764) (lf 548869)) (node (lf 88859811120685952352403462) (lf 109962706092076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845983428) (lf 116554944118836) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449960527) (lf 137999849668640) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217805837) (lf 10469212167) (lf 972858889278636052) (lf 42334217805837)) (node (lf 1958063) (lf 123159932829786) (lf 1958063) (lf 1958063)) (node (lf 6510223439) (lf 8486511182484352008250) (lf 6510223439) (lf 6510223439)) (node (lf 2023607) (lf 1103489672657010736) (lf 2023607) (lf 2023607))) (node (node (lf 10403111059) (lf 918828887084204043) (lf 118759604551712) (lf 10403111059)) (node (lf 136902151184567) (lf 1053928081826021404) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 9150621008329054142554) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 1103512765085892696) (lf 3244301) (lf 3244301))) (node (node (lf 103364630364300) (lf 1053952273028038728) (lf 127555698294832) (lf 103364630364300)) (node (lf 141300197695665) (lf 864785690750517292) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382180388) (lf 138001058463756) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359031) (lf 882780298453483528) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3408231) (lf 8781559983183671934988) (lf 1335443)) (node (lf 15772016813) (lf 15033172020) (lf 15772016813) (lf 15772016813)) (node (lf 129207314784459) (lf 7822257256844736544822) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317522141232) (lf 138003608223776) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 918828891648401540) (lf 13691314252) (lf 101165136658454) (lf 918828891648401540)) (node (lf 106114751783085) (lf 85765396955164) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 8265123235300205346880) (lf 1728659) (lf 1728659)) (node (lf 9445854497302812360888) (lf 16443179078) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 119852807651339) (lf 747687702794911780) (lf 954848892909928580)) (node (lf 12819325107) (lf 105557411659816) (lf 12819325107) (lf 12819325107)) (node (lf 1126021967331868826) (lf 1103458883646619656) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277079) (lf 6051198663690790535176) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 119853479051275) (lf 104465953325118) (lf 14966579355)) (node (lf 14161633475) (lf 8633995055385167888428) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185963174) (lf 1130494775867523092) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3408193) (lf 666609712812425228) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 81368558338068) (lf 11074084997)) (node (lf 1351106279510409228) (lf 112162668904506) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 59928551710733) (lf 954863183272247350) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007251) (lf 1130514568150859812) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 16643981323) (lf 972862187813208090) (lf 1695889)) (node (lf 12550824083) (lf 1035913683047710748) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 9150539933640156676168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058959936815292) (lf 134702925742142) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 50031738724379) (lf 100064618643510) (lf 1044946175230820388) (lf 50031738724379)) (node (lf 4362592311) (lf 1035930175722176552) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 134702523547656) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 1044917586049024008) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 94568469331996) (lf 127557845844056) (lf 15235063971)) (node (lf 117111747289283) (lf 837769590141796404) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630362445917470794) (lf 1130494776001740822) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3162443) (lf 6051225687487578062860) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 3416479) (lf 7231871355800711905300) (lf 1122313)) (node (lf 103915460010125) (lf 116561655005256) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131000460) (lf 864793389747929146) (lf 129756131000460) (lf 129756131000460)) (node (lf 958549) (lf 1103489671985922086) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 105562176487464) (lf 84667764621338) (lf 3288604689)) (node (lf 105015777091763) (lf 8486367050803601473564) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 1117004865827799116) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 138003608223814) (lf 3252619) (lf 3252619))) (node (node (lf 981871590655615122) (lf 918839882200645643) (lf 127555698212902) (lf 981871590655615122)) (node (lf 864796144299327646) (lf 1117004865827602472) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6913040483) (lf 138004279656456) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 1044926382142177288) (lf 3375405) (lf 3375405))) (node (node (lf 88253503491431971867082756) (lf 12214255656) (lf 127556502732868) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 918839882200645684) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 1130493676758532122) (lf 7315693645) (lf 7315693645)) (node (lf 3424597) (lf 909804095509102604) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 127555697999884) (lf 548875)) (node (lf 1035923583015338118) (lf 123156845821996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1053962166686400564) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 16845832224) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81000834017453136398098442) (lf 1105960) (lf 999880487445594132) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 1116994970223149114) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264583256) (lf 1130514568956166192) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 972881979022753824) (lf 14161240211)) (node (lf 16644513974) (lf 9150638988642703196188) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 1117015860944076896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 5460866824533992112136) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 981896874993221643) (lf 882802288686039088) (lf 2214846491)) (node (lf 1153027620231151792) (lf 94564711301164) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029808136231) (lf 137998105100300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 1044942874816839688) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3391851) (lf 6125012668180596998164) (lf 1089541)) (node (lf 12550791331) (lf 16643981364) (lf 12550791331) (lf 12550791331)) (node (lf 129207314768067) (lf 9150422830154240180278) (lf 129207314768067) (lf 129207314768067)) (node (lf 958547) (lf 1103473179177041956) (lf 958547) (lf 958547))) (node (node (lf 385041) (lf 14630838362) (lf 82468741365782) (lf 385041)) (node (lf 97318457409680) (lf 1008892084880736284) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369429) (lf 1008911876358930496) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 16443179088) (lf 2056411) (lf 2056411))) (node (node (lf 116558702747780) (lf 128649974415367) (lf 792723699068698660) (lf 116558702747780)) (node (lf 9224227824150620029082) (lf 6711312424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338139) (lf 1130484879457419272) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 7010429355525432049672) (lf 3195163) (lf 3195163))) (node (node (lf 53328528793629) (lf 123152013983755) (lf 107764488126532) (lf 53328528793629)) (node (lf 42336097181763) (lf 8634031084182186917932) (lf 42336097181763) (lf 42336097181763)) (node (lf 136355080093896) (lf 1130507970007253012) (lf 136355080093896) (lf 136355080093896)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 1071938082556870676) (lf 13221601413)) (node (lf 1351139264859242508) (lf 12483067962) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12249124497688531386436) (lf 8634058111277509328950) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023635) (lf 1103503965503078436) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 837755296490422283) (lf 747682205236772890) (lf 1433759)) (node (lf 11363716796102272647188) (lf 8486322014807327686684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564352151) (lf 1053952271081832520) (lf 14564352151) (lf 14564352151)) (node (lf 210014640652382) (lf 134705745215550) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85232590831888008332066826) (lf 1116992772206690358) (lf 8781650068370359042084) (lf 85232590831888008332066826)) (node (lf 4228309039) (lf 981890277923356712) (lf 4228309039) (lf 4228309039)) (node (lf 53332287299617) (lf 1103489669972656136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178789) (lf 7453178234893030866952) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 105563585773596) (lf 882809985267433534) (lf 1466531)) (node (lf 117111747289221) (lf 1008906378532012084) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943843) (lf 1103486372377247766) (lf 16040943843) (lf 16040943843)) (node (lf 3375437) (lf 7231817308207136849932) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 7231916391796985692180) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 900822186766958650) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 1103492970520854566) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 116553870016523) (lf 127554354970656) (lf 11879456909)) (node (lf 105015777091735) (lf 8486421093999130017820) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 9150566961834990714964) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 134703731048522) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1008911876090232843) (lf 882796791798988838) (lf 1286173)) (node (lf 1581121) (lf 1053958868151468072) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1103463281961631756) (lf 7181492323) (lf 7181492323)) (node (lf 3506477) (lf 7453277314084833198088) (lf 3506477) (lf 3506477))) (node (node (lf 94569074278532) (lf 13690830888) (lf 118753162035270) (lf 94569074278532)) (node (lf 48933703852103) (lf 1035933474257109044) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 1130507970409906202) (lf 15906726061) (lf 15906726061)) (node (lf 3178841) (lf 7453223273088327909388) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 882782498147827724) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 136350985551916) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 1117015860944044084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 16442245152) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112710479126669) (lf 1105972) (lf 693636810684973078) (lf 112710479126669)) (node (lf 4362477615) (lf 136354475212896) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 8265060184905422045248) (lf 6107603027) (lf 6107603027)) (node (lf 141303956299961) (lf 1130525564072607792) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801122323) (lf 1116987273641295883) (lf 118753161953312) (lf 46732801122323)) (node (lf 34638576115739) (lf 981879282806915112) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224209946) (lf 1117019159478976612) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 630578719320277000) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1053954470104891403) (lf 972874282441424944) (lf 2080595991)) (node (lf 4765294659) (lf 8633895976193365557292) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643239) (lf 1130525561656688652) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506491) (lf 127552476200968) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 693635711173345300) (lf 4630585349)) (node (lf 102266259734690) (lf 112162400469046) (lf 102266259734690) (lf 102266259734690)) (node (lf 1053962173398221003) (lf 864791190724673590) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 974899) (lf 134702523777060) (lf 974899) (lf 974899))) (node (node (lf 385031) (lf 819207) (lf 127553415806998) (lf 385031)) (node (lf 3691421747) (lf 774704901304713244) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 1035933474257403968) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056429) (lf 138003608961118) (lf 2056429) (lf 2056429))) (node (node (lf 1252030385236402182) (lf 837769590141796363) (lf 882806693040783396) (lf 1252030385236402182)) (node (lf 12953559213) (lf 837769590141796392) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 134699301470216) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 7969660047360073564168) (lf 3375389) (lf 3375389))) (node (node (lf 10625756950164884652048) (lf 1117015861950873696) (lf 12348686406) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 8634058105779951190060) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093896) (lf 1103503964429336596) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342661) (lf 7453151215494289850380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7231862348601457147924) (lf 1105927)) (node (lf 15906250925) (lf 109964048269376) (lf 15906250925) (lf 15906250925)) (node (lf 12249124497688531337228) (lf 1053942375477182518) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056371) (lf 1130534359360454692) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 1008892087498440732) (lf 101165405093914) (lf 1187857)) (node (lf 34638307680295) (lf 7822257242551085383708) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967005335) (lf 9150639012831959007304) (lf 14967005335) (lf 14967005335)) (node (lf 17249018081) (lf 1130522266879852612) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 918836583665713163) (lf 1044931881713664038) (lf 120407194837147)) (node (lf 106115691405487) (lf 1053947873035026472) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401054597152) (lf 1103492968507588616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211559) (lf 972852292208558088) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 119857237147676) (lf 972881979022901310) (lf 29140078370853)) (node (lf 954873085387358340) (lf 864793387331960884) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 909809595953266710) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 8191048000041778364428) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900799099506311300) (lf 3441023) (lf 882806691967041556) (lf 900799099506311300)) (node (lf 7449468967) (lf 126457528238156) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 8633995063081749282874) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 1103500667102363686) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 6711214091) (lf 101166881308704) (lf 1543675923)) (node (lf 100617327796375) (lf 954848889621086236) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 1053958868151599188) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 1103512764146368586) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1053947873035026443) (lf 972868784883367974) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 1053965465221333032) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 1130488178260787212) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 882806691161735176) (lf 3260721) (lf 3260721))) (node (node (lf 1368103) (lf 819240) (lf 127556905467978) (lf 1368103)) (node (lf 44535120437257) (lf 109957874253876) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960551) (lf 909811794976522266) (lf 7449960551) (lf 7449960551)) (node (lf 3359067) (lf 7453232280287582666764) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 855785093665898508) (lf 90117)) (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 1117004865827602484) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927759) (lf 1130534358689366042) (lf 7449927759) (lf 7449927759))) (node (node (lf 221195) (lf 9060024331) (lf 7453367392674450538516) (lf 221195)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 8265123232001670463546) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 134702523875376) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 819749693805658123) (lf 12348604448) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 8634085118581622439964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 1053962166686482522) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 16846225488) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 109960223293512) (lf 101166881488944) (lf 86322065875085)) (node (lf 141300197744825) (lf 1117019159478976552) (lf 141300197744825) (lf 141300197744825)) (node (lf 13134604257418382426148) (lf 1103478675124649996) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473717) (lf 855758700689211400) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3506533) (lf 909804095912099852) (lf 1204359)) (node (lf 1333091880732508168) (lf 13690830900) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129206509478091) (lf 7084387493895012302902) (lf 129206509478091) (lf 129206509478091)) (node (lf 202317522370640) (lf 16844980256) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 112711552966797) (lf 12886007872) (lf 792716002487304214) (lf 112711552966797)) (node (lf 3288670225) (lf 136354877866086) (lf 3288670225) (lf 3288670225)) (node (lf 14295916691) (lf 954868680830386240) (lf 14295916691) (lf 14295916691)) (node (lf 141303956054201) (lf 134702926594110) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670547) (lf 109955995041803) (lf 127558247759904) (lf 117108525670547)) (node (lf 12819341499) (lf 1116987273641295912) (lf 12819341499) (lf 12819341499)) (node (lf 122610245001371) (lf 138000521404464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 5534689829625983565832) (lf 3326229) (lf 3326229))) (node (node (lf 6375858207) (lf 1117009264881107028) (lf 1071984266475061296) (lf 6375858207)) (node (lf 13624713411) (lf 9150485875051465343020) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 1103472078591655956) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309887) (lf 1071984263790706696) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 101165002129428) (lf 4630814725)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 9150503894947532996662) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023669) (lf 1130511269615927332) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 15704580202) (lf 882790193923620890) (lf 1187975)) (node (lf 12282388643) (lf 918820090991247388) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 8633995070778330677320) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 134702925660222) (lf 2007277) (lf 2007277))) (node (node (lf 819742003734659206) (lf 981884780365135883) (lf 1044939578160955428) (lf 819742003734659206)) (node (lf 35738356244527) (lf 954865381221548072) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 1130494775062216712) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 675614715594063880) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 1117019160485757030) (lf 118759604551760) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1053936877919043628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13355938164705535475786) (lf 134700240994326) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3293511) (lf 8781316788803793485836) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 3219847) (lf 8781388850795878055956) (lf 1122439)) (node (lf 97318390243469) (lf 128655746220096) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 7822284280641524072506) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007157) (lf 138001058676774) (lf 2007157) (lf 2007157))) (node (node (lf 2214731785) (lf 3489988619) (lf 8191210137324945391642) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 8043645193033766928412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254427451542) (lf 9150593979034708475980) (lf 135254427451542) (lf 135254427451542)) (node (lf 3187075) (lf 16442327110) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 1053944574500093963) (lf 101166210482214) (lf 120409073901723)) (node (lf 105015911309471) (lf 954875276826345512) (lf 105015911309471) (lf 105015911309471)) (node (lf 17181712606) (lf 1103503963624030216) (lf 17181712606) (lf 17181712606)) (node (lf 3408169) (lf 828753600028393480) (lf 3408169) (lf 3408169))) (node (node (lf 55528088969221) (lf 136349911810076) (lf 107757508804676) (lf 55528088969221)) (node (lf 12027736542807803314182) (lf 102261292744756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 893029) (lf 1103512760656707606) (lf 893029) (lf 893029)) (node (lf 3342673) (lf 855760899175350284) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 101164465651724) (lf 155655)) (node (lf 127005875298467) (lf 112161729380396) (lf 127005875298467) (lf 127005875298467)) (node (lf 118760746287240) (lf 1053958868151468084) (lf 118760746287240) (lf 118760746287240)) (node (lf 131407411994831) (lf 138000520839200) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 80999653353768227677749252) (lf 10470088732) (lf 127553281507348) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 14630551642) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 9150593969139103825978) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 134701986136112) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 954857684640038923) (lf 15570763808) (lf 12013723795)) (node (lf 12886417590) (lf 1116978477548732444) (lf 12886417590) (lf 12886417590)) (node (lf 1117015867454554312) (lf 9150639022727563657306) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260685) (lf 134705745477726) (lf 3260685) (lf 3260685))) (node (node (lf 846763051944411276) (lf 1053952271081603083) (lf 1071957878195994672) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 954857684640104492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 1103486371706159116) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 882780299124572168) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3424615) (lf 127552744718348) (lf 1597587)) (node (lf 12550774947) (lf 819252) (lf 12550774947) (lf 12550774947)) (node (lf 120410416439491) (lf 8043618185729653817398) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317387923504) (lf 16443572256) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 918828892453707908) (lf 13690830859) (lf 101165136740374) (lf 918828892453707908)) (node (lf 106114751766673) (lf 864776894657396764) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 981890278594658368) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812229816) (lf 16845832262) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116558702747794) (lf 123154362794036) (lf 1044926384021225508) (lf 116558702747794)) (node (lf 105015911276699) (lf 116553870114856) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331803290) (lf 1130480481410842632) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293463) (lf 6124985639985762959368) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1053962166686400523) (lf 972881985465417790) (lf 12819095703)) (node (lf 15235375299) (lf 9150503889449974857772) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365787996326) (lf 134702523645972) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440961) (lf 6051198665889813790732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 81369229426708) (lf 13221568645)) (node (lf 1351139265060642852) (lf 116560715481146) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 59928820162629) (lf 8634031089679745056822) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007219) (lf 134701180911652) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 85770966990876) (lf 127553683849242) (lf 1302663)) (node (lf 837769598262853778) (lf 1116978477548339228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098995421161226388) (lf 9150566955237920948296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986864191) (lf 138001460625470) (lf 7986864191) (lf 7986864191))) (node (node (lf 50029859659795) (lf 100062269456395) (lf 972867685371740196) (lf 50029859659795)) (node (lf 34638576148527) (lf 1053944574500093992) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018385) (lf 138001058430984) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 693629111553441800) (lf 3277089) (lf 3277089))) (node (node (lf 1368227) (lf 10469408796) (lf 1071975470918910040) (lf 1368227)) (node (lf 117111747322053) (lf 864791188308672564) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726115) (lf 1103478675795738646) (lf 15906726115) (lf 15906726115)) (node (lf 3195211) (lf 6125012663782550487052) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 747678906701889556) (lf 40134926016521)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 8486367067296275890234) (lf 1695823) (lf 1695823)) (node (lf 958517) (lf 1130511269750145062) (lf 958517) (lf 958517))) (node (node (lf 5436088337) (lf 105557411561483) (lf 909811792493494298) (lf 5436088337)) (node (lf 101717107957927) (lf 8633941003393546321948) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 9150639015030982262860) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 16443572294) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952629915) (lf 954868679756480523) (lf 1071957877524906022) (lf 981886983952629915)) (node (lf 864796144299262110) (lf 981901273039798312) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181475939) (lf 1103512759717183496) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 8781397851398063046664) (lf 3391789) (lf 3391789))) (node (node (lf 88255274378863047984037892) (lf 12482723880) (lf 972885277557784644) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 954868679756480564) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 1130494776270176282) (lf 7315693613) (lf 7315693613)) (node (lf 3473749) (lf 76971182915596) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 7453340366678639755276) (lf 286739)) (node (lf 1035927981061849222) (lf 11543543852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 1117012562409111604) (lf 50032947060803) (lf 50032947060803)) (node (lf 1076488969238724782) (lf 134702925594656) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321394720901) (lf 327691) (lf 127553281589268) (lf 86321394720901)) (node (lf 35737416622125) (lf 15033204832) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750363153) (lf 8634112156672061128762) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307144792) (lf 134701986218032) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7748434236364146507923) (lf 94564711235595) (lf 999903577189629984) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 819749693805658152) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 8634112177562782056544) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 5682227753418909384712) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1008918473160097803) (lf 882802289357127728) (lf 2214846487)) (node (lf 1153027620231119024) (lf 1053936877918650412) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13208400242012121219110) (lf 1130514566540247052) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391803) (lf 74772159971336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3441003) (lf 828747003763834900) (lf 872488965)) (node (lf 15772016803) (lf 102266795671606) (lf 15772016803) (lf 15772016803)) (node (lf 8634058124478226456770) (lf 7379562420672666271798) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 958515) (lf 1130494776941264932) (lf 958515) (lf 958515))) (node (node (lf 647185) (lf 14630469643) (lf 972859988790263830) (lf 647185)) (node (lf 105564995960976) (lf 85768618180636) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972254741) (lf 8486511185782886891584) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 16845832272) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 128649974415371) (lf 7453277329477995986980) (lf 1237015)) (node (lf 12953559227) (lf 126450682724392) (lf 12953559227) (lf 12953559227)) (node (lf 6376087631) (lf 1103464381204840456) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 7231790284410349322248) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777233) (lf 1035951068658057312) (lf 107764488208452) (lf 53328528777233)) (node (lf 55530505150531) (lf 9150539918246993887276) (lf 55530505150531) (lf 55530505150531)) (node (lf 16644907238) (lf 909808496441638932) (lf 16644907238) (lf 16644907238)) (node (lf 3178821) (lf 7010429357724455305228) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 6125057704176870785044) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 126456320278586) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827885064449117683724) (lf 9150566945342316298294) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023603) (lf 1130525563267301412) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 864776894657298439) (lf 7453232287984164061210) (lf 1695903)) (node (lf 11363716796102272647188) (lf 9150404801462079504412) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577716441) (lf 1117002666804543560) (lf 16577716441) (lf 16577716441)) (node (lf 210014640652350) (lf 1130534361105285182) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85232590957989897410068490) (lf 1116992771199516683) (lf 1071984265669754916) (lf 85232590957989897410068490)) (node (lf 4228309023) (lf 1008911876090232872) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 1130511267736879112) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 101164196823048) (lf 3195173) (lf 3195173))) (node (node (lf 1859747) (lf 109961632350236) (lf 909831583300108350) (lf 1859747)) (node (lf 954875284611965122) (lf 100062269456436) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040943819) (lf 1130507970141470742) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 693631313126834188) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152083120300038) (lf 3359103) (lf 792714903646765076) (lf 9740205152083120300038)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 8265060181606887161914) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 1130514568285077542) (lf 991351) (lf 991351))) (node (node (lf 11879456905) (lf 119852807553035) (lf 101166210138144) (lf 11879456905)) (node (lf 101717107859607) (lf 8633995046589074866204) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346960968) (lf 1008922871475208276) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3482023) (lf 138002265931850) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 105562176782400) (lf 91264834388006) (lf 18143888236565)) (node (lf 35738356162593) (lf 1117009263874179112) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 1130484879725854732) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 7969786148149640167432) (lf 3522861) (lf 3522861))) (node (node (lf 11074289796) (lf 14227767336) (lf 15569911878) (lf 11074289796)) (node (lf 44535120453641) (lf 1053947873035026484) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 1130511268944838682) (lf 15906480301) (lf 15906480301)) (node (lf 3227993) (lf 7969732107153134878732) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 909804095509413900) (lf 1106053)) (node (lf 22542605918217) (lf 12214255668) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 128649974808628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976913) (lf 16844898336) (lf 7449976913) (lf 7449976913))) (node (node (lf 112711552868493) (lf 12214919222) (lf 82468069965846) (lf 112711552868493)) (node (lf 35737416605737) (lf 15435874404) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586627) (lf 918839883811356736) (lf 6107586627) (lf 6107586627)) (node (lf 136905775456441) (lf 134705745100848) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801187861) (lf 100059182432267) (lf 15569829920) (lf 46732801187861)) (node (lf 172627486793778) (lf 1008900880973791272) (lf 172627486793778) (lf 172627486793778)) (node (lf 1558295504352788506) (lf 1117021358502264932) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 7453115184498247565320) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1117004866834595916) (lf 127555160555568) (lf 4228112411)) (node (lf 5033730115) (lf 9150404810258172526636) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 134705744805900) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522875) (lf 972852292208951304) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 693635711844433940) (lf 1409392645)) (node (lf 128654538801314) (lf 116560447045686) (lf 128654538801314) (lf 128654538801314)) (node (lf 1053962173263995074) (lf 8633941017687197483062) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811091) (lf 138001058660388) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 1106020) (lf 738675003700281370) (lf 385055)) (node (lf 3959857203) (lf 774704904525938716) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 1053947873035321408) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056381) (lf 16443572408) (lf 2056381) (lf 2056381))) (node (node (lf 10256632915856606773254) (lf 864791193073483830) (lf 101166076182564) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 864791188308672552) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 137997836353544) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 8191020976244990836744) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919820304) (lf 126452897726564) (lf 118759604551750) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 9150566939844758159404) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644907208) (lf 134705744871444) (lf 16644907208) (lf 16644907208)) (node (lf 3162439) (lf 666609716033650700) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3473785) (lf 738671707447132180) (lf 73735)) (node (lf 11611185293) (lf 116561118134336) (lf 11611185293) (lf 11611185293)) (node (lf 112713566560397) (lf 1116992771199893558) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1103478676869480486) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 1008892084880637963) (lf 909828290133966874) (lf 1140957193)) (node (lf 30239992635415) (lf 8264979100320919928860) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577716375) (lf 954875277900152908) (lf 16577716375) (lf 16577716375)) (node (lf 17249018049) (lf 134705745264708) (lf 17249018049) (lf 17249018049))) (node (node (lf 102814874558611) (lf 954865381221548043) (lf 855785095410728998) (lf 102814874558611)) (node (lf 106115691405471) (lf 1116998268757737512) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490649) (lf 1130514566271811592) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 127552475889672) (lf 3227943) (lf 3227943))) (node (node (lf 24741763391493) (lf 123155772080156) (lf 999903577189777470) (lf 24741763391493)) (node (lf 954875284410613892) (lf 900822184887795764) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 893035) (lf 1130514567211335702) (lf 893035) (lf 893035)) (node (lf 3178833) (lf 8781343810401557757964) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960357789828) (lf 3473791) (lf 101165002440724) (lf 109960357789828)) (node (lf 7449600047) (lf 136353133035596) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 9150503897146556252218) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 1103503965637296166) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 126450682626059) (lf 96761721258016) (lf 1812111379)) (node (lf 135802505322647) (lf 8486457122796149047324) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 1117009263874310228) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 1130534361910591562) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 1116998269764829248) (lf 127554489548838) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 126450683117608) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 137998104789004) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 101164197134344) (lf 3309873) (lf 3309873))) (node (node (lf 30239321546787) (lf 15435874344) (lf 127557845057616) (lf 30239321546787)) (node (lf 48933166948361) (lf 1117002666804314164) (lf 48933166948361) (lf 48933166948361)) (node (lf 909419) (lf 1130514567479771162) (lf 909419) (lf 909419)) (node (lf 3391835) (lf 1044926382410612748) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 882806691430170636) (lf 155653)) (node (lf 88859811120682653817520134) (lf 102266124582956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 981901273039798324) (lf 128106595131529) (lf 128106595131529)) (node (lf 909359) (lf 137999715434528) (lf 909359) (lf 909359))) (node (node (lf 614411) (lf 100064618266635) (lf 882786896194338836) (lf 614411)) (node (lf 1433767) (lf 128657088397396) (lf 1433767) (lf 1433767)) (node (lf 16040845519) (lf 8486484160886587736122) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 1103486374122078256) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 837764092583575563) (lf 111063023042592) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 9150593952646429409308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 1117012562409193562) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 134706147213392) (lf 3178765) (lf 3178765))) (node (node (lf 86321998758028) (lf 109957874253835) (lf 101166881570864) (lf 86321998758028)) (node (lf 141300197744817) (lf 1117021358502264872) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604253569890156580) (lf 1130500272888872972) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506485) (lf 7969849198544423469064) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3539301) (lf 7969903243938975268876) (lf 1335431)) (node (lf 1333091880732491784) (lf 14227767348) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410282221763) (lf 7379535399074901999670) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317522370608) (lf 134704670638112) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 774704907479523460) (lf 12885426187) (lf 1044931880639922198) (lf 774704907479523460)) (node (lf 4362477585) (lf 136355146301546) (lf 4362477585) (lf 4362477585)) (node (lf 1794259) (lf 8486457142587358347328) (lf 1794259) (lf 1794259)) (node (lf 136904835801273) (lf 138001461477438) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 117108525670533) (lf 112155286732811) (lf 6494001601647080685604) (lf 117108525670533)) (node (lf 105016045559963) (lf 100059182432296) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 16845283398) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 5682263782215928414216) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 1117009263874179083) (lf 104465953243198) (lf 10671579287)) (node (lf 14161584323) (lf 8265060173910305767468) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996386) (lf 1130493676355878932) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 855765297221861396) (lf 9463472261)) (node (lf 26941055082509) (lf 105565599039546) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 8043735279319965663286) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 134701180829732) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 15704342539) (lf 84667093221402) (lf 1302673)) (node (lf 12282388627) (lf 981870486713958428) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109380) (lf 9150503904843137646664) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007229) (lf 138001460543550) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 1008906381149601846) (lf 882795692287361060) (lf 1269787)) (node (lf 4362592315) (lf 1008908577555300392) (lf 4362592315) (lf 4362592315)) (node (lf 14967070879) (lf 1103478674856214536) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 675614716265152520) (lf 3178785) (lf 3178785))) (node (node (lf 1351843) (lf 1117021358502264843) (lf 15570763856) (lf 1351843)) (node (lf 112713432342723) (lf 1116987273641754668) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630363545496281186) (lf 137998775877654) (lf 1630363545496281186) (lf 1630363545496281186)) (node (lf 3342663) (lf 675616914617319436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 3375485) (lf 6494001592850987663380) (lf 1237127)) (node (lf 103915728511117) (lf 136352327729216) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756131049612) (lf 8043645209526441345082) (lf 129756131049612) (lf 129756131049612)) (node (lf 991349) (lf 1103486373450989606) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 100064618266664) (lf 882790194058133530) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 8265006121918684200988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830153878) (lf 1035940071327170636) (lf 135254830153878) (lf 135254830153878)) (node (lf 3195139) (lf 16844980294) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1116994970222805003) (lf 972878685722574886) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 1008918473160097832) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17181712600) (lf 1130525561388253192) (lf 17181712600) (lf 17181712600)) (node (lf 3457321) (lf 747672309632122888) (lf 3457321) (lf 3457321))) (node (node (lf 55528894341157) (lf 11543085096) (lf 972885277557702724) (lf 55528894341157)) (node (lf 12027736546106405347334) (lf 1116994970222805044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 893005) (lf 1130534358420930582) (lf 893005) (lf 893005)) (node (lf 3375445) (lf 882782497342226444) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 972878683977744396) (lf 155659)) (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839309448) (lf 1117009263874179124) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407411994799) (lf 12348989472) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81000833945388945089052676) (lf 10469212171) (lf 909808493958610964) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (node (lf 5436448841) (lf 1035930175722520634) (lf 5436448841) (lf 5436448841)) (node (lf 1693419988264583256) (lf 138000521019440) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 981879282806915083) (lf 104458302767136) (lf 14161207443)) (node (lf 136352328261814) (lf 8634112140179386712092) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 1035951066443448416) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 1130534363252768862) (lf 3293453) (lf 3293453))) (node (node (lf 103364630315148) (lf 1117002667811340360) (lf 855780690921766960) (lf 103364630315148)) (node (lf 9445602264933595545776) (lf 981879282806980652) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365607) (lf 1130507969470382092) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424567) (lf 7969876220142187741192) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3457383) (lf 6051207677487115059220) (lf 1597603)) (node (lf 15772000419) (lf 15435874356) (lf 15772000419) (lf 15772000419)) (node (lf 129206509461699) (lf 837769592960401462) (lf 129206509461699) (lf 129206509461699)) (node (lf 974965) (lf 134706147213344) (lf 974965) (lf 974965))) (node (node (lf 139275) (lf 14228185172) (lf 127555698081814) (lf 139275)) (node (lf 864788446912544912) (lf 900805692213231644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 8486484164185122619456) (lf 14698569875) (lf 14698569875)) (node (lf 9187586568371679461560) (lf 134703731900490) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 116558232961156) (lf 123151745187851) (lf 828759099465662500) (lf 116558232961156)) (node (lf 12819325083) (lf 119852807651368) (lf 12819325083) (lf 12819325083)) (node (lf 1126020317460381850) (lf 666607519493423112) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 6493920521460625080328) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1117012562409111563) (lf 127556101013566) (lf 14966579351)) (node (lf 1017928978064244931) (lf 8043735273822407524396) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365720846502) (lf 138001058529300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506497) (lf 6124985642184786214924) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 972858889278324756) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 119859250413626) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388872717) (lf 9150539923744552026166) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 137999715794980) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 85764591550475) (lf 7453223280784909303834) (lf 1433735)) (node (lf 1387172460461703204) (lf 8264961085922410414108) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098997070629994644) (lf 1008916274405441608) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986733119) (lf 1103500668712976446) (lf 7986733119) (lf 7986733119))) (node (node (lf 50031738740763) (lf 1035927978913873974) (lf 127554355331108) (lf 50031738740763)) (node (lf 4228341815) (lf 900825483422728232) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 1103486371437723656) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293473) (lf 828747002958528520) (lf 3293473) (lf 3293473))) (node (node (lf 12013854883) (lf 100066027552796) (lf 127558248497246) (lf 12013854883)) (node (lf 112713432342661) (lf 918834384642424884) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 1130500273559961622) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 828747003226963980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 3473789) (lf 747678907372978196) (lf 9740061023700435124228)) (node (lf 8707709976289488437388) (lf 13422592072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 8633941019886220738618) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 134701315047462) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 109960223064104) (lf 127553684242458) (lf 5436219409)) (node (lf 101717107957911) (lf 9150449837458353291292) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 981901273710936148) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 134706147213382) (lf 3318163) (lf 3318163))) (node (node (lf 981886983818403986) (lf 981890277923356683) (lf 1044939578295173158) (lf 981886983818403986)) (node (lf 864796144030826654) (lf 1008922871206674472) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806339) (lf 1130534357481406472) (lf 6778806339) (lf 6778806339)) (node (lf 3440941) (lf 828759097586614280) (lf 3440941) (lf 3440941))) (node (node (lf 94569074278532) (lf 12885426216) (lf 127556502814788) (lf 94569074278532)) (node (lf 48933166964805) (lf 1008911876090232884) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315497005) (lf 1130500273828397082) (lf 7315497005) (lf 7315497005)) (node (lf 3490133) (lf 828752500785184780) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 1044939576550342668) (lf 548883)) (node (lf 1035927981531652230) (lf 126455380754476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 123152013983796) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407344681134) (lf 138001460477984) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112709673787525) (lf 11543830572) (lf 8191327227616722354196) (lf 112709673787525)) (node (lf 35737416622121) (lf 126458870415456) (lf 35737416622121) (lf 35737416622121)) (node (lf 101553310987325458780586000) (lf 900825485301841984) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956300009) (lf 138000521101360) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1220629) (lf 1053936877918584839) (lf 107756837699616) (lf 1220629)) (node (lf 16644571321) (lf 864785690750451752) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275530) (lf 9150639026026098540640) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 630578716770140168) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 112156897542155) (lf 909823886718713904) (lf 4228128799)) (node (lf 1153027620096901296) (lf 1116987273641361452) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13208400238163494748198) (lf 134699570298892) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440955) (lf 972852292208869384) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 7010456383720266088468) (lf 1409359877)) (node (lf 15772115119) (lf 105565330604086) (lf 15772115119) (lf 15772115119)) (node (lf 981897982156300482) (lf 7822284278442500816950) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974947) (lf 1103478676735262756) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 15033491552) (lf 127553415725078) (lf 385035)) (node (lf 105564995944592) (lf 1053928081825529884) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308436063486623812) (lf 8634085138372831739968) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 25502318700) (lf 134704671424600) (lf 25502318700) (lf 25502318700))) (node (node (lf 10256632915856606773254) (lf 136348502523956) (lf 1044931881579446308) (lf 10256632915856606773254)) (node (lf 12685107373) (lf 128649974415400) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 1130485978969063432) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 666607516339306504) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 1053965467167572064) (lf 972885284000301124) (lf 53330676293661)) (node (lf 46734412161093) (lf 8265123224305089069100) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638249672) (lf 1103492969312894996) (lf 15638249672) (lf 15638249672)) (node (lf 3195205) (lf 7231790286609372577804) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 6493992585651732906004) (lf 13221666949)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (node (lf 12249124497688531386380) (lf 1008906378800791606) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056419) (lf 134705745002532) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 864776894657298443) (lf 792718201510559770) (lf 1695919)) (node (lf 1387172460461588500) (lf 7084387479601361141788) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967054487) (lf 8634112164368642523208) (lf 14967054487) (lf 14967054487)) (node (lf 210014640521278) (lf 134703328313412) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87421711769747) (lf 864793387331960839) (lf 828759099599880230) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 105559827677224) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315872) (lf 134699301781512) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309861) (lf 74771488571400) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 112160655638556) (lf 104458973921342) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1053942375476805684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442827) (lf 134700241305622) (lf 15772442827) (lf 15772442827)) (node (lf 3440973) (lf 7453178237092054122508) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79174032212100) (lf 3383707) (lf 7969786154746709934100) (lf 79174032212100)) (node (lf 7449485359) (lf 123158993305676) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 918836585276473402) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 134701315129382) (lf 8121147495) (lf 8121147495))) (node (node (lf 96766755176584) (lf 123154362794024) (lf 91264163037216) (lf 96766755176584)) (node (lf 105015642841255) (lf 9150503880653881835548) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297288) (lf 9150593983432754987092) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3547567) (lf 1130525565817438282) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 105559827677195) (lf 972868784883286054) (lf 18143888236557)) (node (lf 175926223028272) (lf 1053962166686400552) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130485979237498892) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 1044931879700398088) (lf 3178801) (lf 3178801))) (node (node (lf 94569074278532) (lf 14630469672) (lf 127557845057606) (lf 94569074278532)) (node (lf 48933166964745) (lf 1116998268757737524) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307833036972) (lf 134700509741082) (lf 130307833036972) (lf 130307833036972)) (node (lf 3277145) (lf 1044925282898968588) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 76971183226892) (lf 1204357)) (node (lf 26940786663433) (lf 12482723892) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 136347495727156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449976881) (lf 111058526748704) (lf 7449976881) (lf 7449976881))) (node (node (lf 95118293049477) (lf 12483354682) (lf 1044925283570057238) (lf 95118293049477)) (node (lf 3288703017) (lf 15704342628) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 9150503900445091135552) (lf 1745107) (lf 1745107)) (node (lf 136905775325369) (lf 1103512762401538096) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182836931262867980292) (lf 102258474123275) (lf 118753162035232) (lf 10182836931262867980292)) (node (lf 1414164371814629402) (lf 94564711235624) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12765570287405265141786) (lf 9150639029324633423974) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 630578719991365640) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 1008922873824018516) (lf 972874282441506864) (lf 6375596059)) (node (lf 5033746499) (lf 837764095402262572) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 1103512759985618956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211583) (lf 127552476282888) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 738671705165398036) (lf 2483134469)) (node (lf 128655344124076) (lf 123157516910646) (lf 128655344124076) (lf 128655344124076)) (node (lf 1053962173398212802) (lf 9150449851752004452406) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 811059) (lf 1103486373316771876) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 819211) (lf 747682203089240090) (lf 647199)) (node (lf 3557187603) (lf 819740897712701468) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530437) (lf 1116998268758032448) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105589) (lf 138004682702958) (lf 2105589) (lf 2105589))) (node (node (lf 100615985488019) (lf 900819990092513334) (lf 101166076264484) (lf 100615985488019)) (node (lf 12684992669) (lf 100062269456424) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195679) (lf 1103472077786349576) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 1044916486537379848) (lf 3440925) (lf 3440925))) (node (node (lf 10625756967207516225552) (lf 128649974808587) (lf 15570763846) (lf 10625756967207516225552)) (node (lf 55531042021381) (lf 1008900881242652716) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 138004279754772) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 7969660049559096819724) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3506553) (lf 738671708118220820) (lf 188423)) (node (lf 12684992653) (lf 119859653066816) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871693) (lf 9150639002936354357302) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 1130500274633703462) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 1053928081825431563) (lf 101165405175834) (lf 2214731789)) (node (lf 34638307581975) (lf 837755299309240348) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830153938) (lf 9150539935839179931724) (lf 135254830153938) (lf 135254830153938)) (node (lf 17248821441) (lf 1103512763743715396) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 981886979388424203) (lf 882806693175001126) (lf 120407060603027)) (node (lf 106115691372719) (lf 918844280247222312) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668568) (lf 134699301863432) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260711) (lf 828752500516749320) (lf 3260711) (lf 3260711))) (node (node (lf 55528357437477) (lf 10469802012) (lf 127556100161598) (lf 55528357437477)) (node (lf 954875284611965060) (lf 918836583665713204) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315742821) (lf 134700241387542) (lf 7315742821) (lf 7315742821)) (node (lf 3211601) (lf 738667307118886924) (lf 3211601) (lf 3211601)))) (node (node (node (lf 109960827576454) (lf 3506559) (lf 101165002522644) (lf 109960827576454)) (node (lf 1450159) (lf 119860995244116) (lf 1450159) (lf 1450159)) (node (lf 7449731143) (lf 8265096210403906191418) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 1130525563401519142) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 136348502523944) (lf 127555160375328) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 9150539909450900865052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 9150639019429028773972) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 134704670638160) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635340) (lf 918844280247222283) (lf 1044953871946547238) (lf 1279039888305635340)) (node (lf 106115691421881) (lf 128649974808616) (lf 106115691421881) (lf 106115691421881)) (node (lf 1053968771877191842) (lf 1130493675819008012) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375413) (lf 101164197216264) (lf 3375413) (lf 3375413))) (node (node (lf 30239724216359) (lf 15704342568) (lf 130857453862992) (lf 30239724216359)) (node (lf 48933703852041) (lf 981896874993221684) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960527) (lf 137999044706330) (lf 7449960527) (lf 7449960527)) (node (lf 3440987) (lf 7453277316283856453644) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 101164465569804) (lf 286725)) (node (lf 88859811120685952419553286) (lf 105564659515436) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107668906121) (lf 1008922871206674484) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960551) (lf 134701314785312) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155085) (lf 123154362793995) (lf 81369229738004) (lf 1155085)) (node (lf 1564847) (lf 136353669906516) (lf 1564847) (lf 1564847)) (node (lf 5436465225) (lf 1008908577824047162) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 1130507971886301232) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 864785690750451723) (lf 12348686368) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1035913683048103964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 8634112174264247173210) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 138004682096720) (lf 3195149) (lf 3195149))) (node (node (lf 103364630364308) (lf 1035937874518523976) (lf 972878686393663536) (lf 103364630364308)) (node (lf 106115557171377) (lf 819749693805723692) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076771388835266596) (lf 134702523580428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 1044939576281907208) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3359079) (lf 8191264172823892541452) (lf 1597575)) (node (lf 12550791341) (lf 14630469684) (lf 12550791341) (lf 12550791341)) (node (lf 129206375243971) (lf 7527109351664846848054) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657385143260282928) (lf 134705073340448) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 918820095555379332) (lf 13422878792) (lf 855785094336987158) (lf 918820095555379332)) (node (lf 91880723694654925561987088) (lf 774704900767809564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 9445854497302812360920) (lf 134703329247300) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85771907383428) (lf 116553870114827) (lf 828753601907441700) (lf 85771907383428)) (node (lf 12685107355) (lf 102258474123304) (lf 12685107355) (lf 12685107355)) (node (lf 1126021967331868874) (lf 138003608412254) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227927) (lf 666607513789169672) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1008926169741606923) (lf 909831590682116158) (lf 12819095707)) (node (lf 15235326147) (lf 918828888695078956) (lf 15235326147) (lf 15235326147)) (node (lf 1071984270166999206) (lf 1103473178103300116) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375425) (lf 5682263784414951669772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 882786895388737556) (lf 10000343173)) (node (lf 59926403915789) (lf 109963645616186) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 8265096208204882935862) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 137999715713060) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 16644104312) (lf 84667764310042) (lf 1433745)) (node (lf 12550824099) (lf 85768618278940) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109332) (lf 954873078876897352) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1941693) (lf 1130514569895690302) (lf 1941693) (lf 1941693))) (node (node (lf 50029725442067) (lf 1008906378532012043) (lf 90165322760228) (lf 50029725442067)) (node (lf 35738356211759) (lf 102261292744744) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 1130500272620437512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 7969669054559328321544) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 10469310492) (lf 130854232637520) (lf 12013838499)) (node (lf 117111478853827) (lf 9150638997438796218412) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630363545496281162) (lf 1130493676490096662) (lf 1630363545496281162) (lf 1630363545496281162)) (node (lf 3457353) (lf 7453160222693544607756) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 3391869) (lf 828753600833699860) (lf 1368199)) (node (lf 130304007577741) (lf 112163608428616) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 8265006138411358617658) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958565) (lf 1130507971215212582) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 102258474024971) (lf 909811792090808346) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 864776897073512476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830104726) (lf 1053954470105088076) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227907) (lf 138003205521478) (lf 3227907) (lf 3227907))) (node (node (lf 837756402579759250) (lf 900825487650652224) (lf 999900283486847014) (lf 837756402579759250)) (node (lf 864796144299327662) (lf 112156897542184) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859683) (lf 134705744773128) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 7969741112153366380552) (lf 3522857) (lf 3522857))) (node (node (lf 55528894275589) (lf 426024) (lf 999906875724578884) (lf 55528894275589)) (node (lf 12027736546106338197510) (lf 900825483422728244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 892973) (lf 137999044313114) (lf 892973) (lf 892973)) (node (lf 3391829) (lf 76970511826956) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 999900281742016524) (lf 286731)) (node (lf 819750800901554310) (lf 119858310889516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127557845983368) (lf 119853479051316) (lf 127557845983368) (lf 127557845983368)) (node (lf 131407344877774) (lf 16443179040) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 81000834017446539126980612) (lf 327687) (lf 972858889278717972) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 128657491050586) (lf 16040583343) (lf 16040583343)) (node (lf 6510223437) (lf 1053944574500438074) (lf 6510223437) (lf 6510223437)) (node (lf 206716307161204) (lf 1103492971191943216) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 1008900883591462956) (lf 104458973855776) (lf 12013756563)) (node (lf 136352328261814) (lf 9150620974244193681436) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905995) (lf 1053965465221365856) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 134706148212846) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 954875276826345483) (lf 1044939578966261808) (lf 1302559)) (node (lf 1153027620231151800) (lf 1008900880973856812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 65428391780391) (lf 134699570216972) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522871) (lf 8191237149027105013768) (lf 3522871) (lf 3522871)))) (node (node (node (lf 873787397950718084) (lf 3359083) (lf 6051225691885624573972) (lf 873787397950718084)) (node (lf 15772115117) (lf 15704342580) (lf 15772115117) (lf 15772115117)) (node (lf 129207314800843) (lf 8633913996089433210934) (lf 129207314800843) (lf 129207314800843)) (node (lf 958563) (lf 138004682096672) (lf 958563) (lf 958563))) (node (node (lf 253969) (lf 14227767307) (lf 882787995034877974) (lf 253969)) (node (lf 105564995961004) (lf 918820090991149084) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 9150566950839874437184) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 138002266783818) (lf 2056427) (lf 2056427))) (node (node (lf 954848892909928580) (lf 6711312395) (lf 7010555471708161441828) (lf 954848892909928580)) (node (lf 12550824091) (lf 123151745187880) (lf 12550824091) (lf 12550824091)) (node (lf 1826911) (lf 1103463281693196296) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 828743704423596040) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 123154362826848) (lf 1071961177267748926) (lf 14966841503)) (node (lf 1613893) (lf 954857685714108460) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 1103486372243030036) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 6493920523659648335884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 127553281196052) (lf 11074117765)) (node (lf 1351139265060642828) (lf 123157785346106) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 59928551661581) (lf 981884781036519478) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023651) (lf 1103500666968145956) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 774704900767711243) (lf 828753601236353050) (lf 1695879)) (node (lf 1387172460461703188) (lf 819740900799725596) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967054547) (lf 9150593976835685220424) (lf 14967054547) (lf 14967054547)) (node (lf 7449862207) (lf 1130525565012131902) (lf 7449862207) (lf 7449862207))) (node (node (lf 85231410240267290920763402) (lf 1053942375476805643) (lf 1044957170347261988) (lf 85231410240267290920763402)) (node (lf 4228341807) (lf 954868679756480552) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 1130507969201946632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 693629114103578632) (lf 3326241) (lf 3326241))) (node (node (lf 15235080355) (lf 102265050841116) (lf 130857454469230) (lf 15235080355)) (node (lf 117111478853765) (lf 981884780365135924) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407411962059) (lf 134702523662358) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342667) (lf 7010456379322219577356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 7969741118750436147220) (lf 9740205138888510980100)) (node (lf 1433647) (lf 128656283091016) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 9150449853951027707962) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 137999849930790) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 112155286634507) (lf 90164651393056) (lf 9731940489)) (node (lf 105015777091751) (lf 918820092602056732) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 8634058127770183745620) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 138004682096710) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952621714) (lf 1008911878707740736) (lf 882796791127900198) (lf 981886983952621714)) (node (lf 860289795624386718) (lf 116554944118824) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806307) (lf 666609718516678668) (lf 6778806307) (lf 6778806307)) (node (lf 3457325) (lf 792708305905909768) (lf 3457325) (lf 3457325))) (node (node (lf 11544076450) (lf 13422362664) (lf 1071984267817238596) (lf 11544076450)) (node (lf 40136939708425) (lf 105559827677236) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 138001058578458) (lf 15906726093) (lf 15906726093)) (node (lf 3539285) (lf 7231862344203410636812) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 7453367388276404027404) (lf 548899)) (node (lf 8486322024707295297670) (lf 128654404042796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 1053965465221333044) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 134703328296992) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293082253) (lf 11543085067) (lf 1044953870738587668) (lf 95118293082253)) (node (lf 3288719401) (lf 128657893703776) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 141303956299993) (lf 1103500667773452336) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 29139004465171) (lf 1053936877918584843) (lf 5369282592) (lf 29139004465171)) (node (lf 1531963) (lf 954857684640038952) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 1053968763756265572) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 828739306377019400) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1035940073541779532) (lf 96762392526896) (lf 6375612447)) (node (lf 1597507) (lf 819749696892747820) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 137998105182220) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473723) (lf 999873890375745544) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 7231817312605183361044) (lf 2483101701)) (node (lf 15772115107) (lf 109963377180726) (lf 15772115107) (lf 15772115107)) (node (lf 1053955576194228418) (lf 8043645207327418089526) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 974931) (lf 1130500274499485732) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 15033171979) (lf 972859988790345750) (lf 647179)) (node (lf 1466419) (lf 1116978477548240924) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 9150593972437638709312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105595) (lf 134705074077790) (lf 2105595) (lf 2105595))) (node (node (lf 1252017190627065862) (lf 136347495333899) (lf 855785095276511268) (lf 1252017190627065862)) (node (lf 12685107357) (lf 136347495333928) (lf 12685107357) (lf 12685107357)) (node (lf 12913153249393756454942) (lf 1130488177992351752) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 666607517010395144) (lf 3326235) (lf 3326235))) (node (node (lf 10625612834976808796176) (lf 1053965465221333003) (lf 127556503666756) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 981879283478380588) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093896) (lf 134700107169812) (lf 136355080093896) (lf 136355080093896)) (node (lf 3227973) (lf 666609715362562060) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 828752501322055700) (lf 13221798021)) (node (lf 11879686285) (lf 136351925076026) (lf 11879686285) (lf 11879686285)) (node (lf 12249124496039062568972) (lf 8634085132875273601078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056403) (lf 1103512761596231716) (lf 2056403) (lf 2056403))) (node (node (lf 927837191354318982) (lf 918820090991050763) (lf 7453277323980437848090) (lf 927837191354318982)) (node (lf 1499191) (lf 7527109337371195686940) (lf 1499191) (lf 1499191)) (node (lf 16577667223) (lf 9150620998433449492552) (lf 16577667223) (lf 16577667223)) (node (lf 210014103650366) (lf 134703328395332) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 102815008792731) (lf 864793387331960843) (lf 792724798580326438) (lf 102815008792731)) (node (lf 106115691405495) (lf 1035933474257109032) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457250336) (lf 137997836664840) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162407) (lf 74772159660040) (lf 3162407) (lf 3162407))) (node (node (lf 55528894275619) (lf 116558702215196) (lf 127556100079678) (lf 55528894275619)) (node (lf 918844288368394372) (lf 1116992771199516724) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9224444023324234498250) (lf 137998776188950) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457357) (lf 693631313797922828) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900799099506311300) (lf 3408255) (lf 855785094202769428) (lf 900799099506311300)) (node (lf 4228243495) (lf 13691027532) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 8486421110491804434490) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 137999850012710) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 123151745089547) (lf 127554489204768) (lf 1204243)) (node (lf 105015642841239) (lf 8043735265026314502172) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1035944469373681748) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 134705745313866) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 1035933476472012864) (lf 127554489466918) (lf 15944730714125)) (node (lf 175926223028256) (lf 123152013983784) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1103466580496564236) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 855785093397463048) (lf 3244337) (lf 3244337))) (node (node (lf 11544076420) (lf 15033172008) (lf 130857453862982) (lf 11544076420)) (node (lf 48933703852101) (lf 981894675969933364) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 137999044624410) (lf 1957999) (lf 1957999)) (node (lf 3342681) (lf 828753600296828940) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 972854491232124940) (lf 1335429)) (node (lf 26940786647049) (lf 12885426228) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 1117019159478976564) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449747505) (lf 138002265882656) (lf 7449747505) (lf 7449747505))) (node (node (lf 112710479093893) (lf 12482723851) (lf 828753600967917590) (lf 112710479093893)) (node (lf 4362477613) (lf 16643981412) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 8043735284817523802176) (lf 14698586323) (lf 14698586323)) (node (lf 141303956185305) (lf 1130534360165761072) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981046450943836164) (lf 105557411659787) (lf 15569911840) (lf 10182981046450943836164)) (node (lf 172627486793754) (lf 1035922479140667432) (lf 172627486793754) (lf 172627486793754)) (node (lf 122610245066955) (lf 137999045009434) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 7969624018563054534664) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1008922871206674443) (lf 127555160637488) (lf 4228112407)) (node (lf 5570617411) (lf 864785693166534700) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288167) (lf 1130534357749841932) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244351) (lf 1044953869933281288) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 747678904554356756) (lf 4630618117)) (node (lf 128655344107682) (lf 12214632502) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679437) (lf 9150485880549023481910) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1130507971080994852) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 15436144742) (lf 101165404782618) (lf 647215)) (node (lf 3959873587) (lf 837755296490618908) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 9150639008433912496192) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105581) (lf 1103489673596534846) (lf 2105581) (lf 2105581))) (node (node (lf 12282159251) (lf 918834388602028086) (lf 972878685588357156) (lf 12282159251)) (node (lf 1564735) (lf 864793387331960872) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 1130493675550572552) (lf 15101321423) (lf 15101321423)) (node (lf 3473693) (lf 8781316786604770230280) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 136348502524004) (lf 130854232637510) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 8634085127377715462188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030211084363) (lf 1103512760522489876) (lf 61030211084363) (lf 61030211084363)) (node (lf 3227975) (lf 8191020978444014092300) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3539321) (lf 7969732111551181389844) (lf 319495)) (node (lf 15906218125) (lf 123158187999296) (lf 15906218125) (lf 15906218125)) (node (lf 130305886822541) (lf 7379562422871689527354) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 101166210785318) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1116978477548142603) (lf 127555698114586) (lf 3288473613)) (node (lf 65425170161703) (lf 8633913981795782049820) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060287918230) (lf 981896875664425036) (lf 122060287918230) (lf 122060287918230)) (node (lf 141303889002688) (lf 1130534361507938372) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120409073885339) (lf 1008908580172857402) (lf 101166210400294) (lf 120409073885339)) (node (lf 106115691372703) (lf 954873077803057192) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101313240) (lf 137997836746760) (lf 15101313240) (lf 15101313240)) (node (lf 3309863) (lf 7453223270889304653832) (lf 3309863) (lf 3309863))) (node (node (lf 29139809902597) (lf 126454307012636) (lf 8191327250706466537534) (lf 29139809902597)) (node (lf 12027628456416746422278) (lf 954865381221548084) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742797) (lf 1130525562327777302) (lf 7315742797) (lf 7315742797)) (node (lf 3244369) (lf 747674506507845644) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109960827576452) (lf 3539327) (lf 127555698065428) (lf 109960827576452)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 954865382295502906) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 134705745018918) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 136347495235595) (lf 104465953177632) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 9150566931048665137180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 1008926170010091610) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 138003608223824) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 954873077803057163) (lf 1044957170481479718) (lf 1279038238836817932)) (node (lf 106115691421873) (lf 136347495727144) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162520133) (lf 1103473177566429196) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391797) (lf 972878683709308936) (lf 3391797) (lf 3391797))) (node (node (lf 56628540153895) (lf 16643981352) (lf 1044957173836922968) (lf 56628540153895)) (node (lf 12101460473106039078920) (lf 1008918473160097844) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449960495) (lf 1130525562596212762) (lf 7449960495) (lf 7449960495)) (node (lf 3473755) (lf 792710505600253964) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p37515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6e6f593598b2237da915c6410d6a48ac42553578dee1b529aad21110354d4e02780a4a63f4c7c3ad5351832205d4060808d269f1c44430870499271acc35785fb19254d3635d8045008e062a3abc03303c601c410186f9002e1b8c3dd83e08ddf11e423e8ee08ddb1f1406086ef0e35078e3ab875f0dc61bb437c87c303c54d2e38a80c0a693030438887150dc61ba437c87bf03c7078c038534781820f8438a934590a21efa9a1c75f10161f0a9a0c05f00c239ba99fc1bf04814cf6746933b8b224cda99cc6bb0d6e1acc32c864d06060e541b35337873a0f9a99ad21526670a1c998c02904814cbe02f86b30d5e08040df932d850e0902995c47d1d194ca698492cea64f01b40028134a64b011c03a5321a6420302991c8510e4d4c86393931f90a21c5209dc0c10e2a1ba4393813a8ef71bb43bd531b8c3e37f20f1c00907c1077e430872483b7076c0f181df17214bce02e92f2a63301b4962c0c1258a1be295dc28b25751cd641d87349c87390c69f83ef1c8d4aee35986af25754c5635986af03ee0a2c95dc1cb04813af6359838105de0d9a0fbd3151cb23af495d8e8103ee086c98d41f783ee4c6298ec2d706e2497a98ccebd259e4c6412b8e9ea63735b40229240a6334c5472c8e8103824b3c12186b30d5e0a1c120802925d6380c0419319262e03a471753198d660a1c3578241004a4aec23592bf01ae06bc786531784e2017c35980c1258e1c541b886e906ce1d6c16b8200a62b3af412d92cea5c34b843ab5313833204d2988c28b06054c3e027930d838607ca985c6e30e4a04da92fc2a724be0802965c8610ead1cc643187309d7b367c96793091c5e037496582810102090c35986b10d5e09541208e59005200b401e92eb1c0605d404587050dc61cbc75e836b01a606bc0d5843d1e1a379477d80ff0a22054275ed2cf1d7a4c2635d86b90d661abc136828726054aee96786bb0d721acc35780c5018e0dac15592bb260f09b4981c1c504814aee96786b3018a031c1b582ab1d3e0dc495d80c904861aec35b86b10d5e026c07784391e0e38bc1ca8d6d1df64b2c177805b010a3a04138821d258548e621f86b108b63bbc76f8f0700c211bc1cc83eb26063c3424085470a9248e2982c8610f754c0e2378061033a4c0606087150dd21efc1ef52ff90c61c4a97ec74503714bee07492faa5631aec35b86b325614bee0db92f981824bde9628744a5eb1acc358816aa57b1964326806500ce0c0c95e52f381fe4bc6060871525df1ba43938136a5db03bc03a52eb834e4852974c10102854b9e394883b0eb94b9609a806d25c71c94970c8610df14b7e3a3871f90c61c7a75ec3811d794b3e35986af259d4b76376875ea5b706bc0d584e6a5b3011403a52d790ee20c64348830a5ab0bc40a152d38ebe03043768718a5a31acc35892c8a59f0a1c11e41f7a59638ba0f7c1ef003e07da966c403256d4b2e0c786b30d6206440c98e031bca4b26084816ea58f0a9c0608775258b218438852c381da0a9c3ba86e30e2203042378eeea583013405252bf88f63bba95ec6b3019603341b752bb8d660314063836ea573070c10752b780c601ea95ac4c302594ace43d88438c4a1bce3798842a563031c079839506d54abe33986d3255b484c34646f790e61bdc432c8650d694aae07982b0a42b1acc358816e86d319cc90a436786d203441b3478f89e2124493843cb8cde0f2c26246f58dea1e3a948d2910f214aa633784fb0d554a9e0e681cf0cc149ee19d927aa54b19b428385af0d4d4a8e0a4817aa54319cc36a529f90aa1dfe434877e8f031ad42ab878110cd4a76341866d0db60c24355529b8f5a0dda94cc1c9005d4a5e33d86d4a52b1bdc3d383768f1321d43c4478190d22042378c78106ee1bc43d5529390e64a4643a877ca51f0b3c925c6b524961e02427c84f0c811fa642c87e8a51b014c0f8528b8d4a1592944c801102e1e62943c7e50ff321d43fc52858de21e3417252838d660cc4163823a8e7b1cf4940c8590f0149fe014802b0af949f60e98289047549ee04c8188a4f30a1c11c5277850a08ea93ac5ef08521182939c6d10c4621cc43a883ca4e31a34409c55310ae2164409526f8cf60d24171526d86620714935c287047549a603180f300e9499e031840700f549960808126a4c7049c01481f2a4c31b642dd525f8eae21843ba525d8d021ab292dc3390d9149661f88f98a4af1f0492ac83b0e51494e067802ea4a3178c927c6670b12493635a881f2497216443541c9838e07243305249890210f2923c6810d4d491624280d6a48719fc356524180c601d2402c861100948fe5d0833518dd48f603180f300f148ee031840500f148e61ef9237892a1eec43087daa46b0a0c30b44e589ca194426f52338d6a0dd443388690f5148c62f986570c9248be19e86c8a45b0cec364522b90ea2192914c2890479489e0e58238a44b199434785832447215440ec869103948862f6921f8496487635a876f108a21b290dc6570c9217cc36445338a66147423c86d0a433041c0888186a42f199433985ad0bee485634786d32427214c908c87510e5483e0888168a41b199433b869089471284251802e8bff17f42ff80c0a4170afc1a0831a842f072c1428216a41317942285207853e179c125520583fe0882346c6650d19480e246849119c5) (ReplayFast.packedGroup 6 0x1acc9818e36a7cf07149f35405887a3a423dbc8510f6d500e08092d4a8031e943e253ff84de4fea9fec38105654fee35786b304ae08f29fcc6af08d64db474093f7850618529a7d34f01814fd602793f384b64fc60e281eca7df1c4c06053eda7a60dea9f5c0f105594fa60b8817526a636229f3c6af0d66095411f53e182e206da9ebd375036d4f0e02d80db011601bc9ded3710e114ee607f8134a76b1acc9da52b980ce4ae29dac1a7275b0a041b553ab84421d9442d539da77a03029cdc66527714d3635d86b10d660074029804f27854c5e1a283749e0709f412047918d5e1acc9ed4691a7561a443c883090d5e1acc52a8a2f1e062a9295ec8770f2721a43c94f03857619ac9dc885510d24f5a721c05b01c6064c0db813510af4c8c3a447918d2201ec96893ab0d761ac432c864d0d6e1acc1ca830126d2069c0b593b5031a03c432c864d00f64b449d58301257a0a04181939d25d600a4108802b003a1ac435981a702d6191419f80690d6e1abc52a8a2f05760c743c8887510a6215c55286a90b5e29bc54e82b103c2028c1eb8e4290af19ac9dc4691a73a1abc9a68a630d220dd410f8f03145d1a4635886af151e1acc52a807b25a21adc3d487ab0f5e21a442c87b10f26215c43f831d0c6618e436a852f275a14c45528a970d2213a42b0530d80a607ca169c0c5056501ee9d5939d0d761adc1698ded00f634dc10e8def1bd60bbc6f88391269901ee1698ded00f63684031804700ea031c98b8dfd0c3e380a68fc05326190b4e03d8da105a630ee0318c3a85a734dc9f0939b27c201ec68f93ab0cb2193435786b305a60c041848a55154a28bc15d82cf0f0e1ec442f93b885a74f849f3827f0d661abc52a807b1a3e4eac9ce86590c9a0bfc6f5830904362a9451793b905764a7c16953e780f63684080939d0d764f9c6f5821b1bd2014c093818927a303c49e853e7a7560bcc6f753e58fc64f8e3d2870ea7c31acc9f0828106d606ac0d78dff1bde4eb418a53e19be24d3635786b326994f7e6f493dd81e2098c15653d984fe0aca9a9c0f104c64d4a9e9d3a70f5501ee9ee807b27b23c0e35786b314aa298c75ec3451e0501ee9ec939d0d5e1acc9ee8def062a01ec69b821f043637b46f58ebd1be24d3652a834514c501ee08a86450d5e195c031934d27a6131c2658507009601ea9a6c0630d76062c9a692eca7bb1abc51753db83960a1412053d9a75637bc1848d1f0d5e1acc52a8a2f154a4f64434885527714f6615d93d78f260c829eaca2f27a72a1408d89e0a7a3098c15853cf84fe083a9e6c68f27971ad442a886910cd4f260db92ef0e914f1e3c18765908a1d929e2c01d008a4f0e0c6816ca5f34be40dd53bd90761c5a9d5d3bd27561abc1a68a42a78303140659324a77f18546f252b984fe4ae29d5d3ab277b1abc3598a54a7771acc1c08366a7571abc9d58a42a77319cc34753b7805200740f953b58d621acc0b7816b0d7600a400e810303da098c0c653b3a5b239729d8c8770ff721a43fd53ab8cf60afc9ce86af27664ec4335831d0f221e543cd887510b21ec43be878d10fe0b3417281e10266346c94b852f0d62193435786571a0614c49d58d0ea7634ecc3578c21276a4ec43c553b5857e19ec1728133276a4a5c9d88876a76b1ac43578c110c9a195c29785312756305a9d9c67b0cca1a3c42a93b190d21e4c9c753af8cee1a3a9d6c52f0d6219343578657151e14c454b93ab89fe13829d4c2a106e94a5694a8790a74f216442b53a58e3203029d1cdf125a2374a9d0d2d11bdd1f9e43487e6a73f19ac15d82cea73b1abc4fe4c3b81e64c92617c3710d5e1acc61d8c2e98db1abc3598c3b18d94e6e1c08dee98770d343578345187530be1a48c2ea7330aec16653958d5e1acc9ca5397834e0dba9cac23f047a00a40689214a5a3069496853918d621acc9c853938d621acc01980351b1a36c49c8c103030605b29c7c2bf069a0c72439c87510e64a82958c0c525614e362428614a71712142a35317808e4c5a9c4d26706dd4e1e23d8e6ea70b1acc0d582f106dd4e0e10f8e32a7030a3c9bbc6af0c294da608192eaa66b03149604f038cd63c0a98bc0630d5e01d40648614a5ab01940d592d4a6131abc308526781a61852781c2bb26d11b8e14886e31e0601149944f038c9a1b8c98a933500c6195c03d8f03080e138a374c04924cd1b8e9bb931525b21b8c374847d1aad1ba698a92d926ee1b8c07486b30d5e0a1c11e824104864c2412d8029037e4de49759317010634da371c21d0d5e224c371860913f91b8e10e80e900be09d435780c10e221c5437186e90df21d6c03689fd000e181c1015377a6ee4c529bfc5fb17014df614386b30d5e08f41208243037e4c5a9bdc8510eb54de610c821d1a7d4dde30f8e22a66b1acc99a53758e924dc642886fca6bf017c10e935ea5b31acc96c933583560bc4143836ea5b34aec99a92d91b924dc40c98e08a6e7187c73b53358d661abc0418deb034e4cd296cc0d901ca350c03192d8a6e34aec6e4805d262a4db413a80c10e2a1ba4393936526df017409b536d88fa39ba9b5c05d02754b6607280df1a864b646c0536581ee03fc9b25369859a4a4418e536790ea1e42781c61f1e054d969758deaa6c7034c1b7536181d2039469d535f806a01b29aece730b223b82383c8630e0d)) (q (ReplayFast.packedGroup 6 0x6bc6e98dc501a603443578343277e5084a0e8dc1010609dc071818f00b61c343af880b0e320304239872988fa3b92386c277069208021a1c1fb035a3724a1081af1ba609dc06980d100b61abc1a182030b1618646f285ff8b22375a1a1c05b03f606b40d78dd3283a37046e280e3010619643268307031e034c06886bb0d6e1abc3af880b0e320d0c1c88c6d0bfe4efa1a1c1fb0ebe202c386941d035a37040418dc501c6034435786b3047a4fec12193f91ae907ee0fd83430e521dda615c47d1c351ca613b82dd18561ca4a0e8de69857086c10e94151c151dde0fd87771c292ce606886148eef07ec59c8e29068650746f38c2b0eee50746f38083031e034c06886af1c220e0470580e52826382c23f937c98570314068821d1c224ff47054b39835e3852426c869109a19023bbc34303f6034c06886af0d660d9c16b872904f2504a394c05b01fe063c97393268dfb1acc1a5c34516710d0e0fd8e08852b0d2461541fd8d621acc61b834d18c907ee14a834303f607f41a582d72776398a1a5c1fd052a0d0c0fd9365283a37ac0688e4302ea4fec6c041fd86860a540fd813301a603443578e5d2672185496c41fb835e038ca0e818f01a6016c35886af0696314439487490e96214441d86e70dfa1c9c38b877700da08740fe81fb1bda3a6404180ff0182006423b839728091dde0c7805b000a04da394cc51035e038c0c7805b037a06dc0b887770e4a1ca4430883b0df21dd438b875d1b5201b40188003000e00cc6d0818f01a6031406886af04e20a9c06082030486180c05286151b3d36a60d7821d1b433a642a78e948eef063c07181b702e21ddca0e805b1b5237a409b80f701f2368402981268eef1acc62880e3283a034402d86af043617f437c86fd10c2214439287771b5237b413882a7048608f26d4c18f01fe04da628c34b05ae038ca0e818f00b64eec6f780ff27ce38ec98585fc869750740c79427069637b46f7838127bd0d2e0c7942701c6016c07f93b91c861c940b8817510c24f7c37c85fd283e0e041a545fd80b6086c01b806c869736249a98e3a86870a54071941d031e016c1a1834b284e17f46f88e8701fe4ee4721872502e205d443093ff1b1a1be40379353006e38fa2fec34b068604cc32c864d060e0a54a0e80d301a21abc2fe86910c2a17ec70145fd831e038c13b92e50436034c068805b0d761ac435b86af010603fc9dc8e430e521c9c41d885127be1c5c3cf839101820d5430a8149284617f4628434b8686507414a80e301a237ac73380ff270e390c1a58d808687507414a80e301a24bbc6f58e67270e36041a1834b82e205cc6d4834b26694dde06980d126ed0d2e121805b27f6096c72e8e3304e6087c01b82a700da4dc43bb4343a70e3604a0e8deb052a038c0c780d100b61abc35981b706861d2c1a5883b0ef2090411e93fb038a090c72e8e33043e0a9a9c3d41d1bd6020c14a80e3031e034435786b302ea06dc3a5883b0e1608f4121803301150d0e07f808306854bbea0e80e3031e016c16e8df101fe4bbc0b893c8a5df507416e8df10106038c099818f018a016c9ff8ecb284a00c401980370072363471f8ec1014a029c9a9824308b65024763821d04e211b4963429581c604cca0e818f018a016c3598371052a0b5c1b392ef05ba37c4041938727fe3b2ca128031006600dc01c8d8d1c7e3b04053935308b65024763821d04e211b49628072a84b50746f880ff01c6063c02d806f26174c2c37c542181a21abc359933ea70f507435982d706ce0b746f880ff031e016c09b872510c21be49c393ff9d8a0fcc76553878d7650740c486b305ae0d9c09980e300b601cc10e942128114bbe1b886b3052a0b5c1b383491ccd0d0e0a792ef0e650a561b880e3283a063c06280d100b60d0c9ef8deb01064ee4392872910c220ec38286f90e2e4e1c06082951c6600dc036821f1cba0ab49ff8243284a360214ac0e3018a016c14a806d006200cc6c0942984b6029214ad41d1bd6020c1b880e3018a034414a8e5d26a60ab46c0824327f300cca125387a70e39f40d78e6706e64fe472e53dfa83a063c06280d1284e4f7c1598deca7bf063ca1393df01c6016c9dc872510c21be4a088d85283e00cc10d806ca84f038c10e827125c950960ba808aa8474f9c72c541f81a238da1a1c37106861aeca0e818927bf016c0c793df27721c9443086f9283e086c10e80d11c6e508606893faa83f038c0c780d100b64b940368271006e4fec71b53df81c650740c780d127be4b9413893fb1bd94f7ea0e80d1043a086c9ef8dec86871aeca0e818902e2038c099818f01a6016c35886af1bd6020c07f93b90e4a1ca439388611076214437c87170e66053c0a883431ce610e422d8e6f1cee39ac1f9803900dd0d0e041818f0cb219342888e7d035e0c1c7338c2f0686105c0605391806600d46c093911b5150760d4941ba5a2193432b84e6a64f034435786b3267e0802972c05b264e202c3af82010026001c972532780b61c043959326a5cf4b9c09a541988fe4afa98fd31f040d30ae35886b3068a30aaa0bc05b02711e8641d87a0a82b4f9c70254138c2a38ba97bc0c125ee06f2a08c0c501a20acaa07d3fb1ae9503623d8dd6a81711dc06054099d0e0b746e654078d660a049cb5303a6461cca97fc01901824bfc3724e378d5e) (q (ReplayFast.packedGroup 6 0x51c9c28ee10336020c737851304f6016c060858d019a1d4638a88510eb61c44430877504f607ec02d86af0d663a3410e8751048608fc01481bf04020b5c16e81431bad1d4613d82a706e6386a2c6c6af0d6608f41208243037e071438a88510eb61c44430875104f6016c6928e8d1c8e087401b81eb03d2080c10085e3057216329c2c27b0106066c02d80c10e2a21443ad87bf1afa39cc9ae8e91043a080c00b83e69afb020c02d80c10e2a21443df839d08260f7c1f98e7688270e7402d80c10e2a21443df9384828f020c02d80c10d5e1acc13e93e7277e08f41208243037e051c770871310c61b9438888610e0a020c02d8e471b2200dc20941478106016c060871310c61b9438888610e0a35f401b94131ce636041ce8146a827016c2c8821b0e1935f638988630dca1c4443087050106016c7248d7d073a00cc0a3c1470115503e0a593df1df61bbc3c8833f0eee066c041805b01821c5442887bf1dde50361ce940d07e63c1aa06c05b07bd501638a88510eb61e44740833f0eee07ec02d86af0d66508c13e821b03820904100802500520b5c16e81431bc94f7e357848527be0a361468614a7bf4afc9fc93fb27bd4ffe10e92e585ba4b929fdd3fb1dc211b477253fb88ea11bc77953f984e609dc72e53dfa57e12140cd808300b61abc060871510a21efc3ad93df0c324fde02d86af0d6639bc7468289048208740df8202a7bf121402d86af25a60e741f386198b160a2430c52bf890a1c6635793f68bff03fc16e936a8297052c2ff8f0d1dd211f404187911cfa09e42c893df0e323b3c0cd92bea7bf17fc9ef52bf8f2239f49fc8ee9257e368410e8e98a7f34fe477452bf9dd209f495f93f987e63bfa9efc0e31c514efe13e93fa955f07ec3598281155e0daa38cc08303f6016c35786b30f220a1c73e824106de09e40df81c505ae394c10d82010ebe202c38c80c1032238a22c7c5c1245516362c7858d24554ece42887bf26754e162c883e688274eec0458413028f051c00c5365a766398a91ccec51d830dac1c08eaa9b2f07ec3598e67277e0daa2ffc791029648e476993852832067404186b10d5e17fc06a826f050e09f421e8ec51cce3a1c1d1859101ca08749b28ec08bff052c91c8ed3270a07ec35985ff1b2e1ddc13a827906d639749dfc3811cc5365e35886af0d660904016843b087e071411e82430c9a19542d69419033a020c02d80c10e22218438293bb1b2e028c35785fb0c02324c0a48b0c9da74c5476952398f2248e406a826f04fa4efc9e4c0e501ce3a529dfc14b0d5e1ac49c2843d074650640ce808300b6030438888610df21b3c76fc05b1d023bbc74f8edf043a00e41f78070a47317fc3c8814b067e1ddc9c29419033a020c02d80c10e22218438286cf24714eee019808e9b2f365c6c08d911afa0fcc2c8821b1b4148e604181fb0d621abc359823d0482090c01681c50876396421f9239006e023c6cf5385a70a052c2888efb050e1b3c76353b981920aca9c2c14b0a223beca0c819d01064e1407280db1d224fec6c953878c3e3a429c2c05b0d5e1acc3c882411ce606fc0e282791c92086c9ae870c82974c9c144814a9d7311b402d839d1d714ce602d8eb987e60f820a5d3391dea3bfc774839d07e64e140a58ece955f0e0475c414b8d663bfc073808300b61abc3c882411cfa06fc0e28e53043600dc03886f910c21b8400c814b028e2aba9c2d3391dd20fcc23680e70106066c95f53778b16184295fc05b0d5e1acc3c882411cfa071413b92bf1ca54ce614493389bdf37bc060536587de368299cc6af0c2a4d94288864d0cae120c99c84e6a6cb14440ce8083264e3bcc23892d31dc14d660668240955f3bfc23684110106051435d86b926fa3a649fd8d9908ca06242228aaea6733b1c1479338a6930a3c30a5339a70a3aba99acee1264f1acc3578289048200b4358848308794c2e35792ef85121852973c483087a00b496cc28904814b4e02d86af0d66387c77980e30f220a2412083f31ce6071413b8e49257f030410d80371bdf1c549b880708e371c6c0604dd39bbe14446ed4dc98986142a09bc05b026d370606280d1056136a69b887de9b43016c9a44c518dda0f920fdc79103f51bbe3778eef08ea3bea1a1c711018107ee06980d10d5e18540fd81ab06861dde3bb827904f6399a3bbce8104ee3b4a1a1c777068650740c780d100b61abc3598c511d02380c78692bf0106030438888610df209040e285fd1cb131463bb834318a239f4a0e8dff0106063c06980d100b61ac435786b3048200b40df81c5087a394c77a821b08f21c342c88ee898a31ddc0fd81ab18a236846d486cf1ccd36a606894211b52087410d8e369b5311fc0c7805b010618043864da183f606aca0e86cf1be1314623f8777283a31446f5941d031e034402d86af0d6609049fd93e7037e35e46f4808104364d643864c5183f606ac62886cf1c29314623f8777031e016c04180c10e22218438281fb03561b3c04180d10d5e1acc11e93fb04864fe46c64c37887a00b4120477781a217fe07180e501b6382c9fd8d7a83f70d0c0fd941d031e034402d86af0d6637046e48ddf01065084a068241038a371c10d93771bca09e42ff870d01ca036ca078dcc8e1b4b4c101434383f606b46e48343043a086c6e693e71b8d0d0e0fd81ad1b92) (ReplayFast.packedGroup 6 0xa040fd836b0702051c04187bd10c61f2c20c8445277e3622146c28d1d960a342ff846b0e323b9423e8f068bff066c146808300b617fc64287190eee030438a88510f7e3c1c6cb8e6f0bfe0a34642819b0106016c0fd87190eee030438a88510f7e3c1c6cb871110c21d1437c86b10a8e152470d81b90bfa05c40ba8e4726a63642642c1470d62195432686af090a34947728da11ced17fe2ff871926fe066c041805b0bfe1c643bb80c1028e1ac432a864d0d5e16b49ae94050e27164468345ff8bfe1ddc9ae86550c9a16b49bf819b0106016c060871510a21d6c06a81470d621abc35987130b2232141a68ee1a67e0822389c19b0106016ca0280c08bff03540cd828d0106016c2418ef31cee3b941ce827701821c5442887bf07ce16363579376851b1c4c2ff8e67051a051c2c687191da63b1435886550c9a1abc6d0c5910b5a341e2fd8d068b1b051c041848509023b147698ec70b220e742c68eb89b1b1ef46bec8630f9517fe2ff871388d611bc23987191ddd17fe14687130e321ddc2ff4c5184fa035a2ffc6b103f61c64041819b00b6030438a88510f7e2d2438888610fb6151c2a486af1cde17fc6eb84d51dce0ff424a843f1b1a10e47704b4980b60fcc5a4471383360a34041805b090a12043bb80c10e2a21443df87131cde35f473947138106066c02d80c10e26218c3e5871110c21c1424080d5028e1abc3598c5107e648e47704c518106066c02d80c10e26218c3e5871110c21be42428481028e36847708d8d18a210626d0c0830336016c060871510a21efca02859127ce368475c821b1c910a3614692d31d894f8e2388ee8a5a74b4c146871926b94e1e02d80c10e22218437c8071000e1c32969c28d1d8a0a3402d814725a64d729bfce7d0d9e3a02680c5fb1a014d7677486cf1ddd4b4e0cd846b01aa020c35786b309063b84737827701821c44389886110c61c143e592399b1a106400493bf047a3644121808e9b1b11149df8d9098a3016c004807104364f9c723428d8106016c23783f3051a1c643bb8d8d1d9e06746284d8d851a1c643bb83f308de020c02d819b18a3030438a88510f7e2d261ef83e5072e0e74a17935d1df50a361f9846f0106016c1468ecf1cce06745a48ed30eee16446284b4981aa11bc0a380830d5e120c763839d0b1a1f169bb8eb88b1b1ef443187cb083211149df8d8c851b11bc041805b03360a343bb80c10e2a21443df871110c21be41f9846f0867016c5a4428d8906066c06a83f308de020c02d86af0d660534060827725a60e749df823d07be360412187c5088a4f8c9dd414d80b61c5442887bf07be066c041839d25a5051ea108147029a3b920a5d3811da5051e3c8814d029607ec0a3858d08663b4c146937f19271ac42a386590c9a1adc359828106d60dbc2b2838109aa0c0a146c14d0b1a3b120a6c58d051a053495d8eca98f30304388871510c2214437c87bf169301bc00483de829b0a3464981470b1a020c02d86550c9a1acc2198ed30b5a11f46cb87510f7e214438a80c1032205347058e090b2208745a44433828e4c2a146cc93028e1634219828d28563b4a219c3f308de324c358814b03f6051c2a385490b1a020c02d930b1da61d4463c814d01824e1c2194c798c9a19542d68c7899271e440a3858d0106016c38c8ed308fa324c91c8d970f7e214438a80c10322388a6cbc47d00b6365c1cb839d285e4d749ef83e4a85f1ac4357843ca47309e473b4d9788fa016c1f385911ced324e2c681470e323b4c91c942f00b6051c0a586b103f6151c2a4858d0e323b4c1f99239086611f432686550b5a020c6cb8c92a85f1ac435786b326ba508e21e802d1e0510ce23e86b10d5e1c4438a886110a21f6c3df849507be0f9421f839708664d7291cc3f30b1a051c38c8ed308fa193432a85ad0106016c1ce83df0f7e214438a94231b2f0534060826f04f2365a0a3c58d0296121476981471dca48e49bfc61f1d1948e60fd80d50d66163491c81478b1a052c2428ed30caa193435781471d9650bc74a92bb1cee16b42c8821d26fd50be0fd80d50d6616340a38ecb285b0dac1c08eb2a8574aeca12c61f1d0d508e3008c92a70f1c5442887bf1afb0fcc02d8d7c9cd7030438a88510f7e0fcc6bec39d07bd051e3c8814b090a051c2c68ed3090211ac32a864d0b5a31dc0a68c799926164430f8e5c98ef1d446be93868ea309d413c8e5c828f1e442c6814b090a3b4c24086550c9a16b43a88e6b18ee4efc0a381911af531de35c8087088a119435786b318f2181c63b475188d6020c0a6814928461d449df81478b1a052c2428ed3090211ac0a38d80a84716340a584851da612042358e73028f09e40a3475180660e74222808d0e1221443df87508b1b1634a10c0e301b60394a0e8e0aa83f019c13f80d6a83b4efc6bd4ed987ea0fbc76c541987f21252a0ac073281f4dd40de428d8d5e0a322ffc19b010617fa9efc3f31de54e1606480d5056139ae9ae8c929a4b1214783475180b634922c6c19b0296020c2c68751264e39ac77784731dc939ae23e846f1e0d1d4635884810d5e10f41d18397004e00b419f805b0d661e4499382410eee09f406087110e2a218442886f90f7e3b7c73587511cdd39ae02d83df07ce0fbc2c88e6a8b1b052c9ef86ef0f221632692c3f307bd1636a07827b0336)))) (q (q (ReplayFast.packedGroup 6 0x4b4414a875f1d190a563a88777051a104c64292d10cb2193418381470d220a543ba8479082e1f2a14ad3950486021435886b303f605bc07b92f502e24f24968805b01821c4438a886110a21c1437c87271a022d2414a939101163604036825b27050a56042805b01821c54428875b0e2221843828243028e1a4410e92c70bf20a543868207082a001c0e082dd011e371c12d8d749693016c6e68c771cb9104e3c884128f870dcc0db44138ea20a343bb8b4925a21d5c14687510eee2d2435886b303f605bc01486590c9a4b4418393c90dde195c6498d790a8e138c27e87c307e64f7c7838e77010a104a6bcc751051a1ddca0d8b4899271abc35980d504812d2637781471c0637ec6f58b49032a379a5a4c085028e37b40728412946f4b946eb4849833e4b923afce7327fe376a3abc19f032a37123a8d30b051a1214a0d8147090a1ca4a10846b00b637b46fd8dfd1bee09cc0428e6a851b0a3413e8b48851b1e44146875103f61d5c642428d8ea21ac435786b328461d440fd828d0eee1d5c3af47c38d6628dc1a68a468ebf1bbc0a3805b1c0637ac6fd8591073a4f9c1f38de90f86070410d880b0ebe080a3abc27d0d761ac43598c928ea31d5c06a814703f61ac435786b30ea237f23abc75701aa2122680c05b1bca31dc7404c85828e37da3abc0d5051a07ec35886af0d661d443ab4c7785ba04d23abc791028e380c13d83f301ce11ac6f58591028e016c9f393bf1bd235e410d87568f8b051c70186cf1bfd0a360a381fb0d761ac4359828328420a346f88ecb25ea05bc0118103190a051c6f8939300b611ac2418ec71d8a0e7463b428d8d5e0a0c30a81470c9a195c2428d01051a1f146fe4d01850621223e2d2d109cd0a363c8848305061f1414181fb0d621abc3598751028e1214394846b28420a0c3578deb04ee0a32649d2f502de008c0818c8581ae03c40c64c7787e634040374b75a60a1be25a4c14703f61ac435786b30ea237c2424c14703f61ac435786b30ea237da3e2c14703f61ac435786b31bf61d46998816e8e53067c0d18ddf25a237fa146d37703ef016c04286ed1d71053642487b10f5e0dea0a3c14701ca038c705814701b6038ca0e4147828e0a340fb814d0ea24c5495d877526da08743e241fd852a07f20a6c1f7029a0a340a387510eea1ca43e5c6bb0d621adc76987911d020e44717821d06e62d423bad32b1d3d1d460fb871388d64c2a0fbc28d028e1d443898775262a4aec0fb87c58d621abc2fd8b748eeb1d440a68713051e07ec359836f05ae0dac1b8805b0d5e1e4496782411cee090c0df821d04e2497a389c7910e263b143898e6f0e262d24041805b0f8a1ddc3a88147043a1dd43008eee8eeb030438888610eea1abc35987cb0e1a0b5c0df8295047e090c1534713828e05343e2864d0caa16b435886af1cee1c4c7834b498336064470a47c58ea2053435786b31cee3b2c13b8289048208f40cd81bf04862d223a8c28d1d2a05360a6847308de11b499a8eee83ef08749b2414d8ea207dc0a687c49693020c02d80c10e2a21443ad8147043a4b1c10082d705291f1630f8eee8ea30a340a68e8c83ef05340fd86b303ee0a3c1b7875105de3aaa3a8c28d1d1a4e0404184851cde3ba410e819d26f907de3c8814d26160a34041805b0d5e035424285ff1cde3b1413b80c10e2a21443ad937727ed053614681470d62195432686af0ea2053495d81f70b5a187c3898e5c829b1e441468751029a020c02d87770f8a03040cd94251da51f1638a88510f7e2d223ddce9f0d9e3a623a8d30b029b1e441f9828d029a1d443dd819b1da6187c74380d500b6397471b8c850b22086c0f147bb851a05343dd87518eee1d440fb47bb8d721aec14686af01aa1acc0a6823d04820714136802d0106016c06087110e2a218442886f90f7e1eec3e28c77281a3bea3e2c6b10d5e10ec22d861f1dbd1eee72e8e371d3e0704a09414d81aa0a340fd805b0d6612140a680bb033a17fc73e8e9906d60dbc10e837105ae035435786b3048208f40df824324bd053635980d5029a120c1f9828d0106016c3578241038a324c6c482711ce638cc01b821f00e21be443087bb0f89362606a828d00b639747488e37073a00dc10d8d0780e2340637c88610f760f7a649c6af01aa1acc0fd836b06e208f4121848300b6030438a88510f7e1d6c6429309258e162c10e8eb91ce532160fd80d50d660dbc16b8e5d1c6e086c997414d890603541f9828d0106016c35786b3048207140a68e671d0e38fc138821d006e37ba0a6c3f3051a020c02d93f9029a0302557c85703790a363c8828c8bff066c0ce8ece851b07ec14685ff08d62abc38c872926292abe235846f19264f8a2ffc5ff051a1acc14081fb285917fe2ff828d03f6324c140833f0d5e2abc30a8ed28bff17fc14686b3050207ec7604aaf9a021adc2b18c85155d34060fd82810d660dac1c08e10990b051c35886af0a9e34022ffc28d03f60a04359836b070217fc0c88e108bff17fc14693150d660a040fd836b0702398c0fd828d05021acc1b782d706d60e041b8808300b609e42c880c10f961c4410d88611c2238ec3a293e9036d17fe0fd828d05021acc1b583810bfe3aca3e5d31f018117fe14686b3050207ec1b583811d560a3424186b3050207ec1b583810b1a3abc1ce8eb90d66) (ReplayFast.packedGroup 6 0x11b4060871510a21d6c77082830b1901de3c88076828f00b41ed407b809249a203bc0771bf6104c6f893f91bda379c03d81471c064c6c6f641479be237ac0a384751bed051e074819500be0214060871510a21efc24286af0c1e162c99b8df680f7104c03b8df10d6e1aec1c88ded1bce0dcc6ff8de7015e34dc0318dfb00f61ac435b86b91bfa158c2a78ca9082a32640a5846480ef01dc2098ec7028e06fa11ec67b245506fe7698e870c3e3b2a0a3cea51cce06fc0a341fd80c6012403c41bf890a1adc35d83910d5e2ce435886590c9a1adc2a3856509fe13541838312828f38540c880831d0e03a402f82711d9e11dc06087171076202428881471d9501de0df84130d76196432686b7072201dc0fe8e911df6387c1b986cb1dea06b4183860883fb01dc06886b70d76104c1c881bf0cb2193435786b3051a06b4183823d052a096c0fe8e091a42382c7178dc51c0a0b7410c86fd063107f612186590c9a0c1c0fe93f90336020c289837301d231b420b85ff0c1317ec63645ff9d02396402f8219258d144e32c864d060e39746918e9f28120c642fd8c2e863307f428986b3063231b2146c413037e0a343dd40778d6e1aec2098391037e4fe40cd8083015e1ac42ff8d5b1ce63a4477d8e1f00be0dcc07486cb1dea182402280ef00ee11ac39446099d22387c07480830d761ac43578d9303120a540ba80d515d6151c304854925f11b2e3678efa8bff1adc35d8413072206fc2ff828d0d961c6405786ef1a750c662e085bf0632308a38cd3f90e324dcc740471981d20dcc0cd80830d621adc38c84790e4e011407780770e53017c35786b301aa08f4121825b0c3e4b1c10c8e4c8e4f066c04180e900be11e4060871510a21efc057933b1aad1c661b9819b010602bc35886b71ada0114077871900ef151c03b85648e33017c35786b301aa349411e824304b64b0c10c8e588d974fe40cd80830d761ac40c4829501aa151c2a486cb1c1238bc6158d7b00be037c060871510a21efc99d8e1a8d97066c041837301d21c646c0817511a61b2a38cc19b0106017c36581751b3e11e4060871527663642365c6b10d5e1c9a146c413037e0a343778718851b1adc35d839103120a3471786cf1c510a3635886af0d660dcc36586cf1a4e36640ba8ae315aa0a3457546cb8d623c346cf851102ea2b8a2ffd3f91cba382c3ba8e9f0e52017c0cd80831b0a0374060871510a21efc99e42958d761ae435786b3260e08f20dfc6b305121abc12081c5047a090c20993f90336020c0df8e731d22392470f805f04320dcc0748713258d06fe20986af0512499c35c86bb0d5e0a24359823d0482071413681bf0052009412193f90336020c0578713052a121406b80ef0eae351a14ac6b70d760e4435887510ac64d0414a8e771c1217fc73e42958106066c9fc86cb0e2a21443ad86b70d760e4432c864d0ebe0c1c0fe8511052a394c10c82008ebf020c0cd93f90d961c54428875b0d5e4ddc10482d702851d5e0578d431a764d849bc805f06e64b1a3a8c6b10d6e1acc7058e990a22158c74a854f19520d14641407780c601da394c0af0dde351a393c1bb15d62b8c3a5841727391c9638b80c08ddf011403192ec80ef13f403b46cb8d963a547118eff01d2502a365c46d018203b40758e0a8bff0dcc288854f1951104e20980af0bfe34da209c413015e353c2ffc0f30d661abc13e86910481104e041819b08250c6618c86cb2455104e20986ef26821acc357827d048208f412193bf27ce17fc07986908e3302bc6b687118d9e3592209c6b30d5e09f412080af0e32032420986911a6d104e38c80c90d661abc13e8241015e104c3488d4e8827020c20986af04fa1acc11e824304824efc9f393410e324fec06486910bff02bc2ff8d5a8d23009400f80748bff02bc6a18d5f1a7e34ac13b803d088a03842fcd34f011d104e2098df1257e1ca2209d2bf0bfd0a562888dd305ba39f2146c3190a261b2c2e085bf245507ee0578d3b01d6357a03fc04b00fd052e02292ec828f153c29b40af8f220a340fd86b10d5e1acc057933302dd02be14a814b015e02ec146814703f6016c35786b31bd637b410e92cf050e0904121836b06de06fc98e414ba8421e440a581fb0d621abc35985f902de00ac21e80d5082517e60a58295051a051c32a864d1bd637dc6f6821d264e4c542d6847d0b2223ec9be414b8f220a3432c864d029617e496893c9276a501c1c083028bf3038c0a38de68297052c146828708271ac435981fb02de00a4357824082970a54146833f028e37b46fd8deb082611ac23c814a882708740a38dfb010a4df41464295851a051c0fd86590c9a1acc140836b06de0e049d08302851b0a5414687911ccd0a360a3829527460a340c98e14851b0a3414a8e87028e4e8c6f886b10d6607ec0b781031b624f249af86f910c21c9407b8136852b1e4414a828d028e016c20980af017a1ca4240942f0eae0e5c1d192d109aa37cc6f68df71bd63b6401c821d1a0d104e14693f9028e104c7468df71cde0394968821d146d104e14682950d5e1ac40fd864d0d66195c20992d102de00ac21e848109cd104e9fc9327028e016c7018ded1bd64d6c23e80e5043a104ca1783a31be60fbc9c381e3001e080a209c4810f890a563c88413190a4b443ab828d0ea2104c3bb8c852792)) (q (ReplayFast.packedGroup 6 0xcb49cb4e998fae1cfa74ac08508f20d0a748d27b01ad3a3636384609d0f01440534e81887210f41d184689cfb1c1c3de4e7781ce036c0728ffe9ce70f84737cb7500e139ae0ef87049ccf05e40454e5d84e60dcc1aa4e598ae6175a729c03907de0f84726cb7500dd392681485912035391e02280a69c7f150c71dc4a50a4d38de0d2810902cd38ce2f984669c5f14849074d358192031c69a85730c2936860458da1037138a60798e23809648ea70fc4d10a4d386e0d281429c2b067c16e81349c23129429c85269c17038401f844d011d382637c80709c0b00dc03846cb8af61b2a6ffc57d0cc137f613286c89be74b841014df1893a13126f6d2e1040136466c882049bd30c5c1b74de788e20d0a1c3c3870d91379601983f9089a01bc6efd3bd0119376e0d681429baf0a0c1584dd386b6035a6e6c1af1b2d371e27c849d079537162a884949b630e641ef4da18e0e1d1a6cfcc2b07b136662428d349b2f0a3c9224d91a6860f926c4c7210e1136162b985a89b034dd40dc4d7b85760c6a6bcc44d011935d620292b69adb130c1ec4d69805a07ca6b2c2cd0efe1ea41ba4d5f8aa206e26adc1c903e509ae35285ba84d309ac13486c887070e0c18a4d578b1616e26a9c3830d91353e9b3886498ef31dc37c4d4b805a0f5a6a1c3430e361be4a008d429a8f0ff40394d4380e234fe00483de90af15340dc885726dd34ee1a192fc9a6f12cc08f4d35851e185a698d36f26060542695c02503d9349e062836e9a4b4dc40384d2380924902690c2d70615341e1cc83e08e2b06ac38a4d01833203fc9b74ca98f5e1ad264cc5e30fe5324e3ed8494990b17bc3644c8381161c249b8806c98ef077c09b4c6da6464dba617c6b50f5e0dda615c3a7074a19825a4c04f04d6117c0544b39833a0d0a47dc06d25c623ea575c28f06d92b5637b86d0946f011c9204875902a154a438c7d910d51d763ae9255026921be3448306860b1a2417f42fd85fa194c18246fd80b61bf22fcc0810bf11c3602f870c90db03749a841f788ea07da0f1c06103c521a6073941890cf02049e148638cda4972430c05324c52166359926c8827064c2094137832604da428c193284d213e2379338908b02049dd483b87fa4962038c05b00e101b602d806c80df016c037407380b601ca2c2c6670b09161e3338586829f020c0a7420180be0802047c081011d0546041815082a7020c0a943e380c20f8a1f0c06107c1022e040808a8837021420d43df80c20f7a1f3c06107cd0f9603083e4840b017c102420980be0822101c05f0405081e02f82068273017409c413580ba04d220cc08508310236040808c812302040484835891e4822168c66b05a10b3e33582ce85ab19ac16a44bb8cd212ea25cc669097112de33484b6859b19ac166441d810a1072347c6650d1d1a4e3328692896b19a425a45898cce16222c0c6670b01160e3338582882f19b420b482f80ca4c92415c859109d207e42c882a8f1b21643c6481790b2207a3f9c86910cd1f4e43487d28ed721a43b5473b90d21cea373c8510dcd1f2642887f28e432144390434390c20d0a370c8610dc11ec643087c88f5f1ec43d7479b8f621e6a3c3c7b10f0d1dce3d887728ecf1ec43b347438f621d0a40ac8171029200640b88008fdb205c3f647d9902e1f623a0c8170e8120b64228834904f211441647d7908a1f5a3e3c8450f8d208642288208c8321d4320480d90ea20ba405c875104d1e963d2880c8fef1e943fb47e38f4a1f8a3dcc7a50f711d564058754901320ec40447f590761fd23a5c83b0e951b9643186e48f6b218c3da475390c61d4a35ac8710d6921ae43786b490cf219c35a484b90da1ad2375c86b0d691906425864080331bac00c46e78dce0062372c6e500311b8637080188e2f038c02d871691f703fc02e93128e23064438848d380ce4f3a3e7c66b27311f2e33f92a48f8b1a0495447bf8cda490a3ddc0572475083e033820e8427019c109421180ce084210ac06704290cc635983308d4f19b435344c78cde131a294c6b10a5114ae358852a8a5b1ac429645278d62149a0a1c065028501f6031807c899b19bc26644c98cde1322262c66f0989132e33784ca8baf1abc2eb407980c601e2354c66d0d511ab633686ac8d5719b4355421780ce085a057c0af1ad91e8e0578d5e8eef02bc6ab4775815e354a3b7c0af1a8d1d7e0578d428eb702bc69f4757815e34ea3a8c0af1a691cbe0578d308e5302bc69b4727815e35a238cc1c903e91c5e9eb806c8e2b01949744711810603ec0b9814e8dfb15441fe94148d9715e401746098dbe1b222ffc7830b1b21143b7451381ca4d7a20bc501248d0e4e2a384a50a590e2e40587a285a70e4c360838a83f71e943e740c1851a01d4359828107020b4c1b5407790c21cba03ac077018201d414641bf8102037c122803d011503063c8807725a2196432683070d6e1aec0608391061501d620b81fb00c61aec03a92ed018a06fa20bc10327824852209c0f902690c6607882b2852b00ac1ed40c18f220302146c0af1a95030603b80c1015e0a346a740c180ee0304146d26903f7011c35d86b10d664f120dfc18d25e9052e0f0922481834b4405786af0d66350c6ad8d3b1a6a09dc0ca82dd018235b413e8241005248540d487108183021402f80af0d5e1acc1418d5f03f6) (q (ReplayFast.packedGroup 6 0x2264a7e88a30612226c15c867b00c6227494b887710f21dfc3c682cd05c6086c7bac2191ee9227619f834d29e22272a7ec89100ce01941b8830b29fa0cfc1a2830705822272a7ec06705420dd43d392110daa1b5c33c85f70b5622fa9c9c33d272553ee0af8186a9f31dfc16754f789f60f62a7ac1ff117d53ce06680c3056553c61998390a9df511c9cf54ed843a086c89654eb914e22d445d9267115953a610d8f9ca277018c7bd821b2275526600d802503e5499ea4c9266a9cf101c03e54e5a482007c10744338dfe1f041f984329cbb065472e470d84e21c320f1c1e30405538e0878105030d5386120823b29bf0b04a6ec3350661536e1cc83ed07bd53660e082790405535e262812c9a4b125469287dea98f0114a6352cd80964b32a6ac45b29a70e8c21a45218a4205baa68d2a7041d533e19b86c882a714440a954cd894e0eac33054cb803e049aa64c0c3074601540174d31833203fc0b98d30a98f03bc03c54c589fa1572a61c33d298306240c6810302dd52fe24185cf075610daa5ec84b105a170aa5dc82d0ffd52e651589dd296f046c54054b5911622b408d8898a967215440e8580a9631acc19986c8a95f1274a56c6890cc152862f494a0a4b71b7492d54ab808e4adaa54c63d05a1529e1dc94a58ad61602a25c6370c72512aa51c4a509cd52861db8580a93b176c298949d0c7618dc2e1949fa5ae1b42a4ec5310bb64e7428a549b8bc6078416887830f0a20843f685830c7612daa4cc5e309d60ee498e5497907e18aaa4ac42908cd524e3ec8822a923212c3eb8458a91f1a2426e531fa502205c98f82ce8a2b14c428a548d90e220d214ac01d0529522e2f581dd0536094aa44c34906ed515e3359456a90f3d8ca42d15d07de457aa41c8171081520636d8416a8ff19fca3ec6db0d5137ce6f98070a8f707742c45479891a188aa3bc5010d5551d62489432a8e74f5c2aa547189fe1aaaa37d2110da551b63f684b4a8d704b40c5546990aa519e3bf939ea8cb0b3c3c3885f0d19518e28184c4a8c320843c1545f85720b3aa2ec1150315516e34284e2a8b340f40ba8faaa67f4cfc35a5457a4961f3aa2ac8550efe1f3aa29c665279951462b58582a89f13dc2b2544d893212daa25c4b728930b3ca23c7870fdd511624f852c8b2f165c330543390961bcc3115285905a1e5a421c8431095411642588210b0140d677485c48c4f212c37986269fc73f8c81a42e58cee0b927f1d433208a05dc7f150c1a50a21e281ad0352181510e2f2886aa86b1e1ca1a42e585ca1a3437a885ea8830aec947543f8a62145aa1ec4a50a5950ee019806f277a2112a1cc6c703111aae34086aa9faf05e40b98fd6a48f491c3755437a66a12d2a1ac85f0d1d40d681a81791f9d50ce0b981751f6550c6142942d83960842a15d2e302692d8e13f942296bf2dbc5b183b716bd509e0e8942583a61982a11c1c304210e961d2849d07b51b8602f81c10dc111e623c839d0b220f9aa10c59107c95076783843ca83703c412b80a8a833069c1968166a82b19e4369541384fa0ac2a06c5e3270d21ce4398852a817126428b540980ca1392a03c56b0b0d501622284411f694ffe9e5920ca7f70a7c91953f98c4a4fde379885a9c9b39341ef53e98db21a0427f830b0d5539be23783f31cde0f929f3c033088a02329f1c05302591c2e39a870b01194f7e9de808aa7af20544354d37808234da9e7c28701ad4f2625984f2a78b03e407f8fa6a7870a041b653c1821e05ba9dfc7a906ed4bc602e92f0a777015c0f953b580ae00ba9d9c5750d0e19829d1c0c9018e1852990c193264204e29d0c32d24f14e76400887d0ffe20b42fd85c3273318d4368539789ee13f41ea42b581e202a2157c2b5018e0aba3d5d2810f55484e1a6920d24261b529c9c0a303194e463008624a70f15a42c153838b264e06405881aa6ff205443e537d8db61b22098c10302cd04ae098801d02554dde2fd86d2a6e70ebc22b536d8bc621929b2c3450d6a1e6c18f535f893e0f2a9aec82d25754d6e143836ca6a7127c262535189f64caa9a7c66910954d06282932aa67f1d0c0bf533d8b6a1a9a99dc3b7091a3b7c936845287bb19ac42543d387a600841ee533990961bcc315533785721e1c16653358fda21aa999c6d9266314e42b0532f8a621552995c49f098d4c962ee8edea63f18f42c0531d8fce20742c0863b09694c6e1dd8456a62b127427b84c6a577176c95d5313893e132a985c345063d4c262f286eaa60f1794767530382be062a2e3c5e110ca20342e352fd8d12139a97cc68906014bd615c834905c94bb6425882d0b914ba624e84c6a5a710a470852c38f2a4afe940939ea57717ec2e352a9867e0cc2952c4290a4d49b640687d0a4cf20442a9526382be14a292fc5310a3149763f6885d0d19496604180851d5612643fe92478fd212da922c28706d5490e42a868ca477123c91cc5e508a948261d785809fff04942654f0d82be3c1e25285289dff0cd43644efba7a60dda77ac4f70ac13bce14f824e9ddf046c0bf4ee9905a212a773c8010a350c8643282bb26ce0c82772c2bb06413b860e2823a9d9f02140408ece9dbf02147604ed9a74e20ca769d3cb0d193b3e24784549d97020c04081b502f93b1e3fe8ec5a74e1a32760c56b0b913abe36e86c89d57126428d4e9f850e) (ReplayFast.packedGroup 6 0x553aab5c0cf019a185aaa7c0631f324fde7c883eb1f393d36a0c8f4ca56b1a142d44885a7ee188a25fc06500c609ac7a442e1a56a0fe4442954f05c214bc1f491b9210e12fc8f94d819b0201b225fc6a500ca008c00d812d097e16e434284e6aad3091404752b5910a2274aa783e9236209ac8f4508990b61a4a79fd36f1e7714dc3d2872c910b0fcc1f7889d210a0b84297908907e60fbc44e954f07d201948d986a51e7e142c25f84e70d0a3cea16dc05901c62204463888505b53cee3528f3a9e7f3cfcaa7508987e60fbc8f6889daa9e008c00d92b521122274aa795632125559ea79838787120e1a844d08907e622740318f3d2acb558caa75089913a553c844908b2ac71a9479955618f4a14daaafc1c1040155761c094f2a1134224aa7555b80ca556632d864f09cd555e300834928295556065802302de0cdc0b455538f0e0b5244ed54f00c622742618f2f20f60fcc83e489daa9e2274844907c913b554c03183f31139554eaa7908920f5227644e8f2eaaa3197c32984e6aa9f0b842979408aa9b1a3caa5d29f059d552606680cb0dba0db216dc2db255d550636e8560a7fb55049fe83f52a8f0fcc8e153fda37647ee1fe91b890933b8c1fc8ed490270fd41f991fa85c30b8440993fd10921592aa2c5eb03ca0b54a9dd4610b114666148821d2251212636e8849233a53cc8cb83fd2331467636e83f307ea53cc8ce484980ce21241f983f522f223f636e80cd0196019488e90b710a20b5c16e836d23b121267398271043a54ec07288490db2550c47e553b80ca42cc1fe90b085c34ff417083e900c65514a9d8f98aa8b018c1f495452a763e7aaa2c06307d20fc4a9d8f9caa8721cc9cd553baa762272aa0c0631ef63dfc1f88f7caa7f3d3c19a81668e1b0864386553d867a0cdc11c5435a86a517aa9dd5332a1616c2a9cc027003619bc1ec5521819a030c158550f82be0b0419853fd85c23cfc4095175a20e0fcc88150898986227279fc4f711393cee1f485b89e7307844954f3387d216ea798c639059d3c9e42a877f28bd3c8e16e91d49ce7019c8ba950f22e5355e8f983fd23e90b861708813902622d2170c2e100c63cd484383fd07f24224845907b0d4a231c98a88ad273621543f384ba85c30b844098d5707e639cca4c905c9ce7019c836821b11e9355e1f482e107de0fcc98a951721090b8603182e1101e13fc79c83ed1aae3cca170c0631e76204c03182e107da3ccc45a8d5787d234b698a951685c3018c1f48f39099e134c17093151e6e545ca9042e180c60fa44dc8f371ce611bc6968f231aae221c17089b29e47018c0758f269a5b01940318f2303263c9a170c0631e5e3cc40338f2b00ca3c8c6968d2f0e5e016416d82e11e7e0adc2cb4f3180c6019c79580cd018609dc1388f3127fa3cb2170d34b268a0f9c00a83a1073e4dac170953685b7164413c934b268a0f9c00a83a1073e4dac17082db2a6f1a343208852aa6b1f049a29255269600349b748138a92204aa98c56b0bba160a6e4c693118d204e4098dc8a297196c32784e29eeb3dd47b44dc980c612441f4880f0b763e724e1c5230a8d204e24883e9101e019ca9888131b92270ca9a83ef229645c2436c08310d954d603391732297086c44849c3aa62124401289c307de4c348a349c3aa62204c1f4880f1b9212448a29531004a4c32409c49113860fd4409914aaa0715a42c0514b93860fd4a988491101e019c0129179261a452c10d88fc9387203ca9a953709e213ac4e189a32a1224d4338868912a2517ca81877caa6f12448f855358922203c8f884f109d6268ca99c6852a1154c62489531212516ae3bf82d48b4f16ac32785a6aa630fa440785ba9027204c34950c587de46ca6c4c1791b113f4e7e990c502ee3f9a7e9c17902e63f4aa97c6730da154b621485d684cb0994156552b85ba09dc99055298be6028c2345527868a4a82a92c33706d551a61ce8418a5e70664979488580b20b7413b888526413d2e42a8f258efe0b3278ad4690d253c4e7898f271e2205d47924f139e263c540bb8f4a9e2705e40b98f129b1302346c4811eaa47546c7bd4e7380c63cf2003c017000e39caa7fd52329fd53ee19b94faaa471404453547b8bd651ea407d4ff101e1404a8988a6aa435484840c3f307f24202a90c0632a3f3cd41f58f32aa3b1764364551b87e60fe48d855198df24c141ef4e7d9cfa0232a8bc02700360f62a8ac5e328e551f6341830928f9544e24888b4aa2312d42f193349acb0ae46b2515785420dea729c3991ca544a603380631eca44a410f9156aa1f019c03183f107fa3d9249dc2a1127521d6a3082cc908f21d44235505819e032c0329504aa1b0cfc183550b8d0254260329507893a138aa82c4e3094a151a4a2c945136607fc47a54f5912253d444d480f901e53fea0480cf019601942a3868129d7129427148a38db61aaa3aec75d04112276011801b0259203e44e84e9116a19e4407489d913a1a7c35284e9117e16bc3e294ea913b2274a8288a30d0251f2451c89b116a13a4451834929fe4a5aa82c0cd0196019c03282fd0d060c0ca3e82c106d5203e2a9880f2a074844a80c6010da1227645a869d0d4613a444e94fd11460c2444d867b2a0253fc368550180ce17dc2d58601117d53fe43a887ca9fb0dc4a7954f186ea1ebc43f489d9122))))) (q (q (q (ReplayFast.packedGroup 6 0x124419288b48e1b0704386455b822a4c52289c3870629121e9eb855887ab148c0b4405987aa03f402c83f307ea019c8bc856501fa0fcc1fa88fd23390f56170805901fa0fcc1f783f5022a0fa48f595170277019427280cf0196121a02cc2e1022a01641ea813a890f4cac2a343d581fa01641f683f100c60c9c7c5413b80ca1394974852f101e267427584ef1371016607e806300b211bc7cd405980c60b847ac80671ece0b9402c82d705ba3e140318f9b092222d4aa4856480b322040c9806301f20334061805907aa04ec06e80e91e3e3dcc12b82b087ab019c0318f6704e209dc7b9955d1f090ec61bd8559102a1eb2193c2e107d20c9608a8d2c85cb0b940318f7d01fa11bc17080651e8203e47a98881032603ac2488c6d00c601947a0819300ce3d8c02c80230e924d2c0dc827702e205cc7a68f7685cb0b94035889085cb03f41f9806705ca458c2fe949922790b9617080650df2077c07e83f3220e42ac133c19304cb03e49b7426183424dba100c29f06f507b68f483f923e503f619282e101fa440c0f690fb040254841338e1900c61ddcab3420180ca426c07c806721ea00d41f48059004e006c7f3808101b60804130870901160234121843f1a5643bc2fe81c10df61b9438f83b1023e445425783d484c30804032909b01f200d41f48721023e12bca8b911507f2445a100cfe701b6019484d80f900ce43d406680cb0186008c0b88fd302ce0c5c100910d033e09dc16e8e1525ca1cac10d838b21de0d541b8825505590806011941883db0c9407e806721ea087444841858bc61ad207ec2e1064a00d41f4806700ca07b40c282610176064c0ca90a9214242c485183f907fa144c10e90af216642d437c86fb0d4a4b2c38f9517095e047c00980fd04020b944634261864a0b84033806504c245cc858919701f20c9a130c32505c2038c01a83e900ce01941fc849103721d249b8872104ca144c850826122dd0996032919121460986a8b80f9095e047a0c2c1ed030a0c9407182e1006a018c3bb8115019a030c033806504ca156c24882611d52457c8548f6f2a36064c6c0818d22762d2475793dc84c3156c248832507fa07b417080e307d20164243819304c20e040dc874926463484209426187d20b8419281ed0ab60fe413083fd090e03e4a7e871684c30fa403382611ce5121e03284868e2f038c01a81931c8606dc16e874923a21c8408f84af2a2d156e0f6832505c2019c03291b922e642c407c94f306e20e047918e4284cb222c0f6c32505c2038c0618065003605c40bc817303da42c480e90e90326029412b802300ca42c40339173232e099410e92e5283247520f6c32507d201941fe81ed2152121e859826b216907b61f4806703da39cc8af826184d645da0f6c2e102e20c941fc81ed07fa05e41f482611e32401a193cc770a250986065802302d2061419280630eee0b84061801b014e02942f98261064e4ff47548f6f2a361b24a5a855b08b612f4293432780c61ddc1f483272a72559a193c0630eee2124ab34261864e0994061801b014e02942f980cb004605a40c983f901c6018c3bb845b0a4621248c891e70d920874428854f08e24b9416b826123a25524443432784ca032c011819302ce038c193848704c10c9e0429195065a087497291d284cb008c138827728324632130c19301c600d402c83430df201b4a148f4283db05cc0b880e300c61ddc061806700ca016400d8df51fa6434486c909921ca029c0c9845b08be439cab3808508da435428982712589061617080c300361b040c2856304c205c40f689a31fa5098619282e1030a1b042b1888b0a92038c01a806503da098403686ff0e9606e40c981912131098619d833d019a030c7b241ed8a7255520c2c32505c200d408a832703da021c0bc8f4f030a3684248806722e6232c38b821d1a5609848cb41ed9ede0c9c170811503da06147e9901d092223620f6c3270d8a1b04363832500c61ddc17081ed0e2e124447a8f43070e099238bc0e3006a0334065806700ca45cc85890e9228e064c0b9821b0e2e232c47d8371066e0b5c16e836523a93dbea8991b8864f032c0118f6f064e059a7b7c0cd004a54f26d0c19301c603340618da111b23604121833b1ecb0ab46958f429e9f0b8403290b11f8a1244066802502f254f446c4265819a030c1324f43a33244a410d91309a57006c6954f19a03e09ac81049a384ba0292192c06305c23dec4d18f951eaa3d947c9854900c601947a1819301f24dbc99187490e5a1e946aa87770196030c011801b01d606e4192817102f205cc78c8f4f014e02940b485f30a1a1b242ad8f9708e214da7b2c06300ca3d0c1708f55032603e49b793230e923e4c0758491037205c40bc8f1901d6018c0328f43032603e49b7925500ce3d9406180590036029412b8491090e3dbc44382710e493e0e0bc8f82a853030c00d94289f07037404649a3934612bc03184b31f120fa4a8b49a389d2045497488ac933b267427889a2864b018c0328f43032603e40338f65019a032c02c953f03721d243a393230e62104c70a82d71f060df41b28317064a1c447a7553f80c605e478c80cb0186018c011801b02e205cca9f80a483db006c012826903d9362601d80dd1b11227624e84ca85c30b8444e80632a9e3dec7bc83eb1ef9553e44e82e12aca) (ReplayFast.packedGroup 6 0x1bf607386fc91fb120c47e44bd88f612f2219c0e708653d7e07181b89cdf039c73741f781ce07da2aec5e30ab93d3e01e9568833b17eca4e4153833a054a7a6c5dd294d3d1e33794ae9e8b176c9ce4f4388fa50826bcc0e11af1399e01d8e669bcb03846f248678066219a1b4c66506d12aee02b8aba933b11b44ce488b8352222a70dc1a907a904ee98a813a9c0700ec7c14dfb8bba501a6fbc349252d2bae0d78aea9bd7042470d441380ba104a422c0db1089115604180851bf637dc3c88deb264e380c32a864d08a93d0635886b302da00ac357816b01a610f40d380749e7f1acc01286af26b114860d48520897f166425f4f2389f6542a78fc6d928e138be0d48e2e9e33174493e4edf850a489a767c439086e127c1d184ca9c8f16440034df58c76146a4cfc15f0a55265627c8df0930b020c772497f890a0a2406b492392463d7c10e91329247086410d8f7088ab16442d688c0849b093422a8e46917b123c2a94455849a19ac2ec88710be209346fa852f130a248c33586bf0bb202140408ecf08ae11544cf848d1dbe159427488bd12fe242c4d289950e2d3b7e2ec8923130a3b3c4cf86bf289d39ce72189749c8f261446248bd877622f26fac24d130a248c2ec8df5133e3b3c3eb866b0bb2212a721c1e504a137d635f8562933f248c2ec8085010226dc2f8891113620794128876d0ed21dc494087f90fb2115c1d783bb133e37d4265811505a937d60418085092e127c28d89a69b93057c55c4985810a4aec2ec866b1dd125fe2848505130a0eec4bf4995810a020490e824f0c3e212c3eb84549247248c33585d9132a17bc4de8ee9010a4aea491c5d91b92248c2f885f313323b7c2b58833102e15744774dc98bb202040f28251125b1dcc33586b49247176448485ef122e3b7c2b58833102e157447045c785820bfa2aec1e10b0509361268df50aba248c2ec8085010217c42f9892f12664cec492455d849a157449285f31be915762ae892f049a1764042808108aa1f444068edf126617c46fa455d925e171c492848f0aba24b22e3c24d0c3e199c04285f30bde24042e389328abb157435f8dc89beb240414e88e29b9314e4a62455d925e1764333886b0aba2494721892d0bb2021404087d91002372422b455d9c8624b44948df5124e140c35f85d9010602142f783cb125e24cc24b855d1dbe14bc41b88010a3937d62ec8083010a3aac3ff882d1bea020c0428eab0ffe1f5c2ec808108ae0eec4974e439252020c0428e430ffe497a721c5d90fae20b47678df5924a17bc4978edf126537260418085075e0eec49385031ce61312126c6bf0bb2238c12689371b9224cc2f885ef1c86240449789250eda077440b93870b12391c4604dc98bf637246fa89009ce7125c24f851b1251391e1db83bb12461f2c493424d849a238a721c5d90102391a126ce430bb2020c04280810ce64aec49985f10bde2404497892503ba09343b68769274e205c3fc868d28f6160c27483af077618ec28d892726a624a2723c5f1120224bc0ee824c9c8720cc70ad3a7273537d62ec80850102093c3b4880d257537262ec85f1125e24cc76f8831107e18926d0c1dd0bd64e1a6cbc27f042931e663c8003002239326c0c01107bd355e32e85a89a5b03940034d2b8cbe0c0a309c39907c5078e24182890ba6184a003c00703c534862428cd5835e151a0f6c3f303d9320e30085fb19a9216607982b29077095442c481390263e7441d8f9e9027204c6ab4b5d87760ee45ae48cb8066232a63bd4830c491486088852098db018c0778d96969303bc7234abb84aa4fc255cc49f0a512a9e0d481309387198461589a38aee00ba38bc6730e2d26761cd8441083123f62e9941c91b3072c93b48cb81b6320a45ac1110a4a05ba445c4811385221e08492d4910317bc2bc84270bad214642888811572078455d488183b207745634851954e2acc0f28aa8909300841d194d68f8f040417681428e571a142d2461183560db2307c60f01aa1842376c6010da621e43c6881f05c618f42c9469d8ad250343009382897f193c32386550cb64a9c13f8210897b020c030819d0dda536a1ffc39908de382c384934507bd0b9607994e685c317a42c042db8cea15a4a59868e81fb22d427694ff118d016603282db00b203f417083f507e642da170c06500c63d1c1f88f4485b7016416d83e9097e0b9216dc0fd00b2019417283f321721a9402c80fd00ca0fcc79990b880b3016417280fd05c20fbc1f982db2ac647b2193c0cf019a1852170c2db00b20b9407e82e107d20c9c25e83ff0a1512f608a889c87ff018c35293f6864f016419384ff118d0c9e16d805909d20b8407c80fd022a4c54456869310aa1f9c19383eb08de0c942a48063116214e47c781a11e7d0c9e02c84e90d26216c3e382e1022a4c5445683ff077222ea16dc05905ca558c16d4325893212d216dc059064e13ec1728059064e1a7416d8325075e13a403288ad09fe22d4407852f09ce125c25a87e710221562193c3e9004e006c1ec82db064a0164274872b116a372442e88150ab10b6e193805909d221246e4885d102a216c3e388c70cca15241f4850b097a064c19283af01fa019c03285530a5e11ec273868907fe0b6c8bd484987d20164013801b29ed0c9e19388b48e57156c1704717a55a1b42192c2e107d2)) (q (ReplayFast.packedGroup 6 0x18e4769543f893250fab0dc4ed09de29aaa3ac5fb28e9586614e824aac2f14c493946ed8cf61bb2b0ac12d2c09584e31c86d2ac230a6c1ba560f953229c42758a86914f01644534231804a08c406b5607ac0e4762b06c5311821582e33287f2ac13123c3115607819a08eab02c337030d477e3328f72a3b7580c19851d9866e580c017911382b649aa887d10f23b61544889510f8a9a152c8875111a22247642a791deac070b1c164802ea51f19ac94753d788724f5c273560184fa08eaaffc3ad005d57f678c8660abf7047c96f81b8abf319cca3255f7882a5792afac415033922164428692abe715c430385c49753176c5d455f18dee54baaf7c6890b8d4df624b863f26f957b60ec82ccabd7105477455e9a7f24e6aadfc49d2b7d42c608a90b0abcf03440d79282abcb21943fc884b105a145431d85c8a6fb4df426555e3a3221db2af0c5fb0b8618d436955df82364072a2ec66b0dd6212c940858d05a20944043945cabbb0764aa954b58cee52d2aedc7f32bb31ea41bd55d78d6600bc16389c2abab07949274a6f89e229baae9d5cd177e343cae8c1e52b9719ccae555cf874610ea972c49d25c957362f385e31785359614f81e51ac9572e9cd922510aa18f479255c98a624d5aae3c1b50aa9571608a92e8ab4f1accad355a583ca5692ae1c1e503c22c6aae0c1e52b294b9627d92e4ab7f13ec26255bd9776555462955bba50252a2adccc53069232ba99bc1e5266d56ce33d95b2ab6f1a1c2bb8660ab6b07940f08b22ab670d249ab55b187a211a2935d26b066136e63328db8ab5f122c2a955ad83ca2c62ac8c63f2b2156ae08a94f8ab53199476955a785823d1aad2c6eb2b234a0440b82d12b22161aad1c14b1625568608a817eab3f127c262932b2b3b0e8cacdc05507ad36e6a5a86eb0c7236e2accc3af022a5652acbc1d916ed5656ab68dfaab271a144e15591875e0454265529b8e824a6aac7c05700a6132a954d2a1028a4aa299bc66b266d56361a49232ab1719b435982c10d061982ac4c66b0fe554fea9f92d72b01561e2f587f2ab0b5294a36d46d10452c560f281e11629560e92694a4a99f1acca6755818c0e19e4368557f893250daabec2b92a6d55ee0ee9224aaf313b4ab45213836a484a831d05320c6164482d557783ca529aabac6430c8e1692ab9c1d916dd5126a2484baaae30b041ab86830612236417f556f8d060c2417f556da8c20b52ab4c6732969559ea78933aa86f19a4a1b546b813251aaab2c1d905a9558e3038c1eaabb06d4514555583ca554e15c82ccaa9f19a47c7554baaa61ad2aa4c333195154fe2b886070b8554f696b85c2a66f4cdc35a553986660b041ab8330975354e42f585e9175154e65e185ed19cd5486276951782363e5aa89c0591279542e0da8c2eaa030d2461754ffa8c20b42a7ec823104a1e1c3f694fd05a1512e2768f97a8963e5a909c349242553f631f84b8a9ef0eac2be54358cea50d2a5ec1451e0d52ee2f482daa96b19ac7695335a66a12eaa59c6b305824ecaa57c4090096103aa53c56b0bba52769268582a93315ac2ee94bca8e31a143304eff8d663bfaa20c67f0b5950a60da8a92a2ef45dc34654218946131426383a3024600baa0cca93282b13c453654078c6e1b524f0c1b513c14ff698f86eaa7ef178c16d4fff87a23ffa762c7950ce63b129f8c33919514fb633286671839263602c898c92cf01644b353dd8cca19ac49a53d781a6050a9e5c0290056090406a843c986f03440698c36a73b069c1b54ee5828a3b929c3c5e31ee54e0e015802102594df608a82cea6b319b436c86c8a67f4fb43464ec18bba3b0299dc67b06921b4a993c115028a062a990c68509b94bb634285aca5cb1a0426e52ad8cd6510294fd2891d554a463f68822a50f4e7c8b9d29f273537d66fa862f0c621724a5d851a9beb219497687f91be93b1e33984ed1d8e45ca93ed19d1c2b385443c52778602489e0d2810902d13e5e34688550efe1f9c7cb4f4b9e961a4a909c6f128bd3cc63f986eb10aa4a04798868ea3d315a48f3c5e32089475699a84b8a3a720c48e8c83f0c45467633c9500a333503431282190b25465e340850109b9465633f85a4a3234a0416a518d875200ac33686b30d02139ca6682c1028545de2d58854a2e7126428a516f805e0b248a3c4a90cc144ee24c8eab250e12d2899c4a9027e4bf2898c11b13a144a632d813f0225445609f84a902254436920840ca1f748446fb50f5804207ca877c2ab04d932a6336937c86f332a41bc50e99dca4a443e7487390e61a32873c5fb0e2d401e2ed9006a1cb0d146bd50d980ae11a286ac3cd08d13c9e793920ca1a30ae408d954b241942de95d85fb105a21ec3694dbf9df648326dcd281059d36be6dc8daf0d9e36fa85ac6650cd23032859c601282942c60ea82d4a15f1fcc855c855273542a602e9320a147046c4ed492180b22482850c4eb09da334a84dc5e3213319cca294ee9a576176c774509585424ce2810c6810cc13b6676c92baa03f199c7c7501d836a05ea803c49126713f9e081812e9e1738ac785854f1e013e3e2ee8f8e9f8b4134847854f21293e5e25b863f059d3e3e2b592ec9f0b19a408d933e9f07178c68d4f73a7961a4a7b8c4ed14613dbe2f185db18353d9e0da84869a4b039c6924f658cf6484a42bc19710ad) (q (ReplayFast.packedGroup 6 0x33ec68d85e10cd22f0432f82b70582316c33d87f310ee32e468284992bca163c9cc4cb998b6346c931852f2c492f065c2845d1a2233ec68d8bc50bc22f0465c8d049783306c4df833702be0cc4935801f005a3c3425295e70a8614b49e7946b086d2e1622e8b85178230640f294a71a2920ae35a87732cdd0d6e15c867b105508c619b815f24d60cdc0af802d06620d6c78684a50a8614b4118927b086d558e22e945dac76599296bc531245715ac96b4b8588ba2864b31845d2c6658ec33386b50f0e2e1415b82c12b7a55f433388650ff250fc0a28499066e15ac915867b28ba2f5a5c2c45d2c76199cb1988650ff21ad43c387f310ee598c19b95631842342caaa8531287e31740a28b84aac71174b19963b2cc6199c43287f92ac60514a1f8a90aac71174b3183372c7649ac46c856b0cce219440683370b8a17dc198833f03a657ccb34853126ae19c431c945d0b5a558ab34d2ed1a11598eb0a965982be0cdc1649642ac2b057cb0a5649894e15d4a38546f8bf651bab1dc5eb0bba2f1a96bc5fb2c4a4b5c2e2563388ba33f4b15d2232cc94f969f28494a7ff19743954ed38bd6199c9ff81e51da556f6610955518b955f62f586671826492cade5571984232fc6b28c5caacf1fe4a05547b8f621c12844c821211151be2f5866710ca2034b0954518cee55f2a23cdfb250712cc16a52238bd617745d852058d1a488ca284cffa88e12e265ad6330ef9315e41287672409117622e8c571a1e2ef42f08cb52ae2315460a866b05721bac94095ed16ed32d622e8c571a1e32d4670965919fe305433595eaa4bb04546814cb588ba315c65889af196a315492e8cf3093a569cadf8fff074e074c8ec5267a8de20f292ec45d18ae343c5de85e10cd2212c2c68c15177a2ddc0ec9206996b315c22e8cb1177a0a7c68783490bf6559a62bccb52ae21174b338c17177e315c15c81e50bd60b343c1858d04960a745bc4cb588ba599c65a8bbf182e07942f59662a22717741508c7728a1306e19b802922252f5604f818c966b205ca06445d966a117454e4627822a4a3a22ecb350c4e55c436d866d2c56117492e8c1b17a9497636d866d1e4652c493385f4983719ac3f98877151614c465c962518912f56607853118352cd631386db0cda2cd458c962b0cce55c437592812c912cd622e86670c4e55c436d866d066e2c64608960d17262f54b15867b10964d5c410833f24ba302cadf83af28f62cd292ec8650ff250fc0a2925d25052c662ee966488bb189c34095710db619b419b815f1e1a1294a5885430a8a14b4a1282c902862c6422e8188ab5b0784ad6562b8bb2533aafac145030d306e5c88c1b17a617ecb12887b0de658ec59852678cda1a046e3849d09f656fc7ff86a725d20f242da81232bad488627592669a0713ec9744ba98b5e105a58cc681086e138c01084fb2c55189eb2c8b19175259a4b3886271a0657d460d8bc30cd62df40ec829b2441340e2988ce7180219ac66fc7f310ca21dc40685fb2c4d189e5d48bb71a06337c607866b0c4d59c665d8c9b195657dc3358beeaa9f1054aa7566996322ea4b349665142e199c35a87732cde28bab36c6370a2d59a65d4966514c532e62fd939896332c64ae6965919722a2cb348c1b0cd659c2b34d65916321accae68a8b0bf614c440786810cda4e64540849d09f656fc97481250792509c8ec4cb98d0219b465d8cab12e62fbc29885fb0cd61fcc9cc8877194658948ce849d09f656fc9748123024a30e465c94b32bad4e6629886690fe640d443b939896332c64b3486672b9a2194406966d2ce314c4ae687f310ee46746fb88650ff2203cb388a85287e0514b0a82c1148559c6340866d093a13ecadf92e9024604941e495d7154159b62b585fb0b892c6633395cd2cb259b45c68bb90ad6212c410855d163159b6b3486672b9a596435a966d0ee63044b37c1e5240d59b633387f3107e0a7c2fd8624acd70a84312566994c6599eae696658cce15ac2fd90348d5b140435656638cce1ad4b30c773240d597e3f987a9040157362ed95ccacbb2074b2dc3af0b0d05361508491029951760f2945c906720ccb09c56b0b8920ce419882d250221ecb0982ceabc70794af18250acb319b419b815f2cb21a0478684a50a8614b4a128437059200841d181872b7e04b2b2cc15f0cda0cdc3408f0d094a14bc296880f084a5094b01809f03115096359942524d5595e0ee89e6acab079443ac87528a105360a6862aaca7520c31552678922499ab28c7ab059d593e02891d8ac9b07fc2c95615866e58549355631ac62502ab25c3af2b7d592650b9555148551160af9444ac8f0ee4abf5645891e4ce2a53c667294d4a461dd832525221622228c48d08a1590e0c381892c83013409655fd8d6657f2b1fc4a7075958f62408438ac770a743125639894e1982b1bc71f0f7958d614f8842ac671fe428b56318ffa1fa4192562f80a2062ab16c5fb267558ae0968186a6b74d6c1985615803e00a4b0a5629853e0a745a956278da218d42e256258bf619ec36856238cf617ec56a562186da4a0ab0fc7f310ee1b5a313c29f091e17ec313561d890210daaf8c5310bf657c25c2cbc705820cc419f86d50c720b340ec8b84a7ff4ffc5e7525d84fa0e420a7c67724ba0c9200cc14f0e6a0062af7c3572bdd3b4e35a8787059a) (ReplayFast.packedGroup 6 0x15be60494b5189111765db85e1189e52d460743bd8296006419b9615077a17845d78bb709da1264339853122ed0ef68ef82db89da2a02163c2b92ad252d20a5c01908ba2f1460e866b0bc2052c32f82b70582316c1638d050a62588a163c01908ba163c19b815f24c632e4296854310ee56ac303414b8296006422e8bc5183a19ac2f082311a0a14c466f414b803211745e28c1d0cd6178465e814b0582316c33d8349177e5724682414b8032117465e8bc5183a19ac2f0858f0cde26fc3598c1b11b2341429895f70fe6212c6748877105a57cc6fb849d1a3233bc62d40198032052c60b845d279d052e00c82db056e197c0a58b8b09d2131c2628115075e0b1c6848a10858f0064514414b858e052c00c82db05820ef400c8a10877b1774a129337188d0b1e2c7801905b60b045c78bd10cee30120a5d4b30b1d006616d865f08ba052c00c82c709d2131c2628125154a29bc1e388c32c050b1e16d814b058e0ef416082b72b9a199c35a8787059a07948ec43bd858e00640a582db0cbe1174b1d927b178d0b1e0a5866708ba30845c985eb1ee500660a582db0582163c00c84ed1816488c62593371761006616d82c10b1e052c339866702e20c5c163957b27322ee448b891517622e6424c853128a21a342b6856f10aa214c3f387fb24220c9425b943f25420ef408c8018858f0b6c2c7814b0ce60adc3338171062e24cc4988b93181617acabd8c112c1a1264349885510a61f9c3fd884d263a484425b943f0ada15bc1de92a101f600660cd801882970b6c16082c9058e194c15b865f2ac62cb40a58b1709d213c4a8484c7098a045409283af1a12511c5044d0983ca53fc6fd4b179b923b020a5cb2d2ac615ac2ee8d0909da4224339814b162d42262ee95d09a132cb4ab182db05820adc6848ec1aaee55e2684c5dd2ca92cb6ab182db05920b1c329865f165a51ac5c5d4b32ac52cb6ab18b2d09da45445c54b2d9d82558c16d82b7165a34245c64b2d8ad6199c3399089165a2cac24c9536a7af58f49eb4ec1aac60b6c16386530cbe0cdc0af8f0d0a5a150cabd8607024a3b04274950928413b060af852d08223b02abdd65905b555e62b585dd0ce6568a760c6731d821a328a8c67322a13b0642a88311d8155de2ee94b4aad313a431384c6a967177496b546b89d213c4a8484c7098a28840929447878e00ba5dfcbbf2cb137262b585dd0cce56925dfc33705820b24163865f1b92057c29685452c0a588409280cd018e00bc21280a90311181e265818b08b63b3a16dc45d05b6181c5df93cfaba634525dfc2db14222efc24e85dd24f6181a954c6850cc2268e2ba89a2977f181c16d92a9177e07942f595cb0b1d4aa6954856b0bba163c30382db0ce6052c9e78b1b284b177433381e50dd64a0440b9446a79f052c5b652a98c0e163c2ee956899df3ffca5995b7005d23663378337093e057ca12868911b1181e16d8c1705b62e3c3038673180b33bc5974a0f8792132a303c2db08ba306216dc3370c0e283c58c82db0a62285c33986670bd64aa216dc607180a13b42748b19141e0cdc2ee8531279e306c3598895141a19bc24e92e9098a04941d782db2b2628529e7c6730bba199c954c1e526ae1bac435833f2502200419882cd028a481631f85169067045441951d9a96a2e628bbd0e70d1945466778b2aa1cf215442987fb24224aa428b50898bba07749024d098a62439a677c56b0bba55ea58ccb19145d30163038a8f8cce4e1a439c67310e5283e6778231180a1274684908909d249ac2628a0f151e04541d795c0a113342467795cd0462181c84495d1177142266848cef2b9a08c4303856b2b5a42242c14d0999de08c45134cef8c0e0cdc6848689180a19bc24e942502be33bc507849d03ca4544274926b098a566454751518ce617ac3598f470ace079424e91770d1a045442a965d099533be19b849d0d1219bca12815f144d30163039615180a454433985eb273213b48ec8ceea73317ac96bc6671ee547662b5814b16d530163338b8d180a17ac2768f729da74eccadb91d89a13181c68488d91da6283c24e85eb24f53b4e769915197722eb42ee95789da717ac769933709da3112684ca2711b30cdc0af93991e19181e22e86b32c76163c33786070a1a127446c8d092a721a240f78157284e57f411d80d50a8e14c4915927b178e2c8c0f085fb22a149ee333927aa4573084a378b949a130cdc337849d2c76199c298922b279e051496b81e50dd621ac4008d090a2d4b5eb1d8bc725ae2e6a9e7d63b0cce0cc4a12833f0ce24d5a915d63b0a6248aa93dc1e524f61baa46cc58f093a181c337845d2c760cdc33386b3279e1a24a1281450a6228c4375886b2502200428b88d9284e0cb431f830700ca4df41678c2b022a593c0c653cf8b1e1274303845d2c76199c29893cf0dd61fcc93d887703ca2e846fb8b9aa79f2fd4ad98bd6a4f7205c94082d5059a045431e965b099548ae610922b17ad342631d959090670ebc266460788ba199c303823118262eecabb8d0a8c0f163c337845d066e181c24e868924f65092303c45d0c0e057cabe8bba8c0f163c24e866f08ba58ec19b833126b65814a12833f2bce04543428dc91a12304c685860710654e662a2935aa4f7057c548526b89d24ba25e0c4f925d12e1646c83068b1f11745c28d11178a)))) (q (q (ReplayFast.packedGroup 6 0xe40374e4d88660fcc92a8137002a001472655718cce561a99ac6692669558e15582a901ad553e0238078aa6f0a8491954ed82364e7a39ec73d273d3bee77d868ea96b59447404ceb8bb6179467554b38a624a5aa57c35704aa0e42877c09721dd52b602592b69dbf3b7c2d6546f827e452aa35c13f09c5517609f8302a8ab31bc65f54518cbe4be2a23c65309c5509604c8464815303bc0545421868a2f6aa0ac7310df5168e2d18660a79f0cec0c653998a5e158299bc34514654bae0d7836aa5af149c2968e3f0352035a941c6870b5149ee92281a70311494e0c6818902064f8a915d15b04363dda911c02f02b6476a900c6892c7147fe29c8f06a3c30aec8a851d9a42218b436a51d18c721b528a3c685228d38561a28e14a2ef1b040c65175835e0cc28a8c3450639444e18a82fe972705745c950b5894a52b2857c27d047135e601f8d78a113069c0b74f3f9e7e06240c68f6d02064da402a80751f1f0e8c0174f73a6de00341a14f6d805a00a4358816f25d6034c7aed42f00e93d361d484348de31bc41664ed38cd642d2763c28b04213b0633d92f49d030d141bb4e15ac221eac3e74dfba2ea3d4a6e4c4ad02ba37246e9d61d0a5937262938529086e05749294d6582b214a262ec0371cdd30f63438c6f0cc130166028c3c984b0d146124b3b83264bc21a5cc5d06962cea60bcc171eba53b48934d0b83b20882684c1d90f9d33f6181810d0cc133c60d784e499df031c062836a99bf0bb42714cbf8d12451a637c2c318dd2e8e03380cd174532e61768660989713443304c179896305a63cd20123c21b3c8ff4c6f858a00ba62ec349069a2cfa62dca6909da29aa627c315051930f6637834d1879312e10f82191ec5310e34484a9058a198261ac4a3005e048c2634c2185763d2a60dc0a308c90c863358320982f4554a768f6c98230b2c6154c0f80c231e2606c0550259302e631834d186930161a4834518612fce0a092fc978f04140838660977f51549cd4bb9820606225dbc6a523652ec61a290b2950b12345424ba380ca032c1b582fc9737179435a4b99812e0622476c2a111d92e4e2568528950b179499c4a178542210a415ce152a5d0d661ac8dd28c0f17c4357925a804f006c013806307b6102a2e0c4ab086d08c62fd927283a7006411884e9165a08c427481d30b8219bc16080190d664c5424e86891e8e049426295090c0e0f242c745c1acce285cae6856f04625734b338a850b82199c5c9882b18412e4e11884e900322e2e36c85648b83199c5f981e50dd6493c9409282883f1194740841f2491074e0e995cd0adf199c85741d3ab9a199c2e0856f17162e840e98b9a971751bc2b741d38bf6074a5c2c3b92b050f2ea9d82cc8463006411883cb09ee0064596c6dd0ac92c5e2718ddb09b929be20794af24810f2eae692d7079528260af852c9197091446543cb941208c433780190d660f2c1608c1b262a12743448f47024a1314a848c2b2bae163ea13857c87972c5c504823100320f2c98a849d0b1e045426283af0ade199c5968a6f2b2a14ec20a8f8e965b304caf58c02879715bc33780190d660f2c60d9315093a371c09284c5061e2634ac9860f0bf6472a1e5c65f098a0f2c7ff83c9131a580a58bc0190db21594504c23109ee00622b7cc5d197e0d242b74931882217223f4c0c7018a0db2303c6b31da515beab88bc68a7b0c54181453b8fd22eaa287c52f1bed134e297856284632a3c118423d86920dd20a5c3bb029508c611886072c760b0432582b70cce006419b86b309a617d436486dd0a76143c29e8a6f093255fc1dd8ceb188615ac11e453d98063084aa78c128a77006436e82c10cbe0cdc0af92630a5a14f429d84370312588401080c70151134eb1d82c1056e00642c78a090dba143c58b84d30ade342a269d63b0032163c36e8b1709a624c258bc4fd0ac9143eb1d866719fa3134678856b047a17ec33387f3293221dc2879624941300642c7963b0582199c19b8a09245629bc24c957f10d60ebc3f68801096e04540c381450a2e3aac29784110ac61afc2304a6f995e2eec62995b91ac92826b1d8bb3181a4cdc62647e983ba2da22c7c5391e1908c63038231154915beb238cd88463163c2b582312c55134e24c856f28de2e8a118c0190dba08c460d83370ac6159429784d309fa1354b218a09028a2a4433384990a2e1ff43f48325077230fc1ad8bfa94130d5c5c249319262314a499c81d23a124c636e85630aca14bc27e9625199621dc40e8f4c8b1f58ec33380192c2a163ca2e8d0b09321bac432957f0fd21fe41dc84b719b2045427e96050932051428b852f0abd245600f812c8b1f329c5d98cfd0bf6163c5b948d98db2230e27f85648c0f006436c84ff0aca00622e0d3e90031163e0ee911288bb19fc22e456f8772561222ec6d90a1216bc35343bd8db214242b241d38dee4cea0a5c3b91989006600c8a9300322a740e986530cbe052c00c83bd08ba13a4a0a92e9098a542409283c72c051176ae691df02950ef60e995cd05820adc0a586650032163c1de84ed2be233b21dec45d0ade14c424c83bc8b1f59640e943bd8ce619943468ec710aa214c418884d24221704b1341d3877a57340a580190d66163c24e8f4703a6477c2749415098a0f1c1e796068b1f0ef4ae6814b0032127451f82c71455) (q (ReplayFast.packedGroup 6 0x572a258c4b10cc64f32258c4e9022a1b1433794b9150212c42768a93273621543fd96870a5e14e454595f50a2d5a1e321864909b94f3633985e327995a165ba9224a98b1af4a6280d6ad070704101c27104055a063838e02acff1fdc3a7567da60a1ecab3dd237244959e622d83da9cfb038491284451cf959de0cf8264aceb15a4822567381ce55dab38c5410ac1560e2ee95829df719dc77d50a199f642846884ccd89de59c2663cccd2142331ab38c4f119e5531629f94c4acdf28c40f28a9e9c130104704566d8d0e0c1a5dfc1e1177d593633e964ca78f45a485682dd2359342e9e38d0aabfb0cbc71795fca63b19bc91743a98752147c21e51ed8a5a2a9c2934bb7a3da2edc8f55243a63a490a6a5c01f1a9502ae02680aaacb7596c974565383c2572aa2ad455005d45d6b298588933f10a44cf512b835245d27bac4a51e993d868958f751ec144ae895821d043644d2895d12b043e45621c1c6a3070559a62a781baaccf1ac436456658a6254baafdc0f9032657ea054c0450151598e7ae83a300e9499624e92e9098a0154932414f89da053ab2ed31509ee596e02a84c4acb30d3415f831aa69312149a456558cd219ac5124fcdacb259547e643b3848a005c00487590e0e1d4c7a781eb0bc615b41d99044a4e7180433c9272a1c706440cb819521c559660bc8fcc9f9705e40b98fca9c8f11f472355e181b601c237bc19501d61c6a2e1c5db2cb220b42e195e10c5e1bdab2cc87b109618b43695189a282462410c9168a18714c490887f92cda1b42824c6690fe5411e36c85050d4d3f96823817702e63f92823cfd102f2430a81cd0391f6d40fe8188fac9b0b18546c28616a06f40dc0ba9046a07341240ba9038a06340c40ba903e9f9b3f840b98fccacab05dc85f4c1d83b2077460e4b87970e2f4c0ec8b96970f07840ee8b86ac4700dcb115651806e01ba3bcc74b0ef1593e19d8188ac8f509c11c563b8902148ca69508ba1260fcc84556398902534ab19c193125558ae0e5859d0421589e13992f6ac47087c03656218e9606f2b0ac2770685584e1ce847507c15836019806eac0f1b74a27560589d256a2afbc1672bcf0074af355f1857e0c72af5c1a902cd579e01583d6982300b40158c10955f064c5578134abcb1ee438755d3809207ca888c33d0be24d626afc0eb1abd443e8879110aba3072c142820ea91b523410a810d01a2050a9ecc0f327b157060239264ab7b011c09654f1a1660a84a7855b985064ee491a4dc587e23712adbc3a32c3911ce23f84730aa556ce02e805f05cd07d6214852c828f015c0a381f48d5b1a0435655ad8aea16a2ad5c65b0a5214b41d5961cab4b120421a55a38cbe194c2705599942213b450655958bce5742ac9c6af0bde32a2ac8c48d076e188ca4182e0ab0f321c1a68c54ab0b128c262435f86be0b4a413c82710f555fe2188526aaf712a427151d3a3a6170aabcd24909b955ae36c85090d4d34b61388d2ca18319ec8609296aab708d411380189bdf016c6f7548da54e084aa0ac03501f605cc0718151282a01baa32c1a104c94fde23d94daa7bb11bca6d5293850a035a912c475073a0f7a8ccc0fb032205427b5c54d032e3d7a79cc1091c3539ae0d081349c130e641f684b3077d104e7018e6b082526fe2e992ee92bf257c3d449bb81ca01c2370c21b0dc126e62f2948c936b1d0480e49b3a5264e7a4d7c68112f5266e1a0893e932f057c4c6c3370661260620885d692df174c21b495f8f2624fa4a8c11b28bd2526a5d88ba927f0aec18e49358b221c5a495c0e3036e4dd40374671828a4e3a163c3ef23d904ee340892b058e24d4340868912a20ae44c684f91b8e04ec4cd8115137e17a494742c792561a14344865111320164338894d130e371c4cb89bb0bd20b1a338c6510d1224ac44c80590ce224fc49e82b91292227408a84c509d251924a4c93f075e01649fb8982927f1a2406780cb09f2371ca04813b0a8e04549a983af286a24fca5d8948928b4934170492b92561a142b88945117e502429788ad09da180438b49458d02231a495c681118e1a049ee84e9270e22ea487c06700ca23d632e864f06051b8601b86e11c1115c62b888f490f31404a0445c5906254d22b8c92b135e07842f185712b9626e22b8c059130215c4033880f0cfe16bc297955b0b5115c6ab5896f0ae226e44d78059130217144d986790c02207c859833f10f2251479c869c90f3019c032830905f9207e2b485e310ee21e443d881d103e1bcc8cc45c580ce16bc2d345719ed626cc33a868f10aa20c43bf8601233615c449587cf03c226ba2b8c90f12be15c411789b48ae318042ed85710b89466e14e85e72bd13dae03392ed0ce6019c4d785e300c6159c2b99225136a17ecaf4821f04323daa4b7c96f0542466c03385a700b226044d785e30b5e26e4af485fb2af226d28cdc96f0542030c06682b31366466cabd85b2aafb0c1c32f84e2aaf70a848cd880f0a5e18048c586a52811466e03391a3233616448ac557980ce15cc976469d8cf21a72219c46f086538ce0518e32aa6b1774b0952e78ba64b9aa52c5dd294931b60d78c6c9e9f037c7a754958bde5252733c0dd1ccd4fb633593ec9edb1acc7b64849875221229d7c665275d54563339514aa57017ca95534380ba54d223cc59108f24d0c103557787f2) (ReplayFast.packedGroup 6 0x14971806d00de0fcc7db4005833e00240028037026a3eac3968b632802162c4278fb6897b08744dd43e18c02153c0cb852f1f6e0e6423783e900da01ac1f087c110123f042038fbd0a6e1814367850d097a3ecc7d384e5065a4b22348c06b09021a4447dc06301e63142348c6911f863edc7da8f1111f6162c2c894311f5923ee237806d1ca51a467db8fb500d6120414196fd1e2211bc03681e30b16394a16ec50d0a6d06ae7d4818f81c601ba068d34307bd01b60758fa880d73edc0358fad00da3e940d58fb304ee063c0d28fa701063eec7d480eb00be1a4478883f308de4d2c9a280d301a20b72348c8fb0d2139ae1f58db091f73eec237806d1f4a06947d38083031e01ac7d6805f1f5203ac0d58fb304ee4d2c9a280d301a20fa416ec3e51e86162c30b8fc280db3eec7d4846f01d63934788806d1f7a0314a738fc080db3ea47dd83f108de01ac7d6805f031e03ac2a8806d0e5a4c8ca0087e30fee0f7c7a1849509ea00442f2934b04e257a2036c06b1f5a5b0c03682dc8d23031403e459fa84e090216ec2dd1f6508560748fa880db063c0d581a700da3e9209ec0e52c4501aeae896ed00d604f47e041cbadce3eca09ec21505ae072c7e18fa5018a03447db859f0b16084400f813d00f101ae7d28fa900d63f0c0e5c1cb2e1d01b69e2936e80d73c44b85806b006e5c147d5406b80d65ba4071818f0d2201b4006942a8d23016c035818f01c65ba447d93191f4e09ec0d38fb2842b031406894e480d70314068806b29ca5014ae8806b042a162c7e0859d1f863edc2cfc0c51c463ed416b8fa91f7611f41cc80eb07d642a41f08fb30f82069c0d79255278a39ac7df4215818a03443488210827b3ea42038e231f7a3ed47db8fbb2d86495c9ee406b81a23c440359423042a3eacb7b8fa51f620bbc9b5406b9f823c442c5859d0b3e3f0c7db847d00d63e947d480e31ca63ed4ae880cb1ae635c410596f705f204f49da8faa80d73f042ce8fc31f6e11f4788806b1e220314068820f03863eac10f8faf05663c447d8821f1f5e0e049b5d7091f5101ae7db8fc30b16063c16b81390e5a50041f283e700d6004400a936b04f6505ab87c0d1042216747e04cf1835633c2b86c72d28020f92b85c47d1f6d5c26b748fc11e22038c7d997091f8642a47db57098b3a50c2854c18f04f611f49a190a900220f9cb83c58b28615c167e08f1101c603440e194231f6e162c2ce8fc308fa394c9dd8fb4add30b5cae854db84aa0ac26f7c0e71bdd505eb748fb28ebb11b41cd841a802711bc3ef934529b5003e0cf805d05ba003c9a5936b26f6004c104400f801a003c3ae52e1a5c201c2971d2e3282d5c0e0cb8fa8ae0316f41204f738fbe1f6c9918f72adff1f347db56fd80c603cc06b56fb832a09cc1a156f99f4e0c5c0b34207a5c2081ab7bc21b2dbf3ec41798faca76b30ac9da54059f620bcc7d247cdadea03ac1ce806108da021403194051f5e58ac81c87cd2696063c0ca8197032606447d98fbf1f4a3e9c236861f1f8637349d185bd083a143491396df25915016714940501d611b41728fbd1b8a40e43ef562b84de09c413a8fad2c563f0ab7ac3eb1f6a012c1f492b6ade70e047d856f180c63142b77c0e700e15bb61798fb0add711f41f243a989020ea2b74d5d12dcf0bbc7d856e58c3e3eeab71c0ed04f20874b70c3f31c8d37ce001800f1be53ce60c7819303223e947d381090a463ce40b796df866e0632b0dd61b1f515b7630f8fc2ac3706446f58fa6ac2316441cc847d07cd583e961893e8b2f166c2cb4f9b867a025c0c647abac221eacaf64f8d9f363e341f991ea9f370fac1f78f9a98b7583c62d961b2db713c453f56d9868a2d0ab6bcca3068a31fab6ad6d318720d3463456d386920d1461641b781c606dab68c4ed17da13b408d8ae4994f329c576811b17e95666acc8a18ad9f31bc97c56cd82825b2e34484e0ad9328344e4811b14015b1ea029084a11b5b1c84684471f755b1e22684411f715b1635e866d0cde158c2854d599aa259e46ac56b7ad6e3ad2b61c193027150ee06d943aad8319b418a8d86ad7f0134097567980a219bc1d19678ad7b07844e356bb8cda0c546d556b993ce27cc08d89c68dc30e7437056b7896236aab5ac31525f15ace33683151a915ac6336830d1d754bc697893432d5f00541ef56ada28245a410d8f80a66f4cdc51a54418ae65102b55c9f713da06d44e356a9821e059a612c34918495a9e5948b1516a95a9634084fb0d4d3e461f983eb1f215a8e079807ead4303cc03e569f893a51c2b4ec48f0ab152d608d928ea933199ca4c522f8be648ba9fdc5e727f5516615d94b4a17751648174fdd9fba42ec0bb903cabb706d4aed5039a68a48927efc1771fbd3f4e7e990389aaf194c6ab569b893a13dc271569982ea06e2b4bc3db08195a5601584ab2bd714b4af58526ab970cf4ae55693866a08ac017816523b5257e1a2895f1d015a3e6b3968f1e015a4650d8a3b02362732b47c3f31dd53c96792863d0b09570e07380e51d2508160e0821b04092e3e5978c1503ba2e3a6b4c0571ad20f62acbd5c32b2e2ef2a49c1e1156d11662f4845929261622b46c63d05995a2e33685baad13057ca9c44b1896219b4518866f150e12cc54f89ff03c24942afad09b14554f360f093ccab97558c1c853cd8bc6))) (q (ReplayFast.packedGroup 6 0x11bc7a1922507ca3f0c7dc858b03c500160cd81531e2235cc6b880091f5a0014342800f1f7a134495388d300125b7a007c00702a63c440cd80091f5a001434286f91f760364061800f1ae635c41fe80b12aee3eac7da92b903860be49da40098df2001c0cd8fbb01b2054c788800904363eacabb8abb1f6900260038fa91f7603640a98f111a8e3ef426a8fb71f7e11bc0cb80bb04ee3ec40048fb28337054c07a80068177001c06c81531e22016c7dd83f3017501ae007806b2dda050a05dcd4300061072003c0071f6d01b601c83f92ddd001e7dd806d03363eb413881531e22087410a806b2dc602ec1f9846f1f86001c2c5828901ae01947d281a111060f820d0c19f1f6606846cc8fbe87c3016c6a1419b850a066a16cc1c32775066e7dd8fc100da50b42ce96dc80db3ebc2d08fb707c201ac7dd806d1f723144a0f8fad05b201947d281531e22066c0fb82770b4501b60368fba85b301aca798c5080db1684035941f1f5a3edc03689bf1f8501b60a98f1104f201b410d82d88b475bcc7d9406d82a63c4403696e08b430354158825901aa0acc6b98d71070e3ec220ec3f32ddd0f86b838fad083a375c1f0441d9f6e10741f497071f5a3eec036858b02a63c442c88fc303c609547dc8fab043600dc26bd68500e110762c585b51f8107ae10d81c1006e5bbc0f587550e010f867e185911f6d08161028365806e4b82191d2a704210b7e025924082a7054c7e042d99f5609f4a6d41ab8386574a0a9cfb71f5206ac7d28fbb00da0b647d7962b02a63ef4203846f03260c8c16f92f086470b647d7962b03563e947dd846f1f52064c03681531f7a101c00880d105bf0faca568fb482a711bc0c983f102a60044978415387e2054a16cc2d905be3f0a16ccfbb1f5201ac16c832285bf5a847148fb51f763ea47db83e10f9a3efc3488fb883573eec7d481ab032e3efc7db87cd1e723ee20d5c06b03563ebc079836505be3efc24096f086cb3ea4191d6ff1f710b7e0d58faf00d60b647e181ab1f5e38a47da80f31f520f8403e42d989060a0cb7e41ab9f6e06ac7da81cb809635d20d5c46f2c563ea403683eb0732072c26a8fbf0a9e06aa0e5c39907d63ea4237962b00da3ef42a881ab9f6201847d4800f00d6050c96a82d71f660f7c1b987c1268a1d2c3d0934b0376397404181712df1054e0c980d0817f11bc1f58d0681773edc7d6827100c201b4235861f1f86120c2428fb91f7e02141ce80bf2e064c02002cd971f763ec416b82f305de3e940028fb2816300dc0d540238286134426b8cb8802f167410b400f9f6e0b647d4800f00463f0c1b282df002e3e9405880f71675008e16f8fb7002e3e9400e96e51f5e3eec7d48e4d24d23c42007c0231f5a3edc00b8fa5016202ec1448fc30b22003c0e540bb842a054a011c28506463e9c088802b003a008c0148d731ae2083c10880bb18790d961918fa7005600a404283651f710e7e2e992d886cb120c2e9824102ca10f2191c0171f4a020c7db80b105be3eec23792f285f73edc16cc46f1f75072e1438fb28337064c7d44017802e066c1448fc28337005cb72815384fa3eba00bc02300d6054c06b80171f66066c7e196e51f5e3ec417883810fd1066e0a98fc1021a042c6b98d710b2e185a0a9c2df002e3ecc0a98fb105e2586a0a9c46b0192005c7d982fb1f5a017c0848fa7010602c4392871b0e6a07ec0a98fc32dca3ebcb7982b282a711ac07b8029090a120c7db8fbf1f7214440a9839d0395005e17d8fad00be04247d38083021602c4014833f0336005c16f832308d61214241871b1f6e3efc7dc81fb0a220e7416c841c8647005c084833f021a042c0148d731ae20d9419185d128e10d9630b8017802e0b7e0368fba85b316f419140179f8604247d3819b05f63eb402f8083016235bc1b2970b274a4d2c96e93451f6e1644b088f4307ce3ed41f4801707420e7c10482df05b252b47d886411e22214c1fa868d1f7a3f043528aa286cb1a14084833f021a042c0148d731ae219842b983238482537411d42fbadda0bea0e5c41d062e5c0205dc5991f8102c6058832303960b1405d8d731ae209ec7e185d1197d0c8e058826f05f700a410740bb816209bc014820f016202ec7e1827b039502fe1f996f51e2102ee1378029048209bc01180b1005600740148d731ae2580c2548211017316842d140b184de3eb413c8fc3016218547d682771f6602e4196802b00460074b0182791f8600a46b98d710ba202ec7df84a922de136c08940bb9f5a09e47e185d31f7209dc7d980b9065a3e9c18b8fa91f7602fc05d80f70a9e14440a995610e6d02e67d682711f5e01ac13780b104ee3ecc01180d704f23f0c0148d731ae2090493c85d10556310c1b240b19f5a3eec1388faf04ee3ecc13c8fc3016209bc07b802900d635cc6b884851f7e02e41b7836b04820b5c1628fa906e20e042e8854f19fa0bec5578fa4817309e47e184831f723edc1ce84851f7e008c7dd82711f5e09dc7d980bf017202d407b802b003a0c5cb01832d06463e9c28881530e661cdc0fd841d133a16f47da883b1f56070437380371e2238a47e0400984de14bc035888705e24b547d380f71f6e0fcc0048fb9244a1ef43988de902a5002696a802b05e2221c13780091f5e0e0430841358906173ca0e400984ea23f47e14005833e) (q (ReplayFast.packedGroup 6 0x542226fc4a51e0e38dc26f49b39366549a75ec1d51d794ed60b98e80a74b0d1443953a195ce046c651537f93ba4dd60da9458a6d7135471b8f06a6bf2c245178d0f1a36548467c49b5a3c2046c4da879899232f8c63f8c8715ba54846485355869a4a5a7c9c1911f254ace7a192b28e630b143984b63832250521d5c03916c504d61d58134a68719bcb4f45e1884a5a52125c5e1049549ce2f19272836f064c0db4dc980523722877c33b21dd3cfe3598f3ea66f11d4a34475d88821d7247ec6af11f939ae2378e6aa2231abc888531981b65832980c0332bc14bd634295ac937f120c4df519982e64662949c06725254b5e24e965ca593069496443ff87d60ffa911c33724454a6625292d690eb177443a44798cd2492a13cc27908f1372600e8dc89e7f1aec79f5291867252ba924c5e925210d6e335835a9c8717ac72150b58bd6578a79dc6b12169025604a90d484cb3cec13251e5838a07ca8f1c05325313e4e06e96989f1b049c095805526a53e2e02883a308b60f5a1bfc37f070a1b227c4c523249134ae14485d31dc119463288d2a897f12fc7c683f507e20fb47c544bf897e3e241fd83f71f253e268f183fd1f1112fe25f91e4a5e7548c8dc52e3824a048c4d152e1880a54a24f0c9e114c5490e1dd84ed24854b7e33286eb2b52205c31a94a0a5bb06d41d852b989f63dac3e252b3a5160062698cd3110314a869bf95c6a51717cca674fb58c023ed293cc61f06f549a62d7947e8a0f141c9af52678bee20aa926ce2f09c548ce2f29608a40b08349c651f1a7b246828bfc679229f180440f919ca293141426350c1a7f21a3a854d25304d93f0e342849d09b93f062f390989f7f18741ba4fbd8be63bfa68ec5692c991d662f386ea8ea7199c2b485e9249a5282372d3d31d0112fe25f91f08b07179cb0c43b3823605ea15ec58328c23eaa0f4c5fb0c02347208bc2190382017c122803d01021d641d987070ea61b940df8f4f03d20af42f28117251d3eee2f18ae69f734b5c21780d71acb15146b24755853a1d527bac66d0d023dd433045778ae615dc12049338bc617ec49994a49f6f175c14486169f6b499c3114fb38c02134265fc4c3197d35b602a8d6c9f6313dc29c855e9f5f138c0808b169f5b1ea498b48278c0242cc41385929f570aec1684fa983c255b42ae428b86020c0c14583229f4f0a84aed4fa589f64a727d0c5690c813e5633492469ed7127497484c500aa0f5c01583a70746137427181ad25aa050c3e380751e8d3d0e2f794ce9e7319dca294f118ec61ea4110837503f25432714d3390fe61544aec4de983c2178c334884b0dd649444109281096652a42ae4de783c2351a6c2c6010cd21fcca1988771b09375e25292a49b0b152c8ce4d73807e0efcaf2808c9a8f19ac42586b510421e1cb4685829a6b0aecab44d318f5e3a0248ad0c110ee21fc3bf87930f5e24549cf478b8cf60d2415c866b0fe61ad49ab928f0f161ea43cd853125ea24567408d3122a1104e2788692864f17eca4f42f5a0c243c47fa909d22924534222841281eb0bd433783271b9a0a3c0d78d471ae60cec0c68103090a03d4ab18915274103d6ade80f486df52ac07a42f5864e373414781af1a8e35cc19d818d26d20bd41b7815f0656348436e8d990d0a34d433084cf899e159241ed2b30dad0bd614781af1a8e35cc19d818d02060d5c84483271b9a4da441e8d991a6a42d417a8d56907b1a2414781af1a8e35cc19d818d02060d5c84485230a420c9c6e693690bee14bc6cc8d350b2e0bdc16184e31b0a56f407a833f1bae20f490886d69baf0a441c2951d0c49361609284c32bfd0c9e14781af1a8e35cc19d818d1b0a4da4193833f0bee379a193c0c3067614bc654880f0db20c9c2f88dd725160e526c2cd99051e121403386851b09379e1b488c69aeb11a421a4d73851e06bc6a3832d06d535c62378e4c9adf064c0dc4d478312593ca924d438b4615f493f94ca87970aec1e54b858bba2e12683d2a119fb21dc18ec7930ff6481418e443d890210f25afc16702da06a42934b5d96ba2d7c5b34cbf80aa4e0c1ec4b5f96be2d741da8b6096bb2d745af4cb993be2a0c08d8a2c989758949aa94a498371b74a5840bd89e61fc43e493050e920f7c05e80b303712d8e1fd8f6b26ea063a59dcd5f25be34da55dc189009a061a557c53f09c923f62f893f09107040c0b4483b809a029a3e6c5ef2a5908fe0168239047e0a24440458583c2161416a470b807e03740ba870b02a11e8602492b68eab179c3008c771b411cde33592328e671ccc878914f0a9e4532399c7330e6e086c87b854f22fd1cde7ad854f1f411ccea74917a8e6354e41ab81090d2350c4183464187760b8230ac3d1099518462b985d1aba216b22e7c33d030d1616a308584887b0e8c21e45a38056008409345a1835205ba25fcf8d07f23e521c6c66d0d061b6ca3e929d2ade0c041c684bf189513462f185690c46520c2c042cd849217fc16643e1a496577217dd4950792085611b802e838719bc36441a18be6306a0cdc65d0c9e0bfa0a9d33706920d3452240bb86760e42058c0eb1bcd003e19b800e80d703c412b9412801f027c91140078bde3962002c2fb000a3e9400380d902a63c447dd8fa91c9a3eda004c50106290016002806b1f5900167db8005260a3eec0a98f1107e6) (ReplayFast.packedGroup 6 0x1ad43d789d714b629fc26fc1b51d01073e3359472829b0ce419a833d01f2073c0a684df09fe13ec9b58681094a19c429784e68ce3073cb2a89b50d02129436286bb107a19c420885270a5a57ac2a296a9003a367c746483d949e27dc1a2883d152d19c651a9655136a19c443a8fa7156528d65108a2b144a488451449b594c2296452d8b8514c519c64f989ef13fa2e144fc44df89f61a04252833d066a1b1435d92a503ea1514b548167003a367c93a414d839e1a042528aa903ea129434084df155250f420889b50a5e28d45178ab5155a407c5fc8b310ce20532556cb2f155a2f8255acbe717da2fbc24885fb0ad6474a51ac66b146a2ad4574856b1bce2d3456f8b5295d332c4a3a8c94956b32ec6f38b58946b19ac43a8ab3156a28d47d38d0e956b2ddc5b081b509221e0251ac66b155a31c451a8c86907b0a842fd883c95672acc56e8b09155b0a842fd8345107921d65748ab50ad62ab456d8aef0576078443a4aad8ad6379c5568adf8bf612448e94ab5956a2b7c58181e105760d144f086f095d319ac5748b0d036a379c617834516952c366f38b7895d315ac5748de715df2d141a285fb2a7a1b5a574c66b036a30bca3987811bce560c1a283f7168128d61509006922b31ac65294ed15d11556334866b1655073e34084a50d82140420b89b5182a2bbc20881cf0a5e234c78341cf9752371c0e78555146a2c345c08b7d16e22de448a8ab4961b17eca9f949916f52bbe252852d155338dc2714a358cd60a8442186010bf6344caed8b0c8aab28bc51a8b310542155251ac55505422ccc5548b2b165e24566c281b52a2915562fd883d0c4a0d1441f904917bd073e5d481cf16522fc48bf8bee839f371c5d4866b10ca1ad49088787039e379ca5c939f18d1073e5ab958116b103e619e83350d8217940e78689122a03e420b8c03182a3272132c5e316cd03e64cd86c506720cd419e80f9039e155429c8545146a129435d8aef03ea0992577c68915dd28d651a8264982b12940fa92751c6e10042714c018bc62a7a577ce372d520c541454acd8d121b1435d961d19be533248ac99b01f2129448a8c9c958f531ca568468946b12942b981f52d523cea4cdc5e518051aa62da86a8922b0cf419a85e1085257ac00e83d924e91e36150849125b91cf676291e08aab073c19e833501f2179419c85548ce3305456381b517dd155625285271e0e38dcb65855509fe327421485e318ea326ca5c8c0126fe33822aac4e90aaa10a42f194b919d2336c7cb8c008aab13a47b785e32972176c7c18f9719f109962f185db26bd073e0e780f9067a0cd419c8aef0e7a0d1436082650a72158a132c5550ce21cf419c8335067a03e40e78aef094a143413281b50f1a24fc0a285290a5e24544e6478d867a1cf44e687930f521e6c43f8fbf2675099615d850d147a245429781971e0e05144cd87950f364a043c6887f059e3b0499d847f04c9155619c8335067a03e40e78aef0ce20aec39e84e9094a14341bb87a90f5a1dfc3c98815059e24fc0a291ff0a5214bc2aa8a35023624545664a35922a311a338c67114351b9637286928ce30ce419a833d01f2073c57784e90ce2073c51a84ff146128d6514833d1396073c39e81b506720cd419e80f915de0d041b3830b21fd1cf619c873d143d19c633d834d10e61a3429788551e0e1e4c338473d8672309c51a43b38e7a0eca613c33d01f204ac19c8335039e2bbc1b3830b069a41dc5e6d13114b52bbe5228aef143a29ec5198a4f2426273a577c36709d213fc1878aef179230a46188a7b1f2d2bbe50e812b14f60d2483b4a7b939e046c525491586820afc48a8df6936b14e426f41cf81f2179419e833506721b040e748d39c6e13822fec52f2979073e2f185db039e31045778c9b1802336c08d9213266233820e7c1cf0bfa10a47b78c59161233e408d92132662343a2fec4a50a4e14b4708852f028a17f45e98c49159e30b44da8c548bfb37dc43b877f0f264e3c5f18c7f12a22b720e7c4a519463eec65d8c6918722fbc08d81f5028a4b0c9c740f9894a0cf407c811389f631ea07cc33901f20cd40e68ba30d761b1419e8a7b0bc22f3434484a5039e17f4974861526d600bc63796cf0606044c106939c8bfb0cd419e84a523da29ec2148c9c839f03e419a81cd0d761b1419e8a7b0d121294613936b29460a2c2a296a903ea32720e6c339062903e619c830d14f617943638339066a0cf46c48367094a054c07c8861226e43fc0e690a71c6e04046ed8528839b371ca558f77067a1aec12180e3039a1be437d81df0e0e04dc42280f72006028409341cd827a17f48c0915b1b2e234c0e681cf268503e625784a525d2132c9b5845b01f136261b38dc7094a14b471b8d8902a6469c87f90a7234a3ddc23a80e31c9a46a26c4d4c708c903e61b3815320ee43fc853900301f2362264ec5e30bb62a725e6c689094a0b0c953830326d6309a53dc3350bca1b045e696a514f5300e2f18a7697bb17543304a7b944629dc53d8a49177e27c25e6c6c106720cd419e85e5179a13e427d85ba979b12949959331022a309c63d8c03179a2f7263dc68124ca138a613d32b094a1a2427181011f192f765f4928718c12f366138ac3179a2f745ff8345036a3bea613d28718e6309c9098ad69807300c57a8c7b193a4dd467153c58276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a455483a7029a0c6c2b0852f0692550a18dcbe528be1df42b092110a1d053619a83a7061e2aa40e6833d022a4c5418d8349029a14bcaa1431b97ca1b5457041cd861e1b042748561074e073419a833d01f20c3c554831b186214bcaa1939b10aa0cd45e4866b0fe6178cb69431b868a05342978779063626cc5698c5302922a1c8f0431b868a1de408a931506351de65e78abd0ef22f5a18dc31b02362ab4626817310e90c6e15d834515a6549c43b879306352ab608d8c450292257a554c1cd06724fa2553c3fb07da3cd2543c7990f36200443f94070a2d29661509316946b1504b66479585422ada0e6c33d074e07343ca8a3514b2073c543852f152f0d14aa14a87861e0536274814c94b307341d3833d01f20c3c3ca84e90d824e6452c866b13662a4460089e30292190252cc3451462272c3bc8a26946b4b5c98a812702021a24b4d4795861e13a419e8379067a03e4360830f09d2158429781cd074e0d14b2a879513ce28ac2f195368f2b1e544eb89dd1bd2271a3cad6550f2a2a2c4fa8de914f91e5615d81490c8245442f1879529724afa4e8c345054253c498b8cb9145a26d6a3387a8839b0cd450e81cd061e13a419e8379066a27ac5258de914a104be0158021025d245632e91288fcb178c2f28c74839b073418784e90d8259c418784e9067a1b1435d87e525ae4c54093946f13691f9619e833501f205ac095844920660cd419e89cf089204ac821817504ba00121d3c6bb06720cd43f28915074e28d4362833d01f20c3c2748379262a045496b8243059e1df43c3936710be296454389d115d92a1e8b982ce94b34e6c91f4a35856e0ae415d8f47184527466578149127e30144dacc43024d0e9e4da857b0fca0c3c274864f2a1237c41d3931525ae00bc080914a936b26d43f2833d1a864c524dac7e5061e13a46f88567122a0ce419a83af262a15cc08a89b518d232ec15d85db251d26d633591e6922b0ce419e830f09d21f941bc8bf52132178c5f748d38bc6379a3f2c30f09d21f940a643b38292046c1d947ef8c1a39623f2c0f9067a0cd419c852f14ba296c4e88a450932052428b87fd250253b450f478b829232d49cf46338c661d223bcc1491a0d17e663785f88dab046c640467181d20a9c3bc81bc8c674c8c68045f98d124c44b674535893a516a299ca7d0236289a224ca7b14390c3e18786c10ac90de624e8c7a861f03e419e833509fe13dc1878379089214cc339868d10aa273c3c990e48a672bfc0e78afd069e2b82224cacb157e19ccad4868d068a217c95787af0c3a4c5a1bcc30f09fe13dc07c833d066a0de45138a1d1462052433983450d1a21543c9831e86f30de40e7811b14f61cf40a48a7c86f30de45438f1514950de67cb8a9114ae513415d81490fca4d9c8a8434fa9de5132187c4f709fe03e419c833d066a090c50f8a6513a23b4c3398a5d1142296c52281490932046c25b92470fca1fbc90887f926ce1d0c3c3851b0a2e14cc49f92a31dde3eac29a834f089200f406e85f8829b1b042b040f98c660cf40a686c1066a03e40bd91ff1c6e14e419c84a525fa04ac1b3830f180a41dc0e7ca8713c6046c518417b89ee4cc207cc339066a0cf40a680f902f61a2484c8a99180a0d9c1bc867114ca542c0e746719596542c5fa4379861e3a820e7cae10f162b4a0bdc17b029a0ce419a80f90c660de453281cf094a295c69a8a30839f1294294852f029a0ce419a833d01f2090c0e783450ce218b433586d518324a84565467195321fcc40895c713c50de62528529029a0ce419e80f904863b4c375928106f219c491f4379866a0cf407c814d0a5e234c52b8ed3068a587c4f18ed3036a1e0430f837891a73b4c375928119ea306464594ed160918ce07c909882f705ec07c86732c0a18ca43ad527257a4782319c335067a38dca75417b866a0cf43198aa70a5e05140a6833901f2090c0bd4641868a21949ab93670c7245420bdc875265613a40e7817b0c822fd20bdc17b18322b2cae381b51a6105ee1a2866b02f5073e645923f15c22f940da81ce90eb3b4c3f986eb10ca21ac43b928126ce1d0443a8c8b247e2b845f295df190121d6338883d868a47448a84671994e4e7c5fa46418cd621949b38a6523c2295a319c4a5067a0cd471b84e68bfb353c9c7448b868257c20bdcd4f127d053619e8335029a1a0425291ff0a7213fc469414d866a0cf40a6883d01f20ce4319817b17b22afc5ef8be1209206d43d4837b05422c9a0bdc339066a0cf407c814d0c66273c245866b067a0cd441e80f910d6205435a87430f5e0ce46318c7d036a1a0425286c50d765224614812b14f6410c0bd85fd251e051427482b7287a14a433085d51599122e360883d0c66273c335864118c2319c35a884b09161e1c3798c5f1752245430092328c8318cc4e7866b109652d4410863d0ce231cc3208c868ce319ac35a87af036a455c4f546338d8218ca2fed5c70bfa4072319c83d0ce2272c43a863320921ea4aae8e808c67301c1a281b51d0230bc3d487a70c5a18cc3c992110daa17f48a8487597d22fb45f58669109620842458be717522fbc7d08bf0891741244088669076a122c27593350ab205e4a4846718ce220f625281128ce30aec335883d296a19c241ec9d7057652d433494570d6a4a3c3d789d129723a040f096aa8ce3) (ReplayFast.packedGroup 6 0x6d41bd87a724222ec20d8c6672b0504460e6814d01f204440d88c19182614c40e68111066a06c45f2832501f2304c0a4833917ea053460c81b503660c749df41b397ca0d145fa41b1867207340888243036248fc19280f9195e05240d985e319790c3e944925e83670ce41218321247d06c619280f9039a0444548833514ae05240a6830f15310446192814d06721b04363855306f206c408881b30daa045408d8d03074e0ec667988d316d90e9e19c814d064a154c1bc81b10d82044436381b306830524187c1b512bd06ce342814905762ea41a0939f0efa1e143fc8741254605fc04381b316a6234c65841b38a9a4a3ca05851908220c3c23292b8822306c41bc83250aa60cf419c811103660d0608a811b1a06296a0d9c34f0a6a296a088c553064a06c41bc86d5064a0de40a681150236340c53f81151a060de4192811b0aa606c40a480f9067a0cd40da8341022228ea0d8c379064a053419a83390d82090c24581b1149e2ea40da866b03660e9c1d885e3168d06ce5a088d318e106c66338ba918be12444aa89570cd631a42f188d310d6121ca199339102a06c40d9827508e64b1a245c379066a0ce42458c6911a62cfa245c379029a0cd42458b4511a6321a245c6c106f20c942a98ba9067a0cd435d81b50cd6122c5a38b410bc612442988780891713a433582a122ae38a43d685e30bb620546388c8f09d612442b98c7f0aae4d0c932852f2b450de6192814d066a0ce4360837917c22f642458b2717c60a8433385e31c51122e5ec81b517522f6c1d88b2686f31b045d48a2106720cf40a683250aa628ac24583790e7a199c2f187f309bd1cf63338b2f0bc61bc61a2953686f313a45f684eb06f22faa245c14909162fb40898beb077214c4b18448b891614d627d92650a69122e333848b180e12641dc951089171e344f341118222432485f86a521950d061a092950915154e07c833914ba053407c8325144e2a244fa81b515160cd452682bb03c20d14378432581f20cf44ec814d067a276c3608335067a07344e5832517522b8458585e32926515a192c33d039a278c19e832513ae0cf4089c49d02250c96257873d0aa620443f38325289a274c1dc94b88aa7154c39ec4eb13a5154e29885530922274a1d8c2a109220ec2299caab1f76379c573450f8cee55320e6c533039a4a1c28744df8f52137a372c48f0c551b560a4939f0c731df49b391e08a1f14cc19a814d0a1e07342b085e3190d15863328f308a1f0cd42b081cd0a660cf40a686390a1e13b43458b43279a3242287c33d066a3e5c56c81b50a1d18e62b083350a66073419c944b18c5158619c8335148a0cd419e89cf0a6607340da85610a1f143c1bd933f0f5218e4a7c450f836a36e4349885d102a143a2b0c4e9066a0cf4278849d098a0ebc9748055148e049c6e3810114922944a5d945b14a514ce15f814d01f20ce40e68335143a289c5148a1f029240743a087ad09bd0c6e276944c857f0cf44e5425d89f204aa088c16d02221b920e6c1cd063603e419e82bf04ba14cc56242bf86360734512425d829a0c6c51482bf0d160ce47b88561143d07360a680f906360afc0e6811506724ba4274825d17a22f3c2b08bca84bb0cd419e80f9022a0c6c24e825d0daa1b960b581a917e51b5624e84cb178224841d786bb0daa1b9451746d5893a185426583c918de156448a8f468ab331bc017857b1e8d097619c8335067a03e40a68115057e0c6c24e84cb25d213a45e0855904ba0f5c00e805102da1cf436a8bfd0ac22ffa36ac6d514551cf6345833d06722b0418a8fcc84bb0ce418d811517824ba4274825d0ab11b9651586652b0515665f38be90daa2fba12ec33d0636272c08a849d0996097419a80f9067a00ac0b686c50d121aec6158559057d1b562f492de8ab304547e682e9068a3f8a18dc31b057e053419e83390ab212bcb68811b27422aac0f08c208ab30c6c19c855914c2045497484e9151d156619c831b1946178cb298b4e86370afc08a80f90ab22f0418d811b0daa0c840a48ced2ca62daa36ac31b022a15645e085e3296d188689f91870432459218dc31b022a13a497482bf01f20cf431084ed152e14c457b4621857e053419e8ab1177e2c022b0c5312749156608a868b029a0c6c27492e918b5143e310855886370cf418d82bf0576277419e96bd1e950c6e18d82bf036a1b921d3c4911ecd0c6e15f814d01f20cf454489db02921cf215fc335057e19949c38a50857f0cd419e811509d24ba40a682bf14f62f7a15fc4ed15b6046c5f041cd866a0cf40e689cf06720cd419e81cd148a0b5c08a814d0892293c97481b509d2054c6df41cd8cee19940a6833d0672073415f96d1270e56a418d811b17dd0c6e19e83391f750afe07c8339067a073408a8665066a0c6c9c382bf15cd0c6e19c866509d24ba436a87f3061f178c65142bf8cee1a3442a879305ae0afc0a995f0857f052452e41cd8ac21b520a6c33d061e0e9c55481cd029a0afc287831a8dab21549d7450f89d2143c2b0c79324150c6e08a9315039d0afe0e683a7029a0afc360830f09d22aa407c833d06361584167877d26ce482a2b0cc13159605249c7879b10fe4e646fb431b839a0e9c0a686c1061e13a418d450f8d8221dc9cc9526863719dc34788530ac248442979526829b073419a86c1061e)) (q (ReplayFast.packedGroup 6 0x56fa4d9c511036526beacf9444934730441eb497f83924eea004c00912fd1de600487788d8f00243634639801218e239ec0090e7915660048558931300248f145f9801217e215fc009057d261e00492e2930700247dc497b8012268a4bbc0092551003e004800e92e70024a62496f8012572a4b3c0092d2525360048c3c929300248b749458012561249ec0092ac524ee0049222921f002494c48ed80123e3a1acc00906b123a60048c3491cb002463748c78012580a45fc00923b522ee00495d6916300244e148ad80123142454c0091d21229e0048dcc81af002406b402f801200ba251c0090945226e1dd8a6691331bac940945f112b04549c948919f7a3d0c0e946378bd2177466142e18be64fc207ec3bb01fa18d431b946d05c121e62b98ede90e70cecac9484d8bc60c82407c3c907a20852376c009066e057ca22843123b51b2e026861485f7002417d83d129290e4e2428392829733240a58cd28d5b002431c957f005d194619b9302842b00241eb81f502ca08522bfc66106db002436542ad8be21b220f8c00924c608ac31c40cd85de5742013c3c90989002601380cd09fe502429780091e3e0c24453889b1122117433d88bf229e22ea066c027101e14bc43c88a681870e641df4027804e2242033c5bb2d59019610c8d4080c707fc3764059806e58ca013c8bb118e4f3444c4025a0ca3cb410d90548037142494e4009914e0db42bf833f004e0db445d8059114e224400480cd0186019c03280630036009444a82ad03e20a6c0ee8f61224a1a9434d85af2afa53d22bfc36d11760164453889100120334061806700ca018c00d80250afe225415681f1053607747b09125225e1a6c2d788bf29ea5034174881d1e2115fe1b688a7004f019407c850110f23c8c34084e30a5e203c36c921b004d15c619b950e8a1f4b2c37c84bc8a0711bc1ef436d862a0162152c81d0efe5a342ae414f8572143a09dc33d014617cc13640fd8bd2490a067c5e90ad2251202cc8a700b2033c46388ad01fa140c6e38df12a6622a41d78949117d03f606788ad114e13e49e240cf9132229c1f4805900120db409d8571118e03f4067852f0ce61a3442992110549033e3348065019e139c44d8497094a19dc15c920d116221540a787f3109a15fc45d436d89fa0db230bc19703710a96033806510e637dc19f82a486db019c03288c7281214bcaa1833f06920a9617e889a819f019c032865125f9032e2618c0c80b3019c03280590ca2243cac58ba280b3033c065800900b2260c2f182a5267621ec37988ed0c490a9603385f70c0217ec4c394411311033ea8980cb8d5a16bc06680cf0c2e030c15980cb129a2394300893b2315032e00486ad0b5e0334065836d019e185c06182b307d20d240338063230246bc8d28f7722b60a8414c82a51c8d1ab635680cd01960db402c89671279002606680c30036009447482b303e600240338063182d259e0338065278d00264b9896f0012259a4b7c0652812452c297950512de26ba4b9c96709fa259c0329409229614bc4b7897b0db22ea4474897722fe25ca4b7c96f24fa25da4b7c06724ce4bb24afc0552c5d255633391e8858f1984197964683db07b47ce82c723e524862eb82892c8d07b60f68f911f3111e623c82cf0c7e475248ac5e528f12116222884490eb565c5c747ef8fde42ea0bbc87502ee05d48254875800a05cc7f547ef9fba05e40b98fc88f2b03e413645338a6604e2068d2f1002203423c6c081010a3f5228fc51f09023d322e1c5fb0b851de634484e32296195c32f873c8dab0e6436a473da402515236ac06108fa4d1a363c6b10cc218e625684ab005d189e8e5861f230d154e2f984688a6b2c8c14f8b5a8a6711f4b8644df8fde3eda245c071260200d400244878cd6046caa5444f890625ba1d9c08316710e9e1f98d2c8683012c1ed42bf86ce580c9ad42bda4ae34020e6c2af230906ce99b8d8d244906060c08ce90bda2f120c0c5eb0bd22eaa0a6c1e10795044e2f28864822310a400340f9867a0cd40e681110366044c07c8ae10576053457e81810bc62c2a0c0cb0b0cd61bac40b8b0f0c4e15a424e92090995053608981cd067a12bc0e781cd067a044c07c81b3066a2b8415e939f0efe1ea43ca931681f305340e6811315320734089833514ae044c0e680f9152206cc1a082bc82270af40d9833d066a1b1c08982bf074e121c0c08a4b03660af415f83a70682121a0c0c1b50766046c24c81b50cd6122c3c287870e821fb435a81810972021c1d7844f08d22922245c11b05aa27ac0f08a50890f0af419a833d0222044c4e389d1139d0e9e07c81b306f727d44698a8a857f03e40a6833d066a044415e81b31512044c15f8c8915b631f408d8b45190e0de62b48fa8857f0afc1a7cb0111a62ac215fca7f029218e4a7642bd836604440e6814d067a0cd419c82bf18ce2b9465b8cb30226328408d8cb10ad20af45a942bf81f20ce419e81b30222073419a82bf195e2b8c6568c650226327c08d8cab16a215a415ec1e10bc60af215fc339039a299419c833d057e044c52d42bf86720cf40d98335057e29142998149076653b42a695670ef90afe19c8335067a06cc5229131069d06ce19c8a1f066a04440a682bf0366279a192ca21145213ac51241b3854206ca18ec667193106ce50e8a29145a) (q (ReplayFast.packedGroup 6 0x46c67f895099d303cc1364ba58bca179c5d241318b4604c2338c27306e619c266ed1a523520fcc7bb4cd38d12198427182f100e9334641d80c70481274e4e994dc999b13f45964cc9adb22d3a663c6dd2ccd2e8691591368aff1abc2bf4535974214d2491c92321a5330e24789f097430a845d04cc199d2341420a8d1a9387108c06b42b5938654c20e4c1c91bfd013e02782b4997b17946704ba1853a2e8265bd6ab221509962f28264996b179c2f18b1c819f0eec0674cb3a70a5bf2658c5e72c692cd659a86ea9853007c052414b9852052a657cfe5206e001253acd4b185615f2533ca7514cd107601b841c995b159c9044cab847e00ba294d39d25d614a2653c4851f6d32962f185e7173932862b9872a993f10a4a1289829933422c79e4c958cce59d2648c36d1581322e64b9501187d322666c8cc5082a332a552c4c3191129a62fd8aa494cb179c2f18bc493c729944f1489b94d2226c5364c89825e2ffa642c5e70bc6284a605d6d50772302a566d5cf2b6e2b347674c818c7214a263ec5390d5931ee0af84ab086214b263ac4a7204131ce010802d299a1b1c357843898e3331c66690a098df3e1c8ee83f323ad30a66378c7119f5302e6058345069230a2144c5ef0512175a638c3b5077233a2637c3b707723372601d20318052a662f285e319d1299654c81b514c931ae3578c84875b310c1d64c698cce52725edcbdb1ea51c566f587150661319e329865f25b5319633c8fb498c702a40c44bdf8e2a2f7c66a84e698c310bc71f4c5faab22aa2215cad30856243a62cc5e70bca178c5d34279a3fa45ec8fc827923e5315e2dd87268eef47dc3bb8fa298a707a48e74c518c1e320c8e74c4d8d0a25ec2d64c478322064c39492d10ea1311658b802b2af1310e9eb802b087530f63428fae986b447c1f9911a98671abc2b98aa8986307fc4ef4aa9a28e2aa40174c27a9a63eda612d081210a0fbc8434c23aa3e3cda610d08d2d8e420a60cc6af0ae64d0a60acf2904323caa609c02b07b12d96248848d16c9300e662848f199d299e533848f14d52fa65f48c0294eb12442468a74885710ac06b4c0198023d8a601d1bb2a8e3dfa600d15f07e6458a144c28904712c8e0ff8b2297ff01541ec4bfd87a62f8a5edcbdb220d2fe606e92f6851f0a3c9c44bf5806a00cc0024bf181c606f23bbc3f323f91dd63d1877507d61dda5f6d1c51f020fe48db4be3a5e62f8c8628f7c97d32fa47be83f11ef52fa61fa91fa97cb3e048e283f323792f8ea8d83eb1ef12f7e06a9362908f211c3154bdb87f244025eccec706051606334884b10420ee42c0863b286d2f5e24e8bc10d023eba531c49f14c60e8c2964bd1a76625ec4a6459f827609f42cf4bcfa3c24ed49cf4b3f8cca4e6c9d38b3f0dd52d4e34793a716a512e631d84b8917b123c2f292332d3a22f4315847304ea065c97d4bcba98e3d8a5e4c5fb1229298e24f8dd31571290e5df8a43177e19dc531868f047b214c42f92110f5e4cec11e861d21312efe2ed909897470784aa94b998bb61fca5c7ca95091e29e25c4cb5702be590a5c2cf0304d92e06a6394ab03192de6ae68f3896ef087487c4b71aa5223b40d04b15962a5a9c0ee8b8896db03acafd4b6baaba272a5b3c9dd28522982558c653156103f627680fc96c30ce45cc4b5b89fe4cca05ac0ad01692d0e0758b42968303ac5a04ae981c635c2260c4c115d12d662f1950296af00ac6e4478d81061e32507c4a1141d0e36184838c96a7199c37549498d662522424c02b10912d4634092b880bb01747b94983894a260a5a6c4a523d902d605a8df2969703a4b7d40b1832e02c2102c21b04092d1e2f49590968711bc6e24b41832e59a259fc5e30bb63162498c9311c652b668db91bd07d64712565c0a100aa11a2098cacb086e034c0988ad894e70ee41db8a72959b034c5664b398d0a127427c8b1692ef1ac44bb4b3180ea10f621e84e6965f02640c642b584c60ad2594c4a516512cae36e817a96531a142958deb09cd2c2667c8d0f2a422c22593cb752c25058e0b18b270a56197c8954b2782c614b2591d03f1f963f7c85e4b0f8d0a13e424e8faf17812c3601584a7162d2c2e71784e496072b2c99541c38be6070a2adc55b1e4d151624e85270a5a2b042a296a892ef12944bb41618c7205842964afd89de2a0257bc09b08c92bbe027805303192b962548ae495db1b749164ae9820e30321bec37d1aa52b9e09f830695cb1a24a354ae382363e5216dc2db15252b861e388e895bf17a43f94323a8a20c8a56dc49d09cd2b6655c848115952b4e2528d64959b4c4cafb8ab89597127c8f644c9893a1322562c4f91f85132627c84c8958319bc358849f0cc103060609328956b596c0174ab38cde128c4a64363809a09b21b0c36106c6035a558c65f05f2139a31bcab10c6e3342558c6370bbe3302556c6730a6249c2555d2d709ee0f5c6f8477985820d5c93b95388ab31abc2ac4461827e1de21e2c3c508c12aa62538976952f0c448e44a898bf648ca543c34d296614c40a48cfc94f713dc6f84a5d867a293e0518188949b0d349089367252e14bcaf88145157117f60a485fc948f1b7405d4a3b94e2183684d8a6c8c17182c30680d693b330946198c25069a317a4e9d227060d27463339044939f315c6d049c390362034a9a445f88be) (ReplayFast.packedGroup 6 0x3b6c33049c386660d5c1178b55012a15cc4e185ef284a37124e1c38d0a4a15cc160822f0d5e3d1c0c04095846a08bc1ab8333012a0ac41c884110a4a15cc3439539028a0b04117838d0d5e1af436e8661092e270c50c939b10aa1fec28d8a911f822ed2548c51b21324d0c2f38d53171a512c5d64a198ae61abc9a181cf1522146c3fe9281143228c4ab289fe938754e416086af0ae61b741178095137e14941c6815713863d1c36e8d2d030306047698af713fe566429d881695ef060476989ff0a76205c5e28bb3175649245dd4817853a487a29dc817183a56d45ca4095937e173429285730d0e0b04117953906ae0ccc1c686af018a032429d86bd0dba1984a66888b1e9a483c57b80951be2316c28585bb18f114ee06480c5137e54e41ab8333071a1b24324866f173e489c0b4853b0056151c21a8d1318260e440358468973f0324199815b017601ac0c69383181a35d229dc0c5110614ec337939b1a0e36ba29dc66f039e36ba292c5730d0e0b04a9c8357071a1abcb448ac102ca14ec21489bf1c3614943308d2d039e04ac6d7453b894a1a1c160857315825a24117835706660e3435786610d861af40f7812b072201ac2328d2d039e368c6da8db7000a205c222853a96ab37041c8481796fe30745e2476d8c02335a14dc29d03fe342caee424b8536092a2c1c1e10b061db494088172bda17fe31e855c8497076412585ff1a112c7658e8b55053a2e7a5e7c7af0f0e1e6c5e74be7a8422f9a5facbf500dd30d661a8f5a80e7038c0394fd784e20864aaf4fd58e124d1405f858b0b653f360808c2b13113f2e35f84688407070408b821904052ee65dc818c962b2c54b538bef03b22e7a763d41111592cd65d79573181128263598ec6933f19bc7ff8d849263178c59a465b8bba199c0d8884b075e20b44984163866e10a4504899f02c6196c04c4fc98cd6552a2cac5690b293eee2748fbb21360b6a7e1c9f309da27da7ddc5392a813ee612a81ee9f6b113491b80be9f57215442987fb242214527d3c46d088221a27d0c32b278109860ef930508f65abc1304a07853a0a845034f99947a0d2452f4c3181aa4ee24e6cc311399304e00e8c129f2f533421a4f918dde06326cfc01d058a367a5dccbb92b793e3eb378a189f0712142d64f738c0232e27b8d24103564ac417f46a9a8ee1aa258ec2a1053e2c727b7c9e5053e27b27b3c4a72c7e139c7a5c4810a8d37a619e90a882ef05dc86381771fae40ea612c8e5005e1cf47a08f3c922b1a244728915005d2dce35882e0966f1a2461248278cf2209a571cde92a5124d6095909723ea45f449a8cb8956f2cdc55b8ae316e53cf616291149e7310a4af54f358b6644d256fc66715bd327e2f58c68968f15ac2fd8b468c7750dc31d89d0871b1acc1c64323945e078419149458cbe0b0c162965b098e25140934b218bde327a191ca2f03ca2c8217ec6830cda0c8c17e4f3193e20eec4f94edf9dbe27940f08a009e5b316c285814b07a6300c8f5430183ea4a9471b81a92d520c02612c2c528b9308e6128c22871b0b041ab833307193c8ea66843a9e2313e4783894492bf04944af84ca9e0f04941e784ca819f199c0674f03804e23a41e8812509993bee2f185809dbf0794b2b4c6983ca199c6344ecf8bd65752763c2c117a13b16b3e80c29b0b1abc6c24ec18d0e2f0427c8125130e16a410589449d4308b43564cfb8aee4f6c94142ad8d5e0ab22a9c09d19f50f3605083cd0aa53a4632f965a97ff529c5174ae186ae171a4a2cae112890f661ec8bff17a93a3671f85ef1d0208b40f94e81813e43626f4c0a3067a4e4c6f481888e5715cc305872a9c9b027c86a40998bde11942eb80990011329e65385d69c8f109c0174e3f81460cf42f7813b27260624114822d02060acc23294c908d138a619b8a090cb60e4a356cb930d5937fe2bc963e98d31bacadd8c689be716c40f64df1824a2f526f4c1031819374e6c689889b9b30342344dc9880254a26e2c60b138536fe19d857b0af2003c49d8dbf00aa06326dfc57b0af217bc00785d508cd28262148a08938717bc2eb955b13850e4e35784290f9a267c0af816307253416682939a9b4316ec6cbc3111d75363601690f4960712744ca84f92cb60f1c57bc237127526060af86ed024a257c9894887a806221c0c3480f88522c0a0bec08702f905866e381608bc357449764215941e127c98986150429058624f880f24e9001e2f7822f130210a42f08007045a00bc0b08af70c15324e3d88c92930302841e694948a2b59944c085149b13215442f877f0f261ebc5e74cd199a22e12656ca7b195a3d1a128c1dd04a136162b9894c9ae3180468e4b538cca2d4c31a90449acb17c42284c7583ca02247f74a7394ee2a041da8a6c913729cc44d44a18cda31d20b0c01d02c10e9e10e83a6804f128401349218d5e2482163d395058d0e9e23783a6829b178c0a6444982e21122385c1910e15354eb6485eb297134d60c68103211134c627795169a5b266c84c4d278cde181a68dc0c71a4e0e42689c4fd28b513c627895ae9a0f52e4b648d05aae2215267fce551cfe086c6b34cfd8676599a48ac13f0515114648a8451130317dc4c04cfb824a0632098c1312625133e267856299eb0d5c9964cf388021592676c4911559260e114898295e7176c2f28af292a3)))) (q (q (ReplayFast.packedGroup 6 0xad440390f2909f213c384493f8fbe213e9a28e6a900f3d8c20e91628ebb433c302d63b22c1166e06c80c51c06023499b8a18889f458c15a915f01de3d8c879841d89aa2ba484f439f81de3d8c8af89c301b200e403786f922c60b769828e6a856b458c8b382b50a9e43ca15ad16722be0ad47fb90f3010201848b18471138603640cb82dd01624d2c3ed8605092a3d8c21f8445089a45848ae804b22d2101449f42dd883a458c23889c305ba3d8c079915504e6456c2cd87df0fba4d14383839f244a45821cfd16301b2031c2e9844f1e9e449c0e28ee1073e090c1968a7f0121113e21f844d089e0e8c8ae459b9386458c06c80c91cc2125421f844522d2166c8b042dd832e458c23889c301b2032430287df100e125421f8445089a45848ae82dd29a518164e19371263110768b589cf22aa03cc0308605083918669a296ea883b3d8c879808122c6270c05886f926310ad68af916722c603c48aa8619149e45841ce80f122aa03bc7b1916322ce270c2fb82b5083a457215ac47100723e9c2208d250fbe1f7410f87b71afa0f0415a875c883b01448b080f101de458c42793f31ec6305c20e9126909f0e748b184711386546230cc0f122aa458c23889c301b2186437c8703260a1f8c42784950c3e0e5c21f844f22d51866078915522c611c44e180d90192398430c84950c3e10fc8b4916b0b3752fc22781e30b3631ca427c9c322c611c41ef4619a1e601848b1847113861f7c3ed93450c323604058461981e245540778f6322c6032413a916b0ba62a4421b83970c32213a548c0f122aa09d48b580ef1ec6458c04d845b1a56457460b806c94ff05d48674a6587e2457a527c61f22d5286683383d587aa45824e7c61f22c5270e1f491631802457c1f594ad22b924fe1d183d68dd33d3c3749126926b0fd48af43d582e205d4867810307a922fe53f81b513ad2256333936c81cb1d140728551054206f2437cdbd1b761b223cec1d91c29077614e81dd139d1df621481a083173b940c54757912a3c523a6c15d095a07d239ec5f1067a09b404e8ea08c1717ec2ed90348183030403a45cb988e1d5a2c3c6b3186e4852104cd190412307a29dc027066a537474888be8a4b10542e144cf8cd61cdc35a82910f0e4e4c858813a89834e4c08a939f0efa4d9c6bd44b9868a028c25c87a90efe1e4c9cf9327127d12e698b8291149e04ec0a28ebc88f319a423c438b8be639345b842318bb619ec298823085a319ec1a695c884f30b44a7e87850b0e08d63f684b88413234c5c141db8b66473a0c0c66b206a18f49474161980a426cb6a413d8a46569208bcfb3145503d607a81171eae0fc47ac411787e60fd488e40f5a22e3d541fe9118813331b407a409382ea4042011c0230582024ca18822f2a720d5c1c683170d5e0b5c2d981ef1a5a17bc04c8e552282450c1c38f3521e203a472e838b0e9a1a241838117244e129495281610a5e13547dd8934822f450c878819506e24f8204cc093058250c41ab886f0d1254e4011822f03de34b42f7838d012616cc04c8c1b087e0b04a188357062e1abc1b882d715c20e1c08b916d22b243dc72e879f0f3a4dc43838f4f1ff61bbc09e8f68822f199416b8181231e3f5c08b92cb202a1be4377813d1f0d060608482d704ee06041aa81a3032a448c87e84d909aa08642bf965b1f8644820c0c1c103de0b5c3cf879d26f61c1caaf82091fae3d840ed867521fa1bbc80080dd011e091ca2940998666024ca188235045e0d5c16b86bd1da239fc5aa827701321e7c9bd955f1fae33fc6598e9a81330d5c768831706e20b5c1aa81951c55008e049822f071a008c2d9809583de3e3c72a40238582024ca1895ef045e0d5c1c686af0d121cc41838141012a02642f785cb0cc23d1c01184d92a82060204cd53906ae0ccc11b82c1012650c43448307012a489c0a087312bde0e343578c1b070e02642ea8f470e7a008c5778279031a2f542924279ab7a16cc7b089fe81330ccc11b82c1012650c4af786af0d920e1c60d953906ae1a241838095244e0504398838d04f219847a3873d004602642928bb922ee130426745258dde0144267c40b1e5909e6a9c835706660b0404994310d120c1c9138731045e0e3416b8dbf06da3c642d981ef03022c0c0928f9118063d8413c409586ae0b0404994310d120c1c398822f071a5a2479d84a506da17542d981ef0a4e1354b2d8f8d039e3e3c830409386ae0ccc04a8093099e1b0c35e8d2d072201ac23244cf8d5e08bc2b98093012a149411b8d2d0bde1a1c16086612a720ccc5548d2d0132489c71784e509d2119e64291de81332f5404f84c108cd024e1c68525012a15cc3438237058208bca9c86af01321afc35e86dd0cc2024c26084cf0306119c0c084a3824a128a267cf470255024ea9c82c10d5e15cc34380990d7a198404a86bf1cb20e34292822f06ae024c9138e2f060e16747a38a6503de125c0e784e509d22adc29d9060812754e416086af0ae61af404a86bf1cb208dc19981570c160634049873c829701ac0c6409986660d5ca9c822f16aa025429285730d0e08dc160838d0d5e026491381691106483c183801d0056198455986c3039e39642ce8dba81330ccc1ab9539045e2d5404a85730d0e0b041c686af02b6270c523806b031a581c2b18c0d01323334267814b0b76) (q (ReplayFast.packedGroup 6 0x7441f48171006604cc7fb403381d600cc98c86fb0dfe1c1c3a5808d27ce3e4c21f875c826705c47b180c522ca458c0c190cf0322357c3a5843322bd030e0618133213e040402e829282670314099852f09c903fe0618fe714fe276a02ec0c522ca458c0e883e9000205448b3854b08e243cc02e909f105e3d8cb3983ab0e0605c43f181bb10d101760cb80eb08e2152c15e85370a1a017486780ff1a02215c39681710fc606ec24a405d82060b740dd8169092a069c3ef805d22b64c8c1a8813885bb05c40c183a51fed0af607588090f4a1f843a78495057a35ba0a8d0f3075e03140e8800102a2427c417840a82a3458c06291650aa203ac0e883e905ba06ec20e90cf020606a470d815102d110768b182b322bd0b760c99163018a45940b88d5f0e8e1c1c6bc8ff7030618cc86742bd82e206ea062d1630002031416342b3857a39aa062c0c5056506ee000843f089a20ec7fb40c5818a4574b3986ff0e9643cc07581711bca3fdc0c190cf032206e42a781bb22cd031687982dd018a427a16ec1d122be100c5748f6283a343cc0e882b3818604aa0e8c0012a9e3d8c0e8915d02e2458c1598de51fed0ace16e8171000201340c190cf0106064403c80eb00023d8c02d80392ce624ac37c86ff06e21d2c0dc8489068609bc14c82b322a91026533916283a307440618c1283a33034061d163018645940e8840914d6458c06182df22c9102600083f707fa45747b1805500f10ece57490f283a307441f480c322ca458c257800122be26547118f6308661fd416f84f2865339ac01f844d1d890746061840f0186074420442df8aa243ca061c4f901850b1e51b8f628187458c06184fb058d030e8b184c322ba0b7425780012a9e3d8c01c80c32ce50b761f5915e858f130c8ae84e9022a11342258ff7298e3d8c1fc8a211b7229c2061d15f0df61ed40614293981a457211cc4f70255074600082de825311144d94105888a59ea062c1010195026616e87b28123000492040138202032ca42400180023fdc0778f6300b603c48aa809922ce43cc0cb91630a9e041423880131386036406280910486096c60b80730ce21be437f915b0e963e840de90cf05320eca048c0011fee03bc7b1805b01e2455404c916721e6065c8b1854f08e2004c32e86530cbe03640638e6103a208e41638329219e456c04183732c4d000604c916721e6458c2a7847113860364040841d092a1f743ed87e10e0e1d2c0948b41011a000401e80330162449c7b1807b22aa0a4c0484129889e419c8798105018a05c40ba8128883b458c226841d22b9113e8b1809922ce43cc2a784711386036401d8179074a457420e93e5011910760829163019210fc22294d322c1059e9de8e0a820b143420e8167219e04147fb817521e5041604c80130a1a059c55c90cf083a05c4879817320ce0414b5f4167883a05c400980c5021e0cbc0b3441da1e6458c04c916708e203642a781970a6e1e943a781b8874b11349f28d78873f01848af40e5880652aa04cd163013245740728f632ce61be41a3d3051cd6457a072d15f013245740778ff7007e458c2268e6b0f7a35f4383844e8133458c1cf9163013245949668f63037643ca04cc09909d2004c329865f09c6004c329865f05ee042c58b4099a1e6456c04c8f6301e60b4c07282b5a59a4592072c0991ec603cc8aa837304e606540728ff722c6154404088a117f102660ca80e51fee020400989c322c6036402d8033037645942a88099031e1be437f81df06861d2c1a38f931ebe04e48678171213e0cbc71b40e59386458c06c80ef01e23d8c8aa90f306e606540dd91650dfa026400180e4837710748af40998aa2503c0c740139386458c06c809922ca004c7b181bb1fee03c48aa90f30aa20e7c26c82b5031e456c37f8373032a58821cfc46f22bd0ad60dd8ff7073e4574028809922ca004c7b190f322c615440789155056a270c06c8e611cc613640c787030c3e1f8c8b59169092a366421f83a50b2d13661cf915d21e6004c7b182b522c639847318035006e419c893915f15d2427c26d84d91f99039602d8195169603921cfc1bb073e3fda1eac46d22c106ee87980131ec600cc04c9165056a270c8b18551031e1bec37f87030e0e1d2c3f18f93219e06ec8ae83d5087e111430243d59386458c06c80c51c06023424a906708da0f520ddc0131ec602648b280331386063c38187e30df61c1c8b18551056a03142268d791f4e380c50c4151a2c214342368c931339004e8af80ef1fee020487980f322aa02648b282b522c60364730801322ba012c2cd843f088a45841d1851f2b6e58e409e850d219e05d40c881bb02a203dc07f857f09b6427a0ddc46f00c2154439a80770e4a1d1414c81ba8b37458c23790f30132459415a89c316861f7c3ee93451afa1c1c69f844f81de3fdc8798e0320ce0364062808d0b3605c40ba850d0253220c8674013a1e603bc7fb9163089a004c5a14099856a457c2278ff7100e273c8ae916301e64554527806122c611bc226812922b6270c06c80991a421524374c93f092904a687980f322aa02045a587050dd245a204cd163089a0e6423780611386143404c90cf0a4606cc8b04099807e458c22690f301e645544e180d902ea21b43858d7304e603dc07d84af22b6419c04c80470251273e9668807a2be) (ReplayFast.packedGroup 6 0x2e053807722c602648ae83eb08de43cc075800b000206a406b826f09aa427c0c980d0814f01cc8b1809922ba0fac23790f301d610fc8b3854f0dd101de0399163013245741f5846f21e603ac21f801320ce1204210916700ee065c2a781b9092a05c40b987db219e0984913909e80e7458c879809922ba002c009906700e613548af909f08de0fac6d8808da4ae099a039d0f322c603ac04c915d22ce065c2a78077037205c45a48f632ce601cc37c40778e8a01ce04c834722b9002e0198ff700ee01148b2801320ce00048af800b014e10fc22d9163011a4572005c0a922ce45948af801320ce002c86780fb00663fdc0b8807301fe457203bc0a922ce104403b9162815302a40198ff708b645748b1843f22ca004c833808d22bd02a6009906701324574240800b219e00cc7fb91650152008402284351ec614341fd8b6321e502a604c915d00663fdc00080a702e243cc009906722ca002c86780fb03222cec8b14099806603fc7fb408d81323822005c0331fee000400591670a4606a404681711c3605ac00e802b014a08bc7c4408da2c645940198ff70016459c240852329aa4574009906709660104046909f21e615445b6408d8016459c2918481000204249648ddb05820d84182407f8f6e1f7c5a1400ba2c600cc7fb91650822004c833854b00ee02348798197017a03ac0dc87490e8a4c8ca32909f034a002c8ae845b14ca01fc00080d7015210da005c0eb0a96065c0dc87490e421d14208801320ce00041fb8d370016003403f80c3016102360198ff70822458c03b91650a9611c40b88b49087e116c8ae83f701ca125404687de81cb458c07590f280ef3d8c0738076815308a405440bd8a9a004c8338397074645748af84b307da02f2019c01320ce00cc87940c58026419c019c179006502369a293f722bd01de8b291610026419c7b1803522c60ff42a5806f0df21bfc3fa807f00ee4f248ae407fa60a4584241915f22d61804b754077a2ca458c2a58f6307fa11c40099067006a01bc38187e3092a10fca69850d1ec645948b183fd0026419c01a806f0df22014982854b08e2457c28183e50a6e0e840d18826806701fc600807f1ec604bc009906700ee03ec86791630076031421f844522c20e8c09e803280ff04bc03f80010f7645a203fd16900fe04bc0008e2280ff01fc7b18c0110cd01de00990670076458c09780e522ca299403b8f6326321bec38f811f095e219c12180c5087e051c03fc2430002504c0824077a2c604bc072916500fe299400990670076023421f8151023e1c7439180770fee069c8b3854b09e5069e1d1801320ce04f4b1c90cf0a1a4664879415180fe04bc1d1808d087e12bc1a0408da2c6457c072916501c2004c833803b011a1c3c3f18b4321e501fe0729165025e458c0099067007600048b0844502a23d8c0d383e900fd069e00990670076458c8b08e7d22bd05461fe80c481cb0394097d16322ba457c4278d78820b3d8c8939155182e232a07fc0ff00264ba422d83a300a20f6a07fc45b00a20e8c9cb840900a2116c1d184f907b5039607283e90806457c7b1810522c503968b180e501fe3d8a072c0e522be04161d9909f09aa00ce8b390f30026419c0bc854f006503fe000807e81cb457c1f882b51801024607487c280e74fdcb1b8d36807f59cc6d48fa6802700fc009805d14f604aa027c039031d00fe8b1915f007e4594009800107e2013c3ef937100e645840488ff726320b1a048c45b1075013e8af804f012200fc8b283f108de015402e854901ca3d8c0738495087e0f6a072c001146d0246009812e80e700fc8b283f12071013e8af803f22ca0fc4237801300ba1524000804f0746009c8b08e871fee0384082404f895e457c01f916507e211bc02e854909e61fc43e493050fbe48948b0855f0a721204ad294d5087e3fdc0708494807f017411c801380ba15240b880131fee01340c190f3219e064401f915d22c603ac0dc874926e259cc0488f62807f004c7fb90f30306433c0c8808302e201742a4916301d606e43a4874f26e21f8c8af806108de34ec01f8f63180201ccb2880cb052e449c0279154807f458c8af846f21e601742a4817101d60004072916507e200fa065c43f08b60f5424a401380ba05c42a4801322ba03fc7b190f302a2433c081916300660ff406591648067036c98c80330dfe459c3a5861682a343cc07f8f6300ba15247c9874926e2300498c40ffa1e6458c02e801322ba03fc00080e522ca05c42a4915f07e211bc01fc015105e427a00ac1931ade00543a2401381fe05c402e85490002004c84f803f2a9e458c8af83e908de0e9201fc3af02e215247b190f31ade1d249b894872631004e01f916500ba05c42a4800109aa459c4178f6321e6065c0dc874926e2004c98c403f82a2427c0b8915f07da00fc2269162807f00fc00080c5105e3d8a0a8c1a70f8205448af41a782e201742a4874b1ade43ca0a8c39907da04ce1f183df244a162c23e916103c645aa07fc0dd21e5031698c80db1bbd030e13780d680bb458c062916505be01748ae81d1018610148b44015a60a077c1ef801526dd030e8b190f300ba457402a81d107d23d8c061813301fe3fda099c0eb00024b0441d843f08b6458423684950fbe4dc4b28825b224d030e7b1916321e6030c8b3805d22ba))) (q (ReplayFast.packedGroup 6 0x14c49398a2d0d0219b401381bb10e6267c45d81528187127427d86810cda1b648a48f1f14f64b5c5a883af004e045c4998a2d145e1abc2b98d85178e0c2c4398126807f00fc061817b145100fe27d932b0cda1a043589353075e045c516803f126628bc2b98bc71f1a1274b2d833f0dda28740d6834516a21b6c50f40c389f64cac33686810d624d4c1d78117145a00fc4998a2f0ae62f1c7c681bb135e06ec2f1866709f61a043368a1d037a1ac49a9932b007e566c0618c10837b178c33381bc807f127435893532cb60ebc08b8a2d161e00fc4a28bd0837b289c50e84fb01860b4450d40c3a53a030a0ddc5e30cce127427d85490cda009c262965b075e045c4998a2d145e30646c288c7143628740dd82d1144d06ee51485e3213628c43368507144212446328a2d0cfe13ec0d6c49f26a60ebc4998a2f0ae617bc40784291e0608b4490417ba13628c436c817a834f426c51885e3034e13a428485051442160451241a7a1362e2c51840ff93ce28ac2f481a7143e0a8407f8a2f0bf606ec31240ff835a28844f38a2b034e287c15085e903761b94514845d01fd06ee56f883e835b279c51581a7143e0a842f483b7091a45d44998073045e28ba0d3c43f034e1b6c0d689e714560edc2468933145e06ec1178072837712341db85e922ea0a740d7c22f140106b65d48a20834f34b451841a59a3a4e04a8140e581ca57cc517418b823611e20becb1115fe105457a4093a1be024c88541739fea3fec10d8f2082a30b044e94149a35646941fa8f76828f2e1c5928b1303ca2cf209ecf8f1c7101ce76f80728267135470f412f804e2ad208fc4fb10c50476a638bb88223427410f90a4820b12647d540ff845e01da07dc5db0bf62212075c04d0206060c09340e5868a08bc50e40bd943e02f450e40cb81ca03ac50d83490196287a075c42900460b0450f84a5287a1a2404f816505f61b2c64840e5867e28741a2834d143e286c2528689254a03942978a312a5e17dc088919d1459039643983090601032e2f786af2a920316afa8a30813f4b4c25281f5028a4a94297809f0f3221f43d6883d143a38a41178b6b0402280204fd2d3094a07d40a284290bde032c062874d085217bc23281a11642027c1198caa818b1d045b580c51395032e3a092d3094a4a9429781f5028a032c5148e29045e272c6a9901c8197595421485ef0c8228747148b6b139621ac3a080c582fa119205ed6550179030e50f80bd8d6a1ebc52c89e6813302642f18a2a813332142f1899b017a294404c8f15022a52e434988550f2602c204cc5e3017a294464e86af190a176416d809914c2496c25892868133178c05e8a51068a026205ecc9d045e3212058c33d0146062a054c3b1180d029e2ed8842814b05249c7409986d24e6c42f87af1f7d024633583e0811b11bc7da407f8bc62d4a03bc0772136018203bcb1d03de0abc18a912d00e7284c51581d913f1018615781ef0a6a3e3c18a912c809f351c5ff4045929a5342020d1a31f46087c8a9403f8052118201ad17b23fa16448f9401395e62b0ca2b8ad680030004879400b865a4cb2000c0c51fee00d4000805b17950006009916301d6002c8b08477032e0214000803f26950006000803f806a03147fb915f007e531c600403f801645841ce9345026500060628ff7007e4574028801322c6153c075819700021d240dc81bd02e20a64052825722a900fe01a80c51fee004c8b1854f0016458401f8bca806b457c1f480c51fee004c8b1854f01d6065c005916100020e74020915d006a459428187c1268a1d2c3ef804f1abd01060059161073a004c8b1854f01d611dc22084950fbe4d142814035880245a2019d47b0831004e0059161002611d48af40138066459400989351ec603140398ff6802b1ee439140138026419c8b3803522d6000402280090352433c0b981ad213e00cc8b291630aa200548af4035806a03147fb40358066459401a893500ed00d6020915d006a456c13d803322ca457c0309163032a002c8b08085000203ac2a886f71a761f8c027c17101963a1a020c39f00164584042803322ca00d48ad819504f6013c7b1801320ce01040398ff701ba111cb4093ee808300cc8b2803522b60104022c0eb22c501060059161010a065413d804f1ec60e6c0099067096601049a58e950f6e1d141df843f088e3fdc0228b4902e20244a0d9154809f016c1fd80e3258a013a01ac03322ca459c00591610026419c0009163018a03ac2a88ff7114e45ac03f8f63006a00fc1fe818f22ba1c0c30f80510fc64554065941a80ff00cc8b2916300164584009906722be02348ae844100fe0262046d169080a023204cc4411c11023606280988067459c0468033018a300404cd4c71fed00ce8b3915f00164584009803320cd02368af800b22c2004c83383e900671354912808d213d002e00580331fed01de7b1807387d2531a005d15f21e601cc8b1843f0026419c04c915d1cbe002c867808301f606440b980a90162029c03b800104de035c0d7915b04f609cc8b591550ba6095c614823a8163004c83390f30016433c0b9819101f6020c053807700e6458c21f809922ba000472f9529030e0cdc054826f01ae06bc8ad827b22d6174c91440a987d611bc1cc806101d601041a1934b25fe1c743d99345023a0f0405f81d71261) (q (ReplayFast.packedGroup 6 0x69a060c0db0cda1b647de85f30d0213fc78f80f9055a4d6490d96670be601fc56381e10eb636349db957900ea030496a908904c613843a887290ede4d240cc86e281b71b640d38c851dbe036c0e883af077206fa0e8c66d0b120f2c4128a050f0e22444e4848705aa497450640db834e01fc76f8c8514160edc24683cb22ea28140bd838d01b6280a0dfca7b141906c608d81e105aa161411a87848227044c01f40918bce02420d3c07f14da047e469803e8233078401f411383c201fa055c81d03c23c92044cc1700ff27e403f89f10bd2022484c89fe811327e403f80891e6206c44fe89f313e217a401f86671126223c92789d103ce01cc0eb84790ada5ae408d81190dce444438489f7198659140df9490811327e403f89f10bd2199c04480ab0d6a047c03989c7007e044c0d889fd11fa08bc4f68bcf13d5044eb2580aa8113022427489f900fe27c42f4803f022627fc2b0883316a5044e08f807313f201fc4f885e90cce0b7c4fd81a713da044c3f99367107e00fc0e889f7151227f411790e513d5074622e911113de2f244fe41a793f201fc4f882df13f61b6c3e58b50823f27e403f89f10bd2351c01f40898156022408a8d0313f201fc4f885e913e63cc431d40ab80fe34b44ff4089815602244fc807f13e217a401f8db91a0627fa044c9f900fe27c42f4803f060a27fc04480ab05be27ec4c3811f13de0edcaa281b1263e27944fe87d51082359208fc9f900fe27c416f89fb0f9616bc36d81d1023d02ae4fc807f13e217a401f89f31e6211e2044c12b060a27fc03f89f113f2022428284f9098627bc53383b7176d022618289ff13f204ac03f89f105be27ec04485a3007e02ac4fb8cc303a61f2c4f783b7034d074e4fb89c70db60bea0d3d59b23d502ae2f4866708ba27bc1db93fc811304ac43089c713e200fc4fc89e500e602ac0448ff309f2130c4f783b718e901fe01f89f9034e27fcaca89e5060201fc3ab89eb03a6045419441d3834e27fc4fc803f2b2a27949c9830080ff069c4ff89f903a6045493589f3096601fa180c30106490ca66dc85dd045e27f2192c1a713fe0c1654789f886030c0427495c503a727e40d389ff03a600fa180c1a713fe27e401f96b903a7178c2b041a783a627b401f89f90cce19b40d389f70db20c047de89eb068a13044e38bcf03090c0601f89f913ca01cc0d7c5eb1a8d069e0e989ed007e27e40d789c70602069c4f2430183a606bc4e382fb93da27e433385e32a160d144f5822f13fa15ac30541af93f2178c0e989ed007e27e4333884b10ca163417d89eb060206bc26789e9067e15c4a6f822f13ea05144fe85fb21850c064f689e500e6481a17dc03f068a515c267807283a70bec4ff803f13f2199c0e989e500e617ac35a8787060255544f44301807e0e3418041d385f627fc36d81d3138e00fc4fc866706722dcc4fa830513fa17742b586b50dd61e1c19289e9071a4a744f5939f09f65ae2192c03f13f2199c2fe835b13d6126435981c313e50c1617d89ff0672564a17dd09b13f1074e0e989f910e6426c4ff41d3807e27e44fe85dd05f601cc0e98301a8ae27aa17dc9f913fa15ac32d42df8bd213ec24e8c95075e131216ec07328ad0b461f58328858f1ac42c342bd867a154a15ac33713010a66337925a852f1accaa442939eda4d340f9426f894e138a133c5e71de509862f391de84a7224453642398db6230a119cad31e1a150c4b74231806e143c7eb42018cd61d640ec919083eb34c405441df8bca1bcc3eb882129420edc2b3845083a33b0418541bd893a3c420ddc5e3197906be3358898835b19ac2f3886a834f069c2f581e5053e094c335924b05aa05e4b2f41a78bd624b20bdca071edd045e2f181e129fe162207fd07d0d4a423a072cc8717c2234c5a240db876e17a40f0953b1745032e18a8bd8818b036c9ef848a8187073c05ed09b2971027e335803f818a027c01f8a290db2513a01fc09f017a288c247803f145502f604f8dc7144228ac248803e813f030c515909b1462289404f8a23077617944f380bd08ba28b433c860116b2069440f87551036286c3698a01101a006c0728a1e817b030c515909b1462289404f8a2307761794514848f1f6628b45d480ff0db602f2061ca2b213628c4512809f14460eec51083d3091a030c1928bb6818728ac84d8a3109fe28ac84d8a310db2289404f8a23077612347d98a2d126628bc33685e52caa279c07f8a1d0de2287c94e8a1b01860a7450085f106724444b3389cb0bfa289a061c09f14465954542409facaa031406581171456178c4f383bd1452030c50f80bd013e289c298917f145a16bc65085f7196206ba08bcb191455032e51580cb034e0c92065ca251456032c77d8a20819728ac062850113ce2c641de8a290186287c150809f144e14c48bf8a2d0b5e15cc95a91f1081d030e28086db253a2ea450d8a2d0cf607fc300917f0ad2207c41385310196289a01fc03f145229ec06183af08ba045c516403f807e289c24e84fb0a6249cc51681ad098e048c0bd8b390b5e3b020d6c03f144e14c49398a2d0bc6199c27d89cb035a287c94e8a1b150e287419980ff144608c4ac98a2e835b15245b5878082f7030c5148a2109f61a04adf83af126628bc0bd8b511ed61b045c08be882f7127427d965b098e048cadf803f144e) (ReplayFast.packedGroup 6 0x784a5c8a9f1502512c549423380fe327402091df14d108961c082de842713e457241a5827e1a240d2957a819704fc16280290d12032cb5a41a584ba06920f3d1c51f0242b48858ae92379069609f802b0d1235b4abd414d9b5636b4364414b82c6057c63141079faa382a068c3590661013e14d812a804b01fc01f80250db619fc35385af009e4a744698a6d01a2052cb5094ad00fa52ac95b87a1018e007c182820f020e086483a907107ee41ca0a5c14b029a19fca83414d81a204ac36d867f0d4e052c2d78a6d253a2a0451f89dd28be1e143f6945b092e254455384b682971b6c2b2929d0db619fc35380d124ca16bc0958a6d0296376c6098c22829704ac5368a9301ea3f142a685512121034608a92e9297102ee5e388c70595009694e8681004a0b54681406983c207645d3406380be5852012c0630d02013c94e866d025602ec6f580250dde01a40f780d102963694a46406984661b6c20b802503961bbc94e80bb1bd6013c095806300d1052e0a682dd13bd034616e8850804b4a7405d80d1009e04ac03186810cda1cbca46814b03de00946e08143005242ba0a5c8a3253a02ec031804f02561b6c07c81a500d600fc095929d0cda1a04397948d11a6052a0d2c391034a4b520a5cdeb0256079a05dd29d01a2013c095806304661a041f4868b06e2089401f809f04f2090c10995d1000a052c27184e503ce125c252852f01763cac78989cc81770aeca1d886701761e2c53e421382561cbc36d866d04d24a74035821284f30fa40f780731e52417c81e902d032641742a884f52cfe2fc2112c04f0256018c36d8233082e1a0494e86ef0396052c03481ef05ba214482c905b20ba40bc159902c80d3001412180f92ba20a8c171806903fe2af41bc8ace8427085c01241a580524edc109802481a3013c031823301a204ac0d2929d1146085c36d84170d0219b458682250702094c117802506861bbc0e592d5162e0b241d484e4844b0ccc340929d0cda09e2034c06915f62c1c5688ac903c216ac15c87630176089457882910be60d02171cfd3195e0ffc0bb42dd83de01cc3f742c988c6308453c41a5807e2a6c64f8a1481a34a74199804f0256018c340866d01a2069413cc22f161a0d0c58b865f094a0cc49138b0a834b013c11986db082e018c451812b01a200fc94e821707020694129c1c503bb4eec0f98049081506961218025045e1bbc0e5860f0546418c0ff81e1147d034694e88a3042e1a040f780d107020094377814b029b00140f7814d20a61fbc4e6414d90a22e1c0ff903081a34a74199868101a20cc40a5cdeb249a1392068c65f05922c5a031c23307d2013c94e81150296133465c9691297203440ee96c900c63dcc6b88829045e17149ea4063a53a5a440a680630891053655f8063869a018a0a5c04f253a0ebc92e8cb92d2252e42f18f73034904b616a812a820f41b483783f720d102ee0f085e9077609e2027d29d007e013c08380bb025a3a7c52e412d8cda228c19d86810db62ea45c088872af64a7458692cf19520b9c58b84e5093a14841ec84bf04a502ee36d8681020e21cc17195cd253a0cec33680bb270a0534b00801f05ba56fc096814a85bb1a045868ba90cda0f6424e88bb05b90b9eb21845f28710b7616e809e829b00a400e802b0952538c7ae8c3d1552061c6f5914a820f0cec36d8ba916a20f4c5c084bf034d013e083803f009e2a6c94e8a41253a0c9454181e10bc60b9c08a8a79077605342c4809f104620943ec87872bba28541ad8a95171e20d422c80870ca208bc546841515410d6eaa091110a5e312c55042e78572045c1dd8a78809f013c01f429b8dde2ee2027c873153607842f1804e820f041c2c582338db61a0499e4107807e041c94e83e90466280c0688a1284674a7414d8755147d041e94e82332ba2090c1f4803f0db61a0420b832525c22cb408382e70ad21574068881d147a20fc300923314710b9e0e586ef15020b9c0ff8a3e85cf0a8c53b8a93091e45c42599178854741b4002906b07fe41a2083d5bd020e3eba119c8a329021a6c1f4803f0546034433e86db0c02018c19f834d05c6266c04f8a77165a08cc5498a8b091e585a171c6db253a19b4917887324622dcc622807485470a8c94e8a3e854715a42ae881d107e07842f1929d0c0245fc596869d0c46189451e854b0a9e08747ac40d183fe0ae433e856903c2157440d88250f12202c3b382e305ce164c2ca8221033e09ec30182a301a10d1e3778d2304d90d0e014801d24fe2522192c68106490d06136832980924792192c49d05aa131a182d05920be0fdc82e430192aa082217dc2a114c100960128c15043e0874829411182223d2216fcf6100fd0b5624e8fae846b58a458d41e7953627745918a3e83bf22fc52d41d78f9e03920e9cde7007d074673b80ed01be3c7208cc1a723de47f41fc94ab1f450306469807e813f00fc03f88d314a1006e0cc809f08ba294c060801b146601fc0ff8a5102321a72060c199013e11745298a510ad200fc52285e30c0201fc2ae82a118ed027e528809f007e069c0cc80c103ca17ac634924f022a0ebc1dc8a4b0a0a1332060c0c10331027e52481a714a20edc2f481d1007e027c4258ecf140a17c40ef41d19492027c52a85df0bf61234a1941bf867a0ab20ccca510bc615bc52b40db876a))))) (q (q (q (ReplayFast.packedGroup 6 0x334a033cd032b7e13ec24e965b00260164344866f1856509c4744059834a049a009c01300ce265402c406780260b1424e84fb0196535c266405980ce34b40338131093a004c26582c50cde19643448dd301f22e040b88a7b006a05dc176831506e216ec60181ed223e45347ce8059217104c616082c5006a004c098816d14f6127469684cb024e168c026843b0b76300c88f91f921da40ac0ba817c80cf004c16282c30582197401a849d04f2227401781272c7e297421281e680270b141618035054623b4009802f07920f1ca63806703863e9469685bb02ee300c17682eb05d23e748fc91dd23e6447c85c917b01c6021423a952a8387019c15182c3058a004c01783c7079200d4344849d038613ec68192e509c603ac0a082f905da298c9c58c4d0b6a218a0e1c2a305860b14009802f078e531c01a831502ef16ec5f281c30089019e15182c3058a004c01783c7298e0f2401a868909ee3dac78f856517d2011493081c280270a8c16282c1093a004c27b8a35262a3ec4a61812680271a24009849d05460b0c162802f09c60bb417c83c700ce363495b8c1717d227ba033c6890026127415182c3058a00bc27182ed05f200d416083c701f23634b508b8517d21afc4f787c500cd004e15184c30026283c472401385860b1415188ed0582197434480f9098606342a284f909f600d424e8b5f052a07541d782c127da34b460181770516004a14ac3af170a17cc69693ed05290a8e1d782c505860b0432e80350d1203e424e92d704f201541e78051019613ec0c693ed159a34b42a28b5f052b300c0bb8af505172c140be89b884f303e424e85f3014218540298b848387355c9ff92051561045e68a8ce3199e2d1c68840f58b762fb2065c49d2cb501162d88c50806b011401a81c3019500d624e81c3008a0b1407a82c3022e23b401781272b7e1abc2f8931d037a10c40f3842d14f609a42e9822904f20bac6268d2d154616e4601803484f303e412a826d012e035c1af86de84ab03e412b8188822f011432e82c3058a03d40e18269022a0b0415b85f10d1203e424e85d7005e09e41d784c3078e3daca4784e3024e050417c82f70012025c12a825d21de2fa453689ef1742045c5f342558be219742eb800904aa0dba13cc1c3008a0b0c162865d2c7e00ba134ce47005e168c1e48e32838703d42f88055009a11a407a80552b7e03d402a8047038613e420541c381ea014c0268d2d25ae03e42f8826d0d5e19bc0e186c8847734b40e1c5f10d5e1b7c60183870b76471207ac0f50386015c02484cd0992069c5f1826b03d9070e07a849d0386014426541c3893a03d468180f90cde2f0426581a70096070c2f8826d0d5e0e1c2dd8be483874c5468181c281eb011416282c3093a2274476822901ea3e6c48785cf03cf0b1416085a117e605ba07ac04505860b1407c85f103ce00bc44e8d030cba23b42eb8233141e4c54696823b034e278c07a423b808a0b0c16285f1005e227432e88ed0bae08cc50793151f4a08ea07ac5f104ba37ec61a80f50d4a08ea12ed4c719d201e211dcd2d27da17dc54c8c03286508ce1e384c8844b2f8c0d34213980647120f3c04501970b0c0f9404583ce13ec02280cb262a070e07c866f0dbe0ab2022c0cb25d23e943578f470af215ec60c8689093a19bc27c8045003a04fc9db94310b6e4adc1128914808b13e406586af1e8e15ec24e81c303aa07cc30a80230089070e7d280cb262a306434480f9093a19bc2bf86150be250c42db8d2d0412059413694c71ec227bc5b4875316fd059669696a1180645347ce917b043601fa065c6af1e8e30642f886890cde032c0b281e709f213dc27d81c3070e0dfca1882fe838715e42bd802f00a6011c09285b70385079e34480cb093a19bcb2d857e82cb03e424e866f0afe04940b240cb8d5e3d1c09f914b183213ec337849d019604fc2f886890d221abc1be828a83870c54a1896ad196d05962f886af0b4626241b18126808b027c01f899b28ad001e02280071329011609f8689008a13ecabd4045803a00ac0b292b714f604fc24e866f0d12032c18a85f9166e0a340228599038634b44f1910a838703e436f81c282cb04fc162802b003a00a424e866f034a3cf461284c709f60c5406585f925f20cb42bb4111834a3cf40d481110a8e059409f8689058a4f6c183404180821ddc4f74111834a3cf40d48007027e0074014868905ae03540648543090a05ac18b81e706e20d5c3bc8731004608ec03c9575276e579c7de8389034e01fc0208c6f186a326413d819506aa1e7c99196770221079e0648ae5034a3cf40038f410d12079c33684fb1b3d079e00e800700f204fc0f3400795ca1a2409f85010802084c00381e7862a079a109c4032af5001e34484a9027e139c1098ae50802100c9db81a5052a08cc79e85230a8614040d4802904d2035c12e800704222cda134c13f058a1a24063835d25260c1a12ecf3d0a46150c28081a9027e0b14014868901ae001c1088225844a0c1a003cf3d02ca00a4003825d0ae60a2212eced3007e066403987cf0f0e573435a4007805203e42f9809b000e2e12119c213052a1a24254813f09ce2b942008403276e13f428084e9034a3cf40d48f41058a00a416b816b06ae1de43988023060e0a1411d843d0be64e34aba803f00fe08cc1c48dfd05ea) (ReplayFast.packedGroup 6 0x48f4146934301d60b2c0e3859f1476268c07a40c9800e01140338125024602e44bd804d0192290c06581110d6630147524111808a0494091897b0d0a001c24e866f268603ac081d427059503ae092812312f61a146f5815f02ae231c58684f709863d9a065d36906ce0cac9a140c99d3e0b4a05cc045003e52ac00f81a7003e02e42dc806717d902e60228125003e130c05c85b1034e48f440940b980ce0134003801f0c1e16c474f82d31486314a033c007062101464098050809b001c03383110099019e0228123024a0db42f886af000e37ac33784f714f62abc117822d059600bc1348c7d2c92309a026c66f01f20ab436f80450246049400f80071d3e08b416982690475011600f9315009a283c681800714ce0112028ca6d0c1a1db460184d1154501369c9849d0996007c15e83d68093278c84d8b66808b16ec18891c4803f001c587801e808307a4307831103b500b60e2826c803f010400f909b0059010600f8dc71a5a2a7a016c995075e0c0200fc4f9000e2f5a009c22b005d001e24e80350026001c00f8dc709f226541e3802d0d6210ec03a868909c6015c344813f00820bc47b8402d800e19bc00f89950d1212744bf401f8cde127434480350026001c00f8067005a16dc3d08726805b36340e4401f800e019c00f8057009216ec016401f893a19bc00f86891ab6001a016c1ed034d007e0038067006a1a2424e8655003e01340288d1f0995007e003849d0f420a3400f8d1f05de598c265401f800e00d40098067003e00b432a86b30d124b642d6401f893a563c32a866f008a01447ae942f003e13dc66980ca80a31ac432a8689019207f4146804d05de0bcc598404d8b7616a2022c6550d12127453d84cb098a007c064954f051a347c13585a8803f1ac43448f5d285e33548998adb0f420692003c01f2862127400384f9291e011403380130d1214f401a80071b8e01344ca95b7093a3c1c1e38bc1024600bc02284f90d1219bca1386b3008201d4677882e809b001c5e084f9093a1314b2d8058808b001c00980350d121274337801f008a3d1c02682330b1d013601a801f002601147a380070d1212743378d43284e06f2022c00709f200d4344849d0d72131c262965b00b2048c87784e3105e010200fc00709f2371c0098035093a19bca2d8ac5027e007c32a86b1098e58f46698075034a4ac4417401f800e13e424e945b027e004c337965b17a1001e24e801f099605b4022801f262a019c0098035093a19bca56804d000e34b462b80b9180629a48fe4007808a0134105816d000e52b407c8013003e4c540338035093a19bc2f98615141e00bc09f80eb00a20bbc7c580a300ea044462f40eb802600d467a92f8809b01140b68007295a162c0338013003e4fb498a8689093a19bc97a804d0c2a03ac1468b37116103ae2f9868918ae0df457388b080a309b462b8386809b34b41eb8051180605948bd914d233e080c815400782da019c00f9315000e17cc18a8a672389001e00f889d01f2011400980670d121274337804d04da531c02880eb0d6e4ecc45883d70276001a075cc4f0d91013600f80f902da011498a8067006a19bc304827d0d6633ea022c0670b6e007c00980350d1212743378045141e01342c78f46809b007c0264045803e0114026c0f9093a1ae439384cb00960972022c013006a1a243378f4714ea227400fc04528620114009801f0d723d1c2f98067093a19bc9d985992b362aaca5581ed14da27bc6968c0317f607848a64045803e17cc35c8067002600d424e866f008a4eccacd8aab02da169c9d1954f03da27bc7b08283271a34b43998116808b00d400f868900ce17cc2d894ab008a183c2d88f6b197e34b40f48118808b2f94022401f81d600d407c804d04da0a4402a92d7003e019c344849d09c62b6c274852f08d234b46018ceb108e045a075c01f002600d4344849d0cde03ac0938f47026204cc953802f0afa040c106859929c20bbc56c81a68267007c3448013060e049c7a388f501f2127433784e307061b22098c013024e3d1c00f80f90d1219bc2ba826f0d9204cc47a8689002604c2099c12700263d1c2ba9430824f03e412e806718ad03ae344849d0986138a00fc0f9002600d4344849d0cde04fc00f84c300aa09740208c2b284e00ba020c6b1034a0e8cabc401f806a03e40b6804101d61acc093801f15963342093c25d0e4d03ae020813f006a1a2407c849d0cde03ac0998acb024d04cea138cd081d701040b6813f01d6049c53d8067159634b410940eb80263d1c09f80350d12127433782f325aa05449a98133284e53dc4df85a6808305b453d813f01f2019c00980350d12127433784c5024a135412e817702fa06947a38bd1263a010413694272862144c12a800b0335010609f80f904ba069471980eb008246f456c90df236e3e048e091cd221618dc536803901c6322428884d72ca62fda020c25d03da183c36f8c83070e01020d2c28d25aa01d20bec0f904ba004c01a86890cde05f405187271e4505f609f803501f21274337817d2b4e282411594f682fb4b240c44177824a04fc00980350d12127433786b1158225dc293942729ed05b603385ba826350c41c1830681970a34958807880cf340c27d849d2cb656fc009803500b2019c35b86550d621f1406580a31e7d032e24e866f2b9e)) (q (ReplayFast.packedGroup 6 0x38606b810311163e2c08c8579137e049ca6394310b6a07b40704127a32a1a8434f94c700f1046606b81031116045e35b809d067a19b4116825704521754017939d2432043c33086950d0619fc34c8697042e46241a5910e8207035c44586b7014603be08180eb01de055c0af8111a31a10ea081c66d010602144b889b7257620e4416879b10f64c2cb1680e5128e057c34182c11e4503d607580ef81060214040923b0fa24d9c05c8963261625e2075c083010a25a44cc92bb033a20e44c8879b02be4c2c4ac40e18e6627ba06bc33d0cda06fc005824d0d91014661b93cb02dd002e04280810d661ac422a800b00a2364a005c4551eda1ac435980a30016090403a80d50871034604082668137020413385e7243901469e582c6809b09349ac404b9e821152024c04904722704126804b138a01249928839106e1e6c04d8919009a01444b289a50d660a6204dd32510721dcc2ee88ff01020942025c93701362464040824d01a20ccc4b289850f2e163402540d18136246406886af1d5e0122068c0810cde24dc4d289c100a21dc4721409b8092349c4d280510f320134117896480a3014446f808301021d04777893680a3020c068893700a2026c4e24051926e014419f808513824c9441c879b130a25941ab89530cf642da068c8ff123227042c1893680a324dc028896501a223fc4e081e1045e529c4e240d180a225940248a4705221b7404180850102246447f81d904920b343b4863f056e1fe44cb89ad09a61472028c08300a101364c289368093012445b804d126e26b4041808524be14c43fe880325021e6c4c2896501a227140118953045e2464aee88fe81a302147a2404d804a22cc02684fb115d032e2808024809b00fc04280831d56200c3cd802509d244ec92c86db0cda046c4c2889f111a4acc0654049809a012412682968197140406d88aa8093009436d866d0092032c06884fb12b5034648e808301023e141268cfd11a1032e2f385e5120a2dcc4ac40498db619b4065824d19fa00fc0418081130a1e5c3cc87d70e823bbc46d93070642179c02440cb804a032c27d80a88197009406589850f2e1f5c98384fb130a4d9c041898f064222545b985e71225032e01284fb124d03269ae879681771f64a2140b9810a020491d926d2575013649b866b0172246405d86b50ee6013205dc5e7123102e6335808501723ba44e240b98106026e117896500a30c842f189c0809b0204025ce431381012646b8b73119d011634580768077179c5c84033807e4e7c04f402780663ec42f98a7b09ee007c01d8f8b004e107c2af402789ee00cc01392d7262a001c33786af008a1a142b98c19045a02ea022c033003e13dc01380411f624b5c98a800701f216c42af854111060afc117831302c246b201dc0330be64c5427b8041000e00ec04d80450a7e150406b804909be193c0964049800e007c02080331f624c5401d80450a82220c27b80f925ae009c15f853b1476026c5218c050626553c0a4404589ee157a01dc0330be61192019c007061a00cc020801f000e1274022804b0986579cace804900a200ec0268a3a8077384407c822f017200ec61f8c97199633641a4852481732fa42af854102d24d6cae09446809b0d9c602804c80a3290c84d822f14da0d9cb6a804da34a46ac1f891a880930104024404b808a010453d8048808b00cc022801f000e38340258a6d0076426c2f48c8a8097007c7f080410486441c88183f107fe44245529100807729b484d8cc480670114020800704864c54189804920863f8401d91030096441423a839d009a143488380e1088a00cc047404d800e010498a83130092410c0228fe12206012c882839d08ea00ec12184af009a441c0708445011e1c2438293450f620f9c20d85bd148633ac64a8cc0809b01347f0404b800e010498a8049062601148818fe1003e12bc02595e72202013616891068097001c00f8041262a0124189849d0996352c476804b1bf628ea022c0411692007c0228051017229ec02640b9898601e65f481a680a3001c1894045800e0c4c98a8041003e001c5a48045009b01245ed8a3a808b2d2474387e9034e33746fd81531f32278c1178bbf13c101060228051093a010426280f9003e01344af80790172019c003866f019230443428a3b0b62204a064c49d01f201344af8123008200bc262801f14ba352a028c49d0082048c03380f9009a257c00f800701922d84009849d098a0ebc4af80790246009c58b86530d0a1c5406885b109ca14fc02840c981f22c5c329898d19e24d6a020c041009a08bc52e80410246127407c804d12be004c033801f09ee03246018041098603e4026849d12be01e40918007019603ac30785b903d247f2075c68512f60eb2065c0cb06260892065cb61044e10aa064c007003e019c07c804d093a257c03c84c3213629b418880f4808302e402680f9093a257c091804112f60322020c4c32a52032c03380071a5a0102065c0b9009a130c07c801f093a257c03c812300ce0db451d8df30193001c24e866f0d0a040c9a1407980f203bc0c440b9809a001c24e80b909ee1ac432686af0d662f7c03a8a5d188502e63268fae80cf001c24e84fb0d023ebc681404d800e12746f5804d09f61a04271404d808a048c092801f000e1274337804d00ce02e4342897b0192) (q (ReplayFast.packedGroup 6 0x23ca028c0670106021448180511235019e1a48083010a497c9d894b2808f0d244a1402f808e340c004802f003208dc033928d2ab601740428081015a1e3419690131fd20dcc1578ffc815b0454041808503064fac37790d71ea2433410f80ac80cf00240178019046e1754ac584a3008f00246429655112e01cc0bd921e804300bc0af800900320cdc33680210d0615c403382ef046e53ec94680b5112619b404180850102011c3509667055e173449140479ec2011c0b940b580320cdc0a540ad8102238447190b511f1008601780090032058c02e80ad004202a448889470cd22e9414f958c8043008448089090cd602ea056c15f18f60cdc24f82b512be2b4c15f4021810a020401085e704ce1dc43ec923b07ba249202ec009005e0064483897100ba25b40b189690bda247c3358871260d01764b8800900ba241a033c2c1066e020c042815f21b608dc2ea8abb0d8d017648f8083010a01460d6880124bd011e13e93ea805f0024023802f112d011e004890712ae020c023402f805e227a023c91f21d20764475402f868a020c18f87970043163406840138b9218bc35a4009808e0084004802f00ba0214040902700ce3fa4811854f002500be02e8021008e00bc06a80d309060dac05680510d5e108c08b402f8d02008402392e70cda00bc92280ad278222d402886af17b902b602e80090106020405a402f80ba008402392e700120cf40418081186e1abc056927b005e02d67ec8fdb0d9e3f3a017c33d110208b40048155031a00bc0298e3e815b017401080470cda3d34a698f97022e01740108009010602047e880830102019c6338bf3232e3f3c60589d880bb002419e805d0352062202ec047004200247a586810cda02140408d930f1a05bc9e08521005219842a38081010a03542428577015a2302010c02114ba08ac0ad8009004219b4959952916e201548bb40218012008419e818c8043011c0048085010201743c6832d045e055c809802101020214977854720521b3c81340218d6600243c6832d02b6089c115822f065e008449d8125049a30c46f440218102021401084a112f6230430780ad9c9208447fc405d808e01740698481045e044202ec22f0871011e004833d008e057c0c4404780ce011cb2a877d00ba020c4de8963109a28ba02ec0851dd1011e004833d0312021403380eb015a011c004808102b24914809805d1fd102b6041899301ca02a42f2930b0cd2353a02ec0eb00ba0d14072405d867a03ac1b9815d00ce002433680850102011c8048ffd04b2599c34c805c808f222c023810280bb129419e818d0d62021404085271ffa509c61d827d1e36090404280811fd208b425285f10d62090c02e90171bfe26247f8902307f202b446094311ff2086c0f58cc9019e23ba056c0ad010a02042c585730cc20b2c16b820520120bac7fc405d8022003400180b7010a020402a836d194e162c80d83e70f82500492a8703026e3f1c26a902507ea063a023c9831c7600240ac9245045a17547cd8c611c761ac47ba843102ba00bc25280c70cda06fc0ac8053008e015416580ef0b16554404087c705f2017478b900b200a3fb410d83f9016903be040943101de1f1c807805d1e2e402c7f08fed0436153c47b40efad961a8c17e40d7a7c6063205dc0bb260d02764ab8985123d004e041808512e2269c07280a9253e4c2a004c0a3010602140048013013a25c44c989a701ca179498593650f3218c4773409d81060214040812c802700240518083010a004c4d3822f023226da009c22f010a03bc4c8819d1331002600480d7012e02740518083010a004c07580f5024e43ac870825b04ae0a1c92292eb0a52034c39e85c0824f020c0428491091e25f44ac930b0f2e1e6c416887f257642cc4cc88c115a616bc39540f5814603d4247834512b103d619e866d0106097cb3390dd0d4243b2075c08312d2255c2f280e18642247a009c22f03e22d5cad5852f002612acac580e112d202e44bc40e1810a03844cc89410cf60d2485b40e1a60e02e43e890fb129d035e004809d014619b404289711326179406b80e1045e07c4ad589b70a3e17ec95d958b105a251c43d933a81c3035c4b8845501060214072930b0f2e1e6c416887f25762ec44db88c1086215cc1168c810c7214bc4a69355128d035e4b88083010a37e4296852b095a12ac29780130c820392004c083010a035c35f80e101d6057c0ac815d001203d44b889b701ca4aec942930a81eb05640ae800902be028c07a4009812e02741b685d7045a002435640eb81c2060c05181710106021404080eb2592049c096c12d0fa248ec4b4895913220c3c985412d81064d9c096896d26162572096c7f90106021492f4127815a000c041808512e2264c07285e526ca19a470e8dd92bf636ca075c22f0106021407589b7134e046695d883710023aac03380a881d7028c07580ef81de02e44d540ef8106021492f87ff0fae4c1a070c0d70d6e028c44580e101dd040e0af80f481c3038406b888b0d6e0274051810317261ab4217836d038e3dd2081c0d71116028c08186b71116045e964866d0d0255442738f9701a622d2081c22d013a055c0ad918d005d03860518083020608bc0708971037626c4072866726c9038606b81031116025c04e833d01c2045c35f83a304ae443434f83470815) (ReplayFast.packedGroup 6 0x1f3c65240b1863a179c5d740ad89de5b6a050c09923bd02765b289ee81370cec69a964e812721d40eb803e810b2bf498a941881071a2c54b408196ee3d4a033d33b1bee11fc1a482b90f5e1e1c37a837506ee554c93780e9032e00aa031c1e5035d01766518b4f11a62faa028d28f0c7e3e5201dc5e3007501362a891568007000c031404b800622f2024c0030da9011e0018dee805f000c37b402b80061c32014c0030e3500860018724803b000c9f7401b80064b1a00bc10b021a0424080801b09aa13e400b401b87d2162cb5b8597238a437c8de840f239229bc23783e50dde03643e0809322161d2c2a881910371005e085810d021204048cb8017026a451c3628dab030e030a00bc10d26420fa409f81090056007400b91c521be46f48e091cd0252144480881b30dde10fcb4b401780060fa4086810b01ee00740148407002e165c0008ea91d62352475681f31c72039c3704015800e142a009d3e30cde2622008d1a1043a45f2006c0a3279d002e54f803f11a627fa004c1150161000e00190ab007e00343c9898500161dfc0048011120a004caa980351271004e3c98985001a00540f088e680231e4c3b580811c860052006c011001a000c1b88044802308bc004400b8f2600240058011002600bc117895a8027002c00880031a5a006c004822f0025006e0048429045e00840d0801a80430c7449740118ed6003404080110042242ca4588f0804300443b5800d01020084721948b11c500864848901010a020c3fd8eab121a1e4c39d800901022614777890502c6233a008c76b001a02041338912801710fc69680028013004400580491332002442a87d3008e00844d040478022002c02489990bd2021404087d326e61fec02587d3008e00440058049133217a4042808128c6262c1db848d08a5012e0248083010a125c24f851b1355011e008800b00922664001800d06e2290c68289b7122e03f4023404980920042005c01100160126042901e8017000c00683710d16020c04280812736215439d876b0f261fec133930b122e258c2f9800b136e1b7c92f8ecb135623740af80a31aee533a005c0110bc6000c006837114864e6c42a90491342207404187932616258c16080810ed6099c48b800b1959011e00389a0801b000c006939a805f26144934021810a02042f4931a80371e4c39d8083010226140104015925e26144b040138ff61e4c04180850026006c4c2801480371fec3c9895b130a004a00aceab12b9004e0418085002500360068855003600bc001909b0f26252c4de801501064e3a017c5db2c16000a010ceef11a1006e001909b1226179c001909b10aa1dac040824f053a23e2009c9271d5624a2006c00d10aa0c74009400b8d5e002c025401390aa1e4c497898512c2008c008c0111379003648f800d120e179c040800910aa1dac73940118006021476c939a801b0214004885510624aec4bc822f001221543c9809c80134e6c001c049114a00240018896801300fc335809a8007002445b800301f2232436c866d0559000e46486d90006020c042800d106e200400880130bb637d2009c003010a407c4d4400d91921b640018085001a4aec008c083010a26ac7558519134214bc77a400d810a1fe495d889513790026004888d010602140068ecb0e721fe492f87430006004c4d4400d80922292001c8c90cda00240248003002200341178429094a2d34a1e92a51e724d44087852f005200744b58c330cd223044ba86010cf2178c56a400d802201240068969260e17943eb802e8023020c00680111d961ce49b3930b0e86000c0098015845e2582009c66703090046004888c801b000c2f888c90cda002402480830102003446a89710db23bfc4ab891f130a1e643a08eef12d656849a0400d800608bc464800d16b60392006c08326161e4c3d4834511922d6c9d488f68007000c0048085001a004446e80c900250046041808500223b2c39f8739105a4d9c95d930b12c50046024808312ae25e42ed80e0801b000c008800c80270024024808311a24c2c46a4011810a4aec41c879b0022012404e4011810a4aec41c879b01064c2c00d80e4801b23245ad89b680072324004804b066a00840238013000601344db4003801202142ed92bb0bf620e441b882d10621d0c3ec883f1156000cb3588cc8007176c008800d0006020c042808108ae4d3c91c83dd203e05fc24683c3002a0482009c0510bb602e400988d680a323744cc8ecb1d324c1a009c0851d961cfc3a1882d0025011e010804912f225a402488c901722d6c4b840218092021401089790bb64aec416802f87ba247a010c4a5066a008431a862d1192002402585f326b200ba010c0210a5e2324004804b066a17cc9ac8009010a017419392ba80432324004804b066a17cc9ac8527008e0144010805d91ba26dc0da8ecb0e721d0c3a0921110321eb436892790aad0146004804b066a23242f993590c5a18d4017c60b001223744db8ecb0e8600ba023c00900960cd446485f326b2021402386cd0b8623744db81b525363b2a023c52700422312017c6b50bc626f2010c425010a176c95d90b7101a0cfc4b380212caa2192010c0a10be656c2004c8c900922364017805d001200844888947007e0d2415c87ab11ed0086004805d004200bc028890d128624a402382b90f56)))) (q (q (ReplayFast.packedGroup 6 0x742ce8f011dd6395410f8c5c803b19b403b837103de162c00e861f1cae087c01b8e6f1dd900767828ee31c9609d410f8037003a1be438093050ef6584c0638ef12cf23652009c66d007207bc01e858b00b616742dd801307d20124771405bad1e10340d340138026162c32386430cda16942dd83e90c3e3bb476e8e57017e2dd400e4039807a00e4021cd670b3a35ac30f8d5c807300f401c8ee31dd6167430f8eec807300f42c580030d8a1b0c01c859d1e025a3c0d3840d05b209b472a9679006e00740218ef68073090c01e858b0c8e190c33685a50b760fa402d804900c23b7401c80bf0f7a500438387031c1600746ce930f1cad018630f803c8093000cae1866d1e0a3b5c13a80491d620c4417782f31d92067c6ee405b80061b1436182d904da59e402d8e4b1de200dc593801c80b7187c72b8ef9006e0074021cb751d7100f62c580031d363a4c6a2859d01ce3a2c74e83f30086360cae88e83019a0bcc7428dcb04f6067c02481f7007a3a22021c0031d363a4c07380431c6a00dc1f986c50cda1b0c043826d1f1e34b421f805b048e426202dc08f0c321c22021c0030cda0b6498781ef1d12360c1218106807b59e474740299a5a002a00ec21f1375004e0098d51008634f200bc21d04e2081c25e4013807200dc7204003803a162c336806105ae00f4037808b01a6037405984d50b760fa4200801301c6000c1028e6d1cf639a423d8e528027016c7038e191c26389c7108e1704ee068c23d80e70c26500401440038166037400b8061007a190c045866d0c8e007403792ed0b7610041f4828309aa034c02d813f0282162c14886c50c8a1af43378649011a4f446c681ef2522004c0759253048611ac71b90e301d2000c06f40e99d923afc76183ff1b15000e07180030df22fd2046ce311ca2391471e8e411c9611ec13b808d0c2502ce06e80d3002e018401e8643011601bc09f814105ae0dc400e858b0c8e19b433786c30c924c847c185bb07d203ac07484b10166368cb208c0d001611a469640b3896219bc01b80b31c0e369c732812b032a05c449540b38382086c10280b301c6364470c40e99c4a39e47668e4f01c609dc07440eb927a07ba06ec03d0c86007432385a881a700f4321801d0c8e16a40698061007a190c0378141003a191c336864925da4c841418f830b765bf4030806f027e19bc6b084b11a5e303420540d3807a022c037801d0b1619b426a82e51ac6350469c8d551a9a11ec02f82770b760fa41f28d5d011b5004017408b80de00f400b801d0c8e190c1c0808b1a9203cc41796b705ca16a2045c061002e0d5c1c0806f027e00f400e86470c86023404585a8811b19b43378eb52d6e04acb20800b1f76026a045c06f09aa5b1400b838100de135475b8ea91c1e038c01e800100c20d7416b801d0b160fa420082051d4e3ac471c854f27a202346c3406f807a018400b801d0c86192c18183812cd900f6045801d00c2082c0fc82910cda01bc179813f001600fc03f80df03c201cc01e8d2d071616ea037c01d0116167403082d70b1619b4324945b00de03740708d331ad635540c980d281c319b420385ba80df07e4148866d00de037e005807f27564e6a037c06f01bb0074045859d00c20b5c00b858b0cda383c70c8e2d1b860e04709819f01a716ec1f4853280df0074045859d002e19b4071806f1b9e37546f1838108fa37440ca827b0b760fa4607406f81c600dc045806105ae19b40c9813924aa1bfc799806e811701840fc82d7002e0dc4148866d0cde3aec1c082f31da238ac6f08195001600fc03f813927364c8c42d87490eca088411181e117e206dca908a8080d719b40f7813c80c30344030866d1b42005c696909b0d8a1af4336806b01160c4401e8dc919e20e3a045c06b002e0aac696909b055219b43378973062200f416d8dc91d6901ae3368d9680c319b4005401781160184a08866d061a007432386430c8a1924ae892ed00d62bac27380170285022e3368061061a3a8c0458c31003a034c117816081a7191cae892ef25d9022ea08866d061a07bc71c8b15028e4f0c1a48ea280c3190c325866d00c20a0413f911280c3007433680770632216412180610b1619b433783e9062a5accb608e0f1d623aa423783ff15d20f947538dcf0f7a04fc3838c0d1cce5aea035c66d00c316ec18a8eba803b19b42d9801c807b1b1435e866f0d8652e4095814c803b19b406f8209003a034c91a80e0803b018406f809504863aec71583811da20654362893d08d603ac1178c61286201ac7dc8e7f1b36530472a805f04ee00f406e816b003a3804383817501150256336809480c319b4b58941101be0184321864b01d650c411793ad222503ae336860f03d23c3a06fd09b01be19bc9cd885519ee026482440df81be26fc070c0e11e1d03a60e0821b1bda381206fc6750c8e1b0c06f85bd0522190c3248ca71f6e3bdc2eb846b0bee3c0477584dd073a13a4074868d0f7a216c6be86f30836110c31240e99dd63c049128e6b07d25a3cb518eda81c350c473f85911dd5037e3078f0f0c02183c787909b0bf6345a06ccf8f1b450356b4781a681a319b40f7831100e638e2067ccbf2725019eaab806681930cf425c40c781be091415340bb961228ba05cd52102363154a1a8d0c816f00fc0fa8b00816b4e6c42a877f0076) (q (ReplayFast.packedGroup 6 0x1ae435786b3170a3db40c44029805201ec35886b70d660cec1c886ef013500a6146833b005201d40578097034e00b47c58774805b02bc19d86b9005a4c340c640af8676098c1498188812f1ac4357876f012e10e43d184830c3e02ba04bc6b10d5e1acc6e380a32796035a014c6b10d660cec04d8381110e172c04b876f0dc6229c35786b30cae4bf4147400d8472003401440b3867608bc5c440ad86ee30bc8ec87a6814b028c07c85f3005a09b474093b716e101862f98060813319ac50b40958be62b1a004c009273d000e0018dd2811f000c156408d800631aa045c00306f9021e0018aec810b000c490408380063d0a038c003256501be001928a80db000c60d406b800657f2033c003245d0196001838680c3000c92d405b80061b22020c0030cc100be001868919be1982010d09b00270084009801d1871009e001958f0e31004e00980210089004e010868b005e069c020801d159e2f4c0098c2d1b12104c0138c5480830104017c021034e2bf40178bd30042069c57e802f17de069c57e823d0d2500be349885f10a6484451f806714c100860d3805b0042426c57e8466804300fc84d81a70042021451f8115029d0086010803f0ab6426c51f4021a136016ca0c802104c22e5a010c1a7213600fc030804728320194349885d102a214c3c4921110aa1fec9d386650cee0ae4ad9802f00d61bac2988f65004101ae3c9965901c900be0d3909b007e016c0308047283201940178261177900be18b82b90cee1a4c42987892b66217440a921110aa1fec9d386650dd6008629894b32cca2ab499784f106a60d442398493005e00840fd87350e22497c28b85bf0936106a032c69310aa1dfc9cf8f27008e426c62a8c2d2bf214c4199863f056e439a030d09b007e2caca0c80611e4e28fa030cd2d022a426c02d8061042a2de451f4061a1362caca0c806110a61a4a030c68b0332293451f405b9a5a019484d8061007e069ca0c8a9319da011c84d867300b6127c248878f01f614bc9528a9c80b7426ca5c806d0d2621543bf87e700b60c6c035804680db426c62a8b0121a20ec2035c673015a1294248878f01f614bc95280ba80cb018484d868b283216ec04180410a1501860308d2d001b000c30386dd067217cc01c800d245e028c52e8acb1eda07cc5c2406180061b7419c80651a5a17cc01c8cc7008e01849cd88550f26029404f406180c22cfa032d09b159e4e6c42a8d2d0f261b7401c965915b90186001860680b73024a2f8c4880af178c015c02b0542525a029c6a50e4d012624681a6808f0dec01f40438772069a01ec5db00a100e60018fbc8063026484c402b83c20a9200ed09b14c20d2433b86650d1e0da442a885f0f5e0dd430e87f2802708bc5214003800600c427486430c92138a001c0130c8e007401c86430cda000c36185b30b5a06ac01586c50dde11a413695d11a5a0bcc035402b807a00740098003080a00aa01ec1a700625a2c77583f11e0100c600e80311e12000c74b861f1df900c60188039803a000c015403181c2004a015cf0f1d36187c780401d80260ca4018801d0026000c36286c30056101c377826d012900ae01584b1003a004c00186c50cda1b0c7278f8f0dde09b2015c0130d8a19bc02786c300061b14015826d003a19b406c4031803a004c00186c50cda19bc36187a1298e047413681cf0062036200ec01d0a5e499a00ec01d0cde004c362829a80571bbc009401d806200ac00e80130d8a1af43619687080e21bc3378f0b006f02a4851803e806319bc095402b803a190c32484dd0cda19bc285401d8d7a158a00bc3f7034d004e001802b03de07149fa824303e6015c0098e931a8a360c0188e888027005c01581c503e6015c0f7824327ea004c00e821d1cea35fc7348031889a0fe4a1d401d80564fd40e281f300ae07bc121866d0071005e361802b27ea07140f9805708d2014c01881ef0486007400980030cda099401b81d1002e00e66ae8d291aa2382c6b38fd51aa9005e36184690b1619bc33180391cea365476b8db704e22d741f48071002e031438081790ef6540415340398b1600e473483a71da900e62c5806d0df21bec9828707017e382c6c7403780063a4c6a28d831d12059c036402b800600ac71a80131a8a00dc7498039003a162c7378e8a805719b40098039003a162c00186c50d8600f40218d5d1a825a0c6b387610b7600aca0083e904da3554b0980bf1ab1010e00e866d002600e401e858b00061b1436195c3008639d473f85bb00560fa41368e6d1c0a1be49828eb9017e39c4b3c8e68808700740098039007a00dc2c5968325961be402484bc807b162c0098d3d1c6200f472540398072010c69e821d1c61010e10f80648073000c6a28e350436396a015c01d0b1619b42dd83e90072004c0018cb50056351471a8e5b2b8608147028f8f0cee1be486092cb29b100ae2c5861f005634f4718803d874e3912015c0ed0cda3e3c1b4882b04e611c40d1802b1a8200dc02340398026000c6ae8e751d26392cae1821d06ca5a0a00ec013000619b42d98d671d363c0473f95c304e2087430f8f0f01aa0fa40f18ef7003a39541188e0505ae1c04b58877b06e20a9c12180d0803b07bc9fa82431b364c049de8844802750c401e8043009200e401e801d0025012633683e90b765a3a00ec1ef0b16) (ReplayFast.packedGroup 6 0x13a4003812b01fd014e01f866b000e31fc59a939f0f0e2e6c0298cda801b00fc0f0800b001901ae005803f00d60784006803f00d60784003807d1502000c01f81e1071a49a40058007010e051c02983d3188204ac06d9078810f000c01f81e124d2009427486db0572512406d808510ea00e467040859e3e000a03ec00324d200c419986db072a0a44001803f0cd64ce42ec829680d7000c00e800fa4d2002c003812b20ae35a43d0800e803b002c01f88d3001b001ca5c400b810a007400383d300160034042801d00d5002e00186db06760e3c1ca82812556021400e8007001501ae0038a6700ea46ca00ec0030db60184038833b00360e3c1ca8281067e00fc9c282b11b8222a400e8145022a583c04f401b80061b6c00d806680a7000c003812b05c202540294065800601eca3e80070db6022c032829700fe01f4035969080fb000c03d800702564fc403e40858196000a03ec1ef00e6418203dc0030196000c35d86b328fa1c9c00186db2d42346c03e4053800e014c3974019803246f2036c5ff2935016e001802502f50156095904c808f012484a4045869e00fa017cf7f236a011c8dd40278676016a00ec33b165d00660228f80801f01b483c4009818200fa003c0031a061a0427d82d5007e021c00184fb004a001c00482af163a01cc0f791348013000cadf8007001207bc0e580730eb5002600480930d121274003802700f6000cadf801d00aa048c00c8085010e13ec01282af163a01cc89686a1005e016c4c3800e81271274003807b000656fc00e84fb022a1b043e2802f130e16d46e38c5900e63f22004c07b000656fc00e86890db2411c004898719e616d2007c5b51b8e17d2004c007000613ecadf8689010e01ec00e8025093a0024042800f1786323c65d879d16f9021e00195bf00f6007401f80870c7a01ec08a82cf0f062084344849d010e159c004856b000656fc1d7807b000e0214ae683230b11021e043803e810b048c02a84fb0d12001c24e855906da08fc42483c7010a1afc5a84019ab160db400c408780f604547d4807e80f7340c0014077809218aa03ac89b14e501b6797804720f501ae1c883392d920a748c7834d013d014e061802500a60a32030c2390005011602291c480b30fc40d3404787de069a022c3f3034d01061fa81a680770fe40d3403587f6069a018c491034d00b61f681a680530ff40d3402389d6069a010c15f008d007e2528046803b015402c40158d021aa2009c52f00290046a638794801f027c03f8a1304962982005cbfd034d000e001800a80131acc16080408007004c014809b00123a34001939b10a648449d3800f21361994008930919ca2ec464d400980064e6c42992110052003c009809b21360034696803f00123234072860124fa599403d400f803e000c345801d004216ccae88023055e4e1491a81ef00260cdc04d807f1a5a08dc0418dc711020e241c2800f17725ab2011c003003a574434585b3004201fc0f7831123110086117809a803b026c117801c803f026c117809b004200760118044802700fc014809b213600b40188013003a4a1c1178c2c8027026c014909b005a004c00f86af006200fc001814f0ac22b3c62485e5017201846204031a13600a40168013003e02f2016cd2d013600a401a80030d1616cc01684e9014100b684d94b9025600a404d86af0d16425c83f82db00c20c52002c44d000900562988074800734b484d800300260054345802d09fa2cb403b402d805a026c00a86852136000c00988790bee371c03f8031007613b4ac383688077426c8cd8bae806300b404d80150d0a000c43c85f70d26214c908909b0e2e4abc29795871bae5994023402d802a1a2c03b802d0006026c2f7806d066600542b9839308521f34594943d0d0a01aa016c09b0006426c00985ef00da371c16d909b0006026c342801500fe1a4c4299211005a315401f8091177900b602396650bee184200ac09b045e026c001909b002a00c42fb86af1a5a01849cd8853242200b4ac3882b2cca14bc0238429165100c62b985e0805b000c342809b045215cc90b822d041d0056001909b2daa00542fb8368802b1a1404d857300061742008c6650fca1baa001cd2d013600c4008803b005a069c3578061058a197c343801501460cf471f8003031900b62f783cd005a239200ad39b00620b0400a801101361abc01d8061010e426c02e8c09012e2be2043c4ef014100ee84d809b00620b0400880150bde0adc9cd88550efe1abc3458077010e426401d80b5059e2cd408d8850802b004401882c50586197c27b812e802300c416282c305824e6c429921110aa1fec3bf93a7013615cc3328d2d0bde00440498289195610a402386eb0a2a041401d80b107a24df2008cd2d006202cc00381a7058a0b0432f809b21361a2c63880111e7202dc2488aad008d004634585bb01361abc03386df013617bc357807f0d16005456391c91f3e0bac03280108167426c6e382db014100c604d85730d5e4d0c01840af893202cc023409b977e426c54e40979b1231fa004d39b10aa1e4c3bf80091a5901ee29780759bae011a02fc15b1b9900b621383c48053321484c401b80521ae419d802d04da1bbc014833b005a1e4435b824306e21dbc146875f00be09c49bc85cb07224d843718713003500b6014833b04ae))) (q (ReplayFast.packedGroup 6 0x4e00480610012004c4ee803f002e01fc300800101323274010899a8027001c03f82a102e204ac009803f023600242c58003012a4104047860120a1005e00d8601001200fc3358cb11425000600080048023014c002400b8bf6029a002c03f002e002c002803f0022006464e80c9045e027a00cc011000e00142f9800b014600fc9c98115255a297402f809e8023001cb2a803f190a004435a80732cc100460608a12800b266c01f807f000a379c0304005800e01fc03280051336002cb2a803f000e0a8439b884b10ca1bc4469833f0de61fe404f8a771502007400c808b1525002e0038011007e002c08d812b00fe234c03080b100060254827400b80fe002c01f4011800e0092000c06b0001003602580008017234c4ee4005807a0002001c0130256000c04d80a100a201fc01f800b1336062c46988ad14ee011c07880048007004c001803f0016266c8248487031620fc0898075010e4e4454d400b80ce00e404f80330efe3eb2001c12b03de01cc82a4001800201c4042800300020034028800b019e54a2006c00d010a000c00880a514cd006e01f801780fe234c0304003800e000a008c1ef00e602b4896400b94ce0032001c00300e20002001c085000600dca5c96b90062178c01f802b012d000e000812b09d2410c04880950016010c25d87eb104201b401f40018002000c01d9430800700442da80028023004400080030b3a0034028862700b246fc30f91828023005c000807b0d7e000ca18805300f2024c0d58010802f0a14000c003002e00040068405003601ec3608007009e1bbc5dc801f230e46d48dd900d00b6090c1ff401f810a007c04a811f0121007e880904322063f8425982d08003000403f80170076007c54d8061007e180404c401f80fe074c000c01b00fe305c000807b0d82007c0428007133600a405192528053178c04a8080803f001c00b96550076006c042806503de305c65a87f3107e21dc0148601233a189429780af0a62007c26e402996662dec0318b1e802f00a400b802d005d005e00d807b0d7e531c01480170f421e5200bc1ef000e021403d8003001a0124a638fcb007e16d42c5809d0c4201a400b9138805352b400d80071ad2022200dc0850082003401a8029000e0f4c1d7805115c600c403f8045007e02a402e81b12852006a01ac0a10069010602080072caa0a4430088430076023c03f80410c02472c14885e300c2178c00081ff010a0194a78833f068a013462a85c701c90136300804d233a14bc298801f00f9013643d887f0de61ebc0268628808301fc08f8a9b0077014c03b403581e602aa014c035002e00a47bc4035a36a00ec7bf402d805a3dec01a91b0805b00b40208f78813b15545ae809d2032464c8b882032289002e00581de8163002c17d40af801608d2056c00b02f502ae0058ec68143002c618400390c6000a04dc00b2821025e0058bcc812b002c5b3409380162162048c00b2d55023e00595b8811755ac001408788ba000a03ed197000501ee355800280ef1efc00140718a02000a035c6a10005019e36c800280cb1a0400140618016298202ec00b14bd014e2d7800280a3002c157404b8d4a000a023c003001a011c84986a5009607740e2804ba0ba012c03f90730006002c0239093186250442d7943120da086c47d8f36809701fc001905d008e424c2d78219286241b2023c003212603fc84380411e6e072c001909301fe42140169086807b002c185402780262be2012c01313ad0086357806680330b044c68145287e0082006c003001a009489e91c50b5e00fc03f81e100310096001800d0a02094c0064019801601fc17d8a9b230a1804adc91c6801b00348e191b9008200b47be94ad236500360018f1f0016441c003802720fa00640ef8025001a46ca012c007001601fc01f8d6916ce078489e4019807a4b3401e80190006001c759869f004a019c1e9403d8006001c75991b3238a1a7c012806700e9009e65f94ab04490096005817b039900762f28076802b179402340138016002400a8c0900265b5c00e822f19f2176c2fd94b9030100766048baf29720802009c00b00065954604805d05424ea43d487a70f5a1ebc9088815004a33e4357873727f617645d780f926b202a40da8013003900965cc862d26ed007605686d70c36155a009c01319b659545cd401b825652dc821401580122dba007c0f9011d002e005800700122a02005c00b0006005401f800f00fe001c030811b004a13a41b8803713aa2224a5c83bb0156204441f804a8017000c00a803f001e266c030811b004a13a41b8800b152622e453b83dd2b121bcc408804a8017000c00380150016032c44d400b800600fc003807f03c2515c04f800b002a0094274858910461fb405784b48017000c00a800b007e01fc03080250d4a07bc039801b01222844505848f2299006e001800b00fe0c2401f88d3147d005600780150036000c03f800700c200fc36d807328ae027c038801c8037003c01f807f000e006c00ec8d32971005600385e3190a006ca5c400f801e000c2ec802500161a9403d86db004e0192007c003004a13a4028803e8017000c00586db0029003602194b8801701fc00e8003001e000c934806b001600fc0f0800d00a601f40188f1f000600fc01284e9007a21d447e8d0e80fb000ca3f800b004a) (q (ReplayFast.packedGroup 3 0x4c03f811f15350006000800900fe000c01f801b0cd60054002807f007e19ac6428a1300e6205a002c115272629da000c00900fe000c01f801b0cd60a8400a8201000e19ac00580050002339a002c33d000a03240068c8e800f19ac5d3800b1786001c5ce89b5262d0006000800e801b000404640078002020a002c00100dd000e001801713b9000e003801b002e01fc1508027000a008c0038027007e046c001801a800b001c01f801b002e009c03f811b054200140da800380062a4a002c007007e009c08d8005001a015200bc001002e00140068564802f00fc00d807f03c2005c00380a90062015a00bc04324a1) (ReplayFast.packedGroup 0 0x10022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37515 : (runProg 6 (evenMask 217) (s37515,get4 s37515 0) p37515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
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
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h56 h63 h64 h76 h80 h84 h85 h90 h99 h104 h107 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R Z6990 u52 52),(R u1 Z3 1)⟩,⟨Z938,(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z7851 u52 52),Z938⟩,⟨Z1858,(R (R Z5367 u90 90) u114 114),Z1858,Z1858⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6286 u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3895 u12 12) u76 76),(R Z7145 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5549,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6448,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4191 u90 90),(R (R Z7445 u28 28) u80 80),(R u65 Z415 65)⟩,⟨Z1390,(R Z5036 u114 114),Z1390,Z1390⟩,⟨(R u107 Z2276 107),Z5819,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3357,(R (R Z6682 u52 52) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4486,(R Z7688 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1637,(R Z5183 u84 84),Z1637,Z1637⟩,⟨(R Z2581 u52 52),Z6052,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3566,(R (R Z6846 u28 28) u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,(R (R Z7020 u52 52) u99 99),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1899,(R Z5413 u90 90),Z1899,Z1899⟩,⟨(R u56 Z2894 56),(R (R Z6330 u80 80) u104 104),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z292,(R (R Z3997 u12 12) u76 76),(R Z7220 u99 99),Z292⟩,⟨(R u56 Z1200 56),(R (R Z4894 u12 12) u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2117 121),Z5610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3115,(R Z6533 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z464 u12 12),(R Z4266 u90 90),(R (R Z7484 u52 52) u80 80),(R Z464 u12 12)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z5069 u84 84),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2334,(R Z5894 u80 80),Z2334,Z2334⟩,⟨Z3415,(R Z6729 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z4575,(R Z7728 u52 52),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z5245,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2652,Z6108,Z2652,Z2652⟩,⟨Z3610,(R Z6881 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R Z7071 u80 80),(R u1 Z44 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z4808 u12 12) u76 76),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1925,(R Z5458 u114 114),Z1925,Z1925⟩,⟨(R (R u57 Z2948 57) u61 61),Z6370,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4031 u12 12) u76 76),(R Z7298 u80 80),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R Z4940 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,(R Z5657 u114 114),Z2171,Z2171⟩,⟨(R u126 Z3203 126),Z6572,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4327,(R (R Z7529 u28 28) u52 52),(R u107 Z538 107)⟩,⟨Z1554,(R Z5103 u84 84),Z1554,Z1554⟩,⟨(R u107 Z2434 107),Z5978,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3456,(R Z6754 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R Z4687 u114 114),(R (R Z7757 u28 28) u52 52),(R u1 Z814 1)⟩,⟨Z1735,Z5296,Z1735,Z1735⟩,⟨Z2731,Z6172,Z2731,Z2731⟩,⟨Z3647,(R Z6899 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R Z7093 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R (R (R Z4832 u12 12) u76 76) u114 114),Z1113,Z1113⟩,⟨(R (R Z1971 u104 104) u110 110),Z5510,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2964 121),(R Z6410 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4123 u84 84),(R Z7365 u104 104),(R u7 Z338 7)⟩,⟨Z1361,Z4977,Z1361,Z1361⟩,⟨(R u107 Z2238 107),(R Z5732 u114 114),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R Z6632 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z638,(R Z4399 u114 114),(R Z7591 u28 28),Z638⟩,⟨Z1590,(R (R Z5132 u84 84) u114 114),Z1590,Z1590⟩,⟨(R (R Z2503 u80 80) u110 110),Z6014,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3506,(R Z6804 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z879,(R (R Z4747 u12 12) u76 76),(R Z7792 u52 52),Z879⟩,⟨Z1788,(R Z5333 u90 90),Z1788,Z1788⟩,⟨(R u62 Z2781 62),(R Z6226 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3692,(R (R Z6936 u28 28) u80 80),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R Z6995 u28 28),(R u1 Z7 1)⟩,⟨Z943,(R (R Z4772 u12 12) u76 76),Z943,Z943⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5376 u90 90) u114 114),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u63 Z2839 63),(R Z6300 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z267,(R (R Z3973 u12 12) u76 76),(R Z7154 u99 99),Z267⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z4876 u12 12) u76 76),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u56 Z2038 56),Z5567,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6502,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4211,(R (R Z7449 u28 28) u80 80),(R u65 Z424 65)⟩,⟨Z1427,(R Z5043 u114 114),Z1427,Z1427⟩,⟨Z2285,Z5830,Z2285,Z2285⟩,⟨Z3375,Z6698,Z3375,Z3375⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4498,(R (R Z7695 u28 28) u52 52),(R (R Z702 u80 80) u110 110)⟩,⟨Z1650,(R Z5195 u90 90),Z1650,Z1650⟩,⟨(R Z2586 u52 52),(R Z6064 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3572,(R Z6856 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,Z7026,(R u65 Z31 65)⟩,⟨(R u85 Z1053 85),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1905,Z5421,Z1905,Z1905⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6340 u80 80),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4006 u12 12) u76 76),(R (R Z7250 u28 28) u99 99),(R Z296 u69 69)⟩,⟨Z1210,(R (R Z4905 u84 84) u90 90),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5625,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3119,(R (R Z6542 u28 28) u99 99),Z3119,Z3119⟩⟩,⟨⟨(R Z488 u76 76),(R Z4283 u90 90),(R Z7494 u99 99),(R Z488 u76 76)⟩,⟨(R u85 Z1484 85),(R (R Z5075 u84 84) u90 90),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R Z2344 u110 110),Z5954,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3427,Z6734,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R Z4627 u114 114),(R (R Z7736 u28 28) u104 104),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5264,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u99 99),Z6120,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3615,(R Z6886 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R (R Z7075 u80 80) u99 99),(R u65 Z64 65)⟩,⟨(R (R Z1097 u21 21) u30 30),(R (R Z4815 u12 12) u76 76),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨Z1934,(R Z5467 u114 114),Z1934,Z1934⟩,⟨(R u121 Z2952 121),Z6380,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4043 u12 12) u76 76),(R Z7303 u80 80),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z4947 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z5670,Z2186,Z2186⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6582 u104 104),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z609,(R Z4346 u114 114),(R Z7555 u52 52),Z609⟩,⟨(R u63 Z1560 63),(R Z5110 u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2454,(R Z5990 u28 28),Z2454,Z2454⟩,⟨Z3471,(R Z6762 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4734 u12 12) u76 76),(R (R Z7764 u28 28) u52 52),(R u65 Z847 65)⟩,⟨Z1743,(R Z5313 u90 90),Z1743,Z1743⟩,⟨(R (R Z2744 u21 21) u61 61),Z6184,(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩,⟨Z3661,Z6918,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7099,Z141⟩,⟨Z1119,(R (R Z4839 u12 12) u76 76),Z1119,Z1119⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5515 u114 114),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6418,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4138 u84 84),(R (R Z7378 u99 99) u104 104),(R u7 Z342 7)⟩,⟨Z1368,Z4986,Z1368,Z1368⟩,⟨Z2242,(R Z5741 u114 114),Z2242,Z2242⟩,⟨Z3322,(R Z6644 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R Z647 u69 69),Z4427,(R (R Z7595 u28 28) u52 52),(R Z647 u69 69)⟩,⟨(R Z1602 u127 127),(R Z5146 u84 84),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2509 57),(R Z6024 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R Z6816 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z885,(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7801 u52 52) u99 99),Z885⟩,⟨Z1818,(R Z5341 u90 90),Z1818,Z1818⟩,⟨(R u62 Z2789 62),Z6240,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3710,(R Z6940 u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R (R Z6999 u28 28) u52 52),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z4777 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z5393 u90 90),Z1871,Z1871⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z6312 u28 28) u80 80),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z271,(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7164 u104 104),Z271⟩,⟨Z1182,(R (R Z4881 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u56 Z2047 56),(R Z5575 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6512,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,(R Z7457 u80 80),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5052,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z5841 u114 114),Z2310,Z2310⟩,⟨Z3382,Z6713,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4523,(R Z7705 u99 99),(R u7 Z707 7)⟩,⟨(R Z1656 u80 80),(R (R Z5202 u90 90) u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2632,(R Z6076 u99 99),Z2632,Z2632⟩,⟨Z3589,(R Z6861 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z7055,Z35⟩,⟨(R u85 Z1060 85),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1914,Z5429,Z1914,Z1914⟩,⟨(R u57 Z2936 57),Z6350,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4018 u12 12) u76 76),(R (R Z7273 u99 99) u104 104),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4914 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2140,(R Z5632 u114 114),Z2140,Z2140⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6550 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4297 u90 90),(R Z7515 u99 99),(R (R Z492 u76 76) u90 90)⟩,⟨Z1496,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1496,Z1496⟩,⟨(R u63 Z2404 63),Z5960,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,Z6739,Z3443,Z3443⟩⟩,⟨⟨Z762,(R Z4651 u114 114),(R (R Z7741 u28 28) u99 99),Z762⟩,⟨Z1713,Z5273,Z1713,Z1713⟩,⟨(R (R Z2713 u114 114) u120 120),Z6136,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3620,(R Z6891 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7081 u80 80),(R u65 Z68 65)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R (R Z4820 u12 12) u76 76) u114 114),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R Z1945 u46 46),Z5484,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2956 121),Z6390,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4067,(R Z7325 u99 99),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),Z4961,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2219 107),(R Z5694 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6594 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4362,Z7565,Z621⟩,⟨(R u63 Z1571 63),(R Z5119 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2472,Z5998,Z2472,Z2472⟩,⟨Z3488,Z6773,Z3488,Z3488⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z4738 u12 12) u76 76),(R Z7769 u99 99),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1756,(R Z5320 u90 90),Z1756,Z1756⟩,⟨(R u85 Z2758 85),Z6198,(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3671,Z6924,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z164,Z3879,Z7120,Z164⟩,⟨(R u7 Z1135 7),(R (R Z4847 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z5526 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6426,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4151 u84 84),(R (R Z7409 u52 52) u80 80),(R u71 Z363 71)⟩,⟨Z1373,Z5007,Z1373,Z1373⟩,⟨Z2259,Z5766,Z2259,Z2259⟩,⟨Z3333,(R Z6654 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z652,Z4443,(R Z7607 u104 104),Z652⟩,⟨Z1606,(R Z5153 u84 84),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6030,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3533,Z6833,Z3533,Z3533⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R Z7823 u99 99) u104 104),(R (R Z913 u84 84) u114 114)⟩,⟨Z1823,(R Z5347 u90 90),Z1823,Z1823⟩,⟨(R u126 Z2807 126),Z6260,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3725,Z6953,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R Z7011 u104 104),(R u1 Z18 1)⟩,⟨Z971,(R (R Z4782 u12 12) u76 76),Z971,Z971⟩,⟨Z1893,(R Z5401 u90 90),Z1893,Z1893⟩,⟨(R Z2877 u127 127),(R (R Z6322 u80 80) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z288,(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7181 u99 99),Z288⟩,⟨(R u56 Z1191 56),(R (R Z4887 u12 12) u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2089 57),Z5601,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3104,Z6524,Z3104,Z3104⟩⟩,⟨⟨Z450,Z4247,(R (R Z7470 u80 80) u99 99),Z450⟩,⟨Z1459,(R Z5065 u84 84),Z1459,Z1459⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5855 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,(R Z6724 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4539,(R Z7714 u99 99),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5218,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2643,Z6092,Z2643,Z2643⟩,⟨Z3595,(R (R Z6867 u52 52) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,(R Z7061 u99 99),(R u1 Z39 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z4802 u12 12) u76 76),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R Z1921 u69 69),(R Z5437 u114 114),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2941 57),(R Z6362 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4025 u12 12) u76 76) u114 114),(R (R Z7285 u52 52) u104 104),(R u7 Z312 7)⟩,⟨(R u57 Z1239 57),(R Z4921 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),(R Z5638 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3197 126),(R Z6560 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4315,(R Z7523 u28 28),(R (R Z518 u12 12) u43 43)⟩,⟨(R u126 Z1541 126),(R Z5088 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),(R Z5970 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,Z6744,Z3451,Z3451⟩⟩,⟨⟨(R Z780 u12 12),Z4666,(R (R (R Z7749 u28 28) u99 99) u104 104),(R Z780 u12 12)⟩,⟨Z1726,Z5288,Z1726,Z1726⟩,⟨(R (R Z2717 u84 84) u120 120),Z6158,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3641,Z6895,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7087,Z88⟩,⟨(R u85 Z1106 85),(R (R Z4826 u12 12) u76 76),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1950 u46 46),(R Z5495 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2960 121),Z6400,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,Z4094,(R (R Z7355 u28 28) u99 99),Z334⟩,⟨Z1352,Z4969,Z1352,Z1352⟩,⟨(R u107 Z2228 107),Z5703,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3302 126),Z6616,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,Z4379,(R Z7586 u52 52),Z629⟩,⟨Z1581,(R Z5123 u84 84),Z1581,Z1581⟩,⟨(R (R Z2480 u46 46) u64 64),Z6006,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3500,(R Z6789 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z875,(R (R Z4743 u12 12) u76 76),(R Z7787 u104 104),Z875⟩,⟨(R Z1762 u114 114),(R Z5327 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2772,Z6209,Z2772,Z2772⟩,⟨Z3677,Z6929,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3883,(R Z7129 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z4854 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z5538,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6434,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4167 u84 84) u114 114),(R (R Z7434 u28 28) u80 80),(R u1 Z389 1)⟩,⟨Z1381,(R Z5015 u114 114),Z1381,Z1381⟩,⟨(R u107 Z2270 107),(R Z5775 u114 114),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,Z6670,Z3351,Z3351⟩⟩,⟨⟨Z663,Z4455,(R Z7623 u104 104),Z663⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5174 u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6040,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,(R Z6840 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z917,(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R (R Z7835 u52 52) u104 104),Z917⟩,⟨Z1831,(R (R Z5357 u90 90) u114 114),Z1831,Z1831⟩,⟨(R u56 Z2826 56),Z6269,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3733,Z6965,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z6992 u28 28),(R u1 Z4 1)⟩,⟨Z940,(R (R Z4769 u12 12) u76 76),Z940,Z940⟩,⟨Z1859,(R Z5371 u90 90),Z1859,Z1859⟩,⟨(R u56 Z2831 56),Z6292,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3903 u84 84),Z7146,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4863 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5559,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z6494 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4195,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u65 Z418 65)⟩,⟨Z1391,Z5038,Z1391,Z1391⟩,⟨Z2279,(R Z5824 u114 114),Z2279,Z2279⟩,⟨Z3359,(R (R Z6684 u52 52) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z683,(R Z4490 u114 114),(R (R Z7690 u28 28) u99 99),Z683⟩,⟨Z1639,(R Z5185 u84 84),Z1639,Z1639⟩,⟨(R Z2582 u52 52),Z6058,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3568,(R Z6849 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R Z7022 u104 104),(R u65 Z25 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1900,Z5418,Z1900,Z1900⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z6332 u80 80) u104 104),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z293,(R (R Z3998 u12 12) u76 76),(R Z7241 u99 99),Z293⟩,⟨(R u56 Z1201 56),(R (R Z4896 u12 12) u76 76),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2119 121),(R Z5611 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3116,(R Z6534 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z473,(R Z4267 u90 90),(R (R Z7486 u52 52) u80 80),Z473⟩,⟨(R u85 Z1475 85),(R Z5071 u84 84),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2336,Z5910,Z2336,Z2336⟩,⟨Z3420,Z6731,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z725 7),Z4582,(R Z7732 u52 52),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5256,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6114,Z2657,Z2657⟩,⟨Z3611,(R Z6883 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R (R Z7072 u28 28) u80 80),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z4809 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1927,Z5462,Z1927,Z1927⟩,⟨(R u121 Z2949 121),Z6372,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4034 u12 12) u76 76),(R Z7299 u80 80),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z4941 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z5659,Z2177,Z2177⟩,⟨(R u126 Z3204 126),(R Z6574 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4339,(R Z7537 u52 52),(R Z540 u76 76)⟩,⟨Z1555,(R Z5105 u84 84),Z1555,Z1555⟩,⟨(R u107 Z2438 107),Z5980,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3458,(R Z6757 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),Z4702,(R (R Z7759 u28 28) u104 104),(R u65 Z840 65)⟩,⟨Z1736,(R Z5299 u114 114),Z1736,Z1736⟩,⟨(R Z2740 u61 61),(R Z6174 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3649,Z6900,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,Z7094,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R Z4834 u12 12) u76 76),Z1114,Z1114⟩,⟨(R (R Z1972 u104 104) u110 110),Z5511,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2965,(R Z6412 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4127 u84 84) u90 90),Z7367,(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z4983,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5736,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3318,(R (R Z6634 u99 99) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z641,Z4407,(R (R Z7592 u28 28) u104 104),Z641⟩,⟨Z1591,(R Z5138 u84 84),Z1591,Z1591⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6018,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3509,(R Z6808 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z880,(R (R Z4749 u12 12) u76 76),(R (R Z7798 u99 99) u104 104),Z880⟩,⟨(R Z1789 u43 43),(R (R Z5334 u90 90) u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6230,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3696,(R Z6937 u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R (R Z6996 u28 28) u104 104),(R u1 Z9 1)⟩,⟨Z958,(R (R Z4773 u12 12) u76 76),Z958,Z958⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5378 u90 90),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2863,(R Z6308 u80 80),Z2863,Z2863⟩⟩,⟨⟨Z268,(R (R Z3974 u12 12) u76 76),(R (R Z7156 u52 52) u99 99),Z268⟩,⟨(R u71 Z1172 71),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z5570,Z2041,Z2041⟩,⟨Z3071,(R Z6506 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),Z4215,(R (R (R Z7451 u28 28) u52 52) u80 80),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5045 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2294 u76 76),Z5833,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3376,(R Z6702 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z703 u110 110),Z4499,(R Z7696 u28 28),(R Z703 u110 110)⟩,⟨(R Z1653 u80 80),(R Z5198 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2613,Z6066,Z2613,Z2613⟩,⟨Z3574,(R Z6858 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R (R Z7029 u52 52) u104 104),(R u65 Z32 65)⟩,⟨(R u85 Z1054 85),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1908,Z5423,Z1908,Z1908⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z6342 u52 52) u80 80),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4007 u12 12) u76 76),(R (R Z7252 u28 28) u104 104),(R Z298 u69 69)⟩,⟨Z1222,(R Z4908 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z5626 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3120,(R (R Z6544 u28 28) u99 99),Z3120,Z3120⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4286 u90 90),(R Z7499 u52 52),(R (R Z489 u76 76) u90 90)⟩,⟨Z1485,(R (R Z5078 u84 84) u90 90),Z1485,Z1485⟩,⟨(R Z2345 u110 110),Z5956,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3428,Z6735,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z4635,(R Z7737 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u99 99),(R Z6130 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3616,Z6887,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R (R Z7077 u80 80) u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R Z4816 u12 12) u76 76),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z1936,Z5469,Z1936,Z1936⟩,⟨(R u121 Z2953 121),(R Z6382 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4050 u84 84),(R (R Z7305 u52 52) u80 80),(R u71 Z327 71)⟩,⟨(R Z1282 u90 90),(R Z4950 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2187 u110 110),Z5685,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3229 63),(R Z6584 u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z612,(R Z4347 u114 114),(R Z7557 u104 104),Z612⟩,⟨Z1564,(R Z5111 u84 84),Z1564,Z1564⟩,⟨Z2459,(R Z5992 u28 28),Z2459,Z2459⟩,⟨Z3472,(R Z6764 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z7765 u28 28),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1749,(R Z5314 u90 90),Z1749,Z1749⟩,⟨(R u85 Z2752 85),Z6190,(R u85 Z2752 85),(R u85 Z2752 85)⟩,⟨Z3663,Z6919,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z160,Z3876,(R Z7100 u99 99),Z160⟩,⟨Z1121,(R (R Z4842 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1977,Z5516,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6420,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4139 u84 84),(R Z7383 u104 104),(R u7 Z343 7)⟩,⟨Z1369,Z4987,Z1369,Z1369⟩,⟨Z2253,Z5748,Z2253,Z2253⟩,⟨Z3323,(R (R Z6646 u52 52) u99 99),Z3323,Z3323⟩⟩,⟨⟨(R Z649 u69 69),Z4431,(R Z7596 u28 28),(R Z649 u69 69)⟩,⟨(R Z1603 u127 127),(R Z5149 u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2512 57),Z6026,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,Z6817,Z3528,Z3528⟩⟩,⟨⟨Z887,(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z7808 u104 104),Z887⟩,⟨Z1819,(R Z5342 u90 90),Z1819,Z1819⟩,⟨(R u62 Z2790 62),Z6244,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3712,(R (R Z6941 u80 80) u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7003,(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,(R Z5395 u90 90),Z1876,Z1876⟩,⟨(R Z2874 u120 120),(R Z6314 u80 80),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z284,(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7165 u52 52) u104 104),Z284⟩,⟨Z1184,(R (R (R Z4883 u12 12) u76 76) u114 114),Z1184,Z1184⟩,⟨Z2048,Z5577,Z2048,Z2048⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6514 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z436,(R Z4231 u114 114),(R Z7458 u80 80),Z436⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5058 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2313,Z5843,Z2313,Z2313⟩,⟨Z3384,Z6715,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4527,(R Z7707 u104 104),(R u7 Z710 7)⟩,⟨(R Z1657 u80 80),(R Z5204 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2635 u52 52),Z6080,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3591,(R (R Z6864 u99 99) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R Z7058 u28 28),(R u1 Z36 1)⟩,⟨(R u85 Z1062 85),(R (R Z4799 u12 12) u76 76),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1918,Z5431,Z1918,Z1918⟩,⟨(R u57 Z2937 57),Z6352,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4019 u12 12) u76 76),(R Z7274 u99 99),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4915 u84 84) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2151,Z5633,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6552 u28 28) u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4299 u90 90),Z7516,Z493⟩,⟨(R u126 Z1530 126),(R (R Z5083 u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2415 63),Z5962,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3445,Z6740,Z3445,Z3445⟩⟩,⟨⟨Z773,Z4654,(R (R Z7743 u28 28) u104 104),Z773⟩,⟨Z1718,Z5275,Z1718,Z1718⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6145,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3632,Z6892,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7082,(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R (R Z4821 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1947,Z5486,Z1947,Z1947⟩,⟨(R u121 Z2957 121),Z6392,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4069,Z7326,(R u71 Z331 71)⟩,⟨(R Z1313 u30 30),Z4964,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u107 Z2221 107),(R Z5696 u114 114),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6600,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,Z4363,(R Z7566 u52 52),Z625⟩,⟨(R u63 Z1572 63),(R Z5120 u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6000,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3489,(R (R Z6783 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z4739 u12 12) u76 76),(R Z7776 u99 99),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1759 u114 114),(R (R Z5321 u90 90) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u85 Z2761 85),Z6200,(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3672,(R Z6925 u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3880,(R Z7123 u104 104),(R Z166 u12 12)⟩,⟨(R u7 Z1137 7),(R (R Z4849 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5535,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6428,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4159 u84 84),(R (R Z7413 u28 28) u80 80),(R u71 Z366 71)⟩,⟨Z1375,Z5008,Z1375,Z1375⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5768 u114 114),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3335,(R Z6656 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z653,(R Z4446 u114 114),(R (R Z7613 u99 99) u104 104),Z653⟩,⟨Z1614,(R Z5155 u84 84),Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6032,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z6835,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R (R Z7825 u52 52) u99 99) u104 104),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1825,(R Z5348 u90 90),Z1825,Z1825⟩,⟨(R u126 Z2818 126),Z6264,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3727,Z6955,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R Z7016 u99 99),(R u65 Z19 65)⟩,⟨Z973,(R (R (R Z4784 u12 12) u76 76) u90 90),Z973,Z973⟩,⟨Z1894,(R (R Z5404 u90 90) u114 114),Z1894,Z1894⟩,⟨(R u56 Z2881 56),(R (R Z6324 u80 80) u99 99),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z289,(R (R Z3990 u12 12) u76 76),(R (R Z7195 u80 80) u99 99),Z289⟩,⟨Z1193,(R (R (R Z4889 u12 12) u76 76) u114 114),Z1193,Z1193⟩,⟨(R u57 Z2100 57),(R Z5602 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3106,(R Z6526 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z459,(R Z4255 u90 90),(R (R (R Z7472 u52 52) u80 80) u99 99),Z459⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z5066 u84 84),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5858 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6725,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4546,(R (R Z7716 u52 52) u99 99),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5220,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,(R Z6094 u52 52),Z2644,Z2644⟩,⟨Z3596,(R Z6874 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7063 u104 104),(R u1 Z40 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z4803 u12 12) u76 76),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z1922 u69 69),Z5439,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2945 57),(R Z6364 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4026 u12 12) u76 76) u114 114),(R Z7293 u80 80),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R Z4931 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),(R Z5639 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3199 126),(R (R Z6562 u28 28) u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4318,(R (R Z7524 u28 28) u99 99),(R Z519 u43 43)⟩,⟨(R u126 Z1542 126),(R Z5089 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,(R Z5972 u80 80),Z2429,Z2429⟩,⟨Z3452,Z6745,Z3452,Z3452⟩⟩,⟨⟨Z782,(R Z4674 u114 114),(R (R Z7750 u28 28) u99 99),Z782⟩,⟨Z1729,Z5290,Z1729,Z1729⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6162 u52 52),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3642,(R Z6896 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R Z7088 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1108 85),(R (R Z4828 u12 12) u76 76),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1957,(R Z5497 u114 114),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z6406,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4095,(R Z7356 u28 28),(R u7 Z335 7)⟩,⟨Z1355,Z4972,Z1355,Z1355⟩,⟨(R u107 Z2234 107),(R Z5711 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3303 126),(R Z6622 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z631,Z4383,(R Z7588 u28 28),Z631⟩,⟨Z1582,(R Z5125 u84 84),Z1582,Z1582⟩,⟨Z2486,Z6008,Z2486,Z2486⟩,⟨Z3501,(R (R Z6791 u52 52) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z876,(R (R Z4744 u12 12) u76 76),(R Z7788 u104 104),Z876⟩,⟨(R Z1763 u114 114),(R Z5328 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6212,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3689,Z6931,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3884,(R (R Z7130 u28 28) u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z4857 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z5540,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6438,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4171 u84 84),(R (R Z7437 u80 80) u99 99),(R u1 Z392 1)⟩,⟨Z1386,Z5016,Z1386,Z1386⟩,⟨(R u107 Z2271 107),(R Z5777 u114 114),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3352,Z6672,Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4462,(R (R Z7625 u52 52) u104 104),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5178 u84 84) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6044 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,(R (R Z6841 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z919,(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z7844 u52 52) u104 104),Z919⟩,⟨Z1833,(R Z5361 u90 90),Z1833,Z1833⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6272,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3735,(R Z6969 u52 52),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R Z6993 u28 28),(R u1 Z5 1)⟩,⟨Z941,(R (R Z4770 u12 12) u76 76),Z941,Z941⟩,⟨Z1860,(R Z5374 u90 90),Z1860,Z1860⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6296 u80 80),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3915,(R Z7147 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z4864 u12 12) u76 76),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u71 Z2023 71),Z5561,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6498,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4199,(R (R Z7447 u28 28) u80 80),(R u65 Z421 65)⟩,⟨Z1392,Z5040,Z1392,Z1392⟩,⟨Z2280,(R Z5826 u114 114),Z2280,Z2280⟩,⟨Z3372,(R Z6686 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4491 u114 114),(R (R Z7692 u28 28) u104 104),(R (R Z700 u80 80) u110 110)⟩,⟨Z1641,(R Z5188 u84 84),Z1641,Z1641⟩,⟨(R Z2584 u52 52),Z6060,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3569,Z6852,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,Z7023,(R u65 Z26 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1902,Z5419,Z1902,Z1902⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6334 u80 80),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z3999 u12 12) u76 76),(R Z7246 u52 52),(R Z294 u69 69)⟩,⟨(R u56 Z1202 56),(R (R Z4899 u12 12) u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5612,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3117,(R Z6536 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z484,(R Z4271 u90 90),Z7490,Z484⟩,⟨Z1476,(R (R Z5073 u84 84) u90 90),Z1476,Z1476⟩,⟨Z2339,(R Z5926 u99 99),Z2339,Z2339⟩,⟨Z3422,Z6732,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),Z4583,(R (R Z7734 u28 28) u99 99),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5261,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u99 99),Z6116,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3613,Z6884,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z7073 u80 80),(R u65 Z62 65)⟩,⟨Z1088,(R (R Z4813 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1928,Z5465,Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R Z6374 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4035 u12 12) u76 76),(R (R Z7300 u80 80) u99 99),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z4944 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u110 110),Z5661,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3206 126),(R Z6576 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,Z4342,(R Z7541 u104 104),Z599⟩,⟨(R u63 Z1557 63),(R Z5108 u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 Z2440 107),Z5986,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3469,(R Z6759 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z4715,(R (R (R Z7761 u28 28) u52 52) u104 104),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1739,(R Z5301 u114 114),Z1739,Z1739⟩,⟨(R (R Z2741 u21 21) u61 61),(R Z6176 u80 80),(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩,⟨Z3651,(R Z6910 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,Z7096,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R (R Z4836 u12 12) u76 76),Z1116,Z1116⟩,⟨(R (R Z1974 u104 104) u110 110),Z5513,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6414,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4130 u84 84),(R Z7370 u99 99),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z4984,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5738 u114 114),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3319,(R (R Z6636 u99 99) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z644,Z4415,(R Z7593 u28 28),Z644⟩,⟨Z1600,(R Z5141 u84 84),Z1600,Z1600⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6020,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3512,(R Z6811 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z882,(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7799 u99 99),Z882⟩,⟨(R Z1790 u43 43),(R Z5338 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6232,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3707,(R Z6938 u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R Z6997 u28 28),(R u1 Z12 1)⟩,⟨Z961,(R (R Z4774 u12 12) u76 76),Z961,Z961⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5380 u90 90),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2864,(R (R Z6309 u28 28) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z269,(R (R Z3975 u12 12) u76 76),(R Z7158 u104 104),Z269⟩,⟨(R u71 Z1174 71),(R (R Z4878 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2042 56),(R Z5572 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6508 u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4223,(R (R Z7454 u80 80) u99 99),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5047,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,(R Z5838 u114 114),Z2295,Z2295⟩,⟨Z3378,Z6708,Z3378,Z3378⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4506,(R Z7698 u99 99),(R (R Z704 u80 80) u110 110)⟩,⟨Z1654,(R Z5200 u90 90),Z1654,Z1654⟩,⟨Z2626,Z6068,Z2626,Z2626⟩,⟨Z3575,Z6859,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7039,(R u65 Z33 65)⟩,⟨(R u85 Z1056 85),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1909,(R Z5425 u114 114),Z1909,Z1909⟩,⟨(R u57 Z2933 57),(R Z6346 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4010 u12 12) u76 76),(R (R Z7255 u28 28) u52 52),(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),(R Z4909 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z5627,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3121,(R Z6546 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4287 u90 90),(R Z7512 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u85 Z1487 85),(R (R Z5080 u84 84) u90 90),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2346 u110 110),Z5957,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3430,Z6737,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4643,(R (R Z7739 u28 28) u52 52),(R u71 Z749 71)⟩,⟨(R Z1706 u99 99),Z5269,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2665 u99 99),(R Z6132 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3618,Z6888,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7078 u80 80),(R u65 Z66 65)⟩,⟨(R Z1099 u21 21),(R (R Z4818 u12 12) u76 76),(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z1937,Z5471,Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R Z6384 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4051 u84 84),Z7314,(R u71 Z328 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4959,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2188 u110 110),(R Z5687 u114 114),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3230 63),Z6586,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z615,Z4350,(R (R Z7559 u52 52) u104 104),Z615⟩,⟨(R u63 Z1566 63),(R Z5115 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,Z5994,Z2461,Z2461⟩,⟨Z3473,(R Z6769 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4736 u12 12) u76 76),(R (R Z7766 u28 28) u52 52),(R u65 Z851 65)⟩,⟨Z1751,(R Z5316 u90 90),Z1751,Z1751⟩,⟨(R u85 Z2755 85),Z6192,(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨Z3665,(R Z6922 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3877,(R Z7102 u104 104),(R Z162 u12 12)⟩,⟨Z1128,(R (R (R Z4843 u12 12) u76 76) u114 114),Z1128,Z1128⟩,⟨(R u7 Z1981 7),Z5517,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6422 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4142 u84 84),(R (R Z7390 u52 52) u104 104),(R u7 Z344 7)⟩,⟨Z1370,Z4989,Z1370,Z1370⟩,⟨Z2254,(R Z5762 u114 114),Z2254,Z2254⟩,⟨Z3326,(R Z6650 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z650 u69 69),Z4439,(R Z7603 u52 52),(R Z650 u69 69)⟩,⟨(R Z1604 u127 127),(R Z5150 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2515 57),Z6028,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3530,(R Z6829 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z7810 u52 52) u104 104),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,(R Z5345 u90 90),Z1820,Z1820⟩,⟨(R u62 Z2792 62),Z6252,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3713,(R Z6949 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R Z7007 u52 52),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R (R Z4779 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R (R Z5397 u90 90) u114 114),Z1879,Z1879⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6316 u80 80),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z286,(R (R Z3982 u12 12) u76 76),Z7167,Z286⟩,⟨Z1187,(R (R Z4884 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2052,(R Z5592 u114 114),Z2052,Z2052⟩,⟨Z3102,(R Z6516 u104 104),Z3102,Z3102⟩⟩,⟨⟨Z440,Z4237,(R (R Z7461 u80 80) u99 99),Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5060 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5848,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,(R Z6716 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z4531 u114 114),(R Z7712 u99 99),(R u7 Z713 7)⟩,⟨(R Z1658 u80 80),(R Z5206 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2637 u52 52),(R Z6082 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3593,(R Z6865 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,Z7059,(R u1 Z37 1)⟩,⟨(R u85 Z1064 85),(R (R Z4800 u12 12) u76 76),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z1919 u69 69),Z5433,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2939 57),Z6358,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4022 u12 12) u76 76),(R (R Z7276 u52 52) u99 99),(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4917 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),Z5634,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6554 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4306 u90 90),(R Z7520 u52 52),(R Z514 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5084 u84 84) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2417 63),Z5964,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3446,(R Z6741 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z774,Z4658,(R Z7744 u28 28),Z774⟩,⟨Z1723,Z5285,Z1723,Z1723⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6146,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3633,Z6893,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7084,(R u65 Z70 65)⟩,⟨(R u85 Z1103 85),(R (R Z4822 u12 12) u76 76),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1948 u46 46),(R Z5488 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2958 121),(R Z6394 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4071,(R Z7346 u99 99),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4966,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2222 107),Z5698,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6602 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,Z4369,(R Z7578 u28 28),Z626⟩,⟨Z1574,(R (R Z5121 u84 84) u114 114),Z1574,Z1574⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6002 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3495,(R (R Z6786 u80 80) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z864,(R (R Z4740 u12 12) u76 76),(R (R Z7777 u99 99) u104 104),Z864⟩,⟨Z1760,(R Z5323 u90 90),Z1760,Z1760⟩,⟨(R u85 Z2764 85),(R Z6206 u99 99),(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3674,Z6926,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3881,Z7124,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z4852 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5536 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z6430 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4162 u84 84),(R (R Z7416 u80 80) u99 99),(R (R Z386 u80 80) u104 104)⟩,⟨Z1378,Z5010,Z1378,Z1378⟩,⟨(R (R Z2267 u12 12) u43 43),Z5772,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3339,Z6664,Z3339,Z3339⟩⟩,⟨⟨Z654,(R Z4447 u114 114),(R Z7614 u99 99),Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5168 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6036,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R Z6837 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z7828 u52 52) u99 99),(R (R Z915 u90 90) u114 114)⟩,⟨Z1827,(R Z5350 u90 90),Z1827,Z1827⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6266 u99 99),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3729,(R Z6957 u52 52),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R (R Z7017 u99 99) u104 104),(R u65 Z21 65)⟩,⟨Z976,(R (R (R Z4785 u12 12) u76 76) u90 90),Z976,Z976⟩,⟨Z1897,(R (R Z5406 u90 90) u114 114),Z1897,Z1897⟩,⟨(R u56 Z2882 56),(R Z6325 u80 80),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z290,(R (R Z3994 u12 12) u76 76),(R Z7213 u52 52),Z290⟩,⟨(R u56 Z1195 56),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5606,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3107,Z6530,Z3107,Z3107⟩⟩,⟨⟨(R Z461 u12 12),(R Z4259 u90 90),(R (R Z7479 u80 80) u104 104),(R Z461 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5067 u84 84) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5864,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,(R Z6726 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),Z4562,(R Z7723 u104 104),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5229 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6098,Z2646,Z2646⟩,⟨Z3608,(R (R Z6876 u52 52) u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7068 u80 80),(R u1 Z41 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z4806 u12 12) u76 76),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z1923 u69 69),Z5441,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2946 57),Z6366,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4027 u12 12) u76 76) u114 114),(R Z7294 u80 80),(R u7 Z315 7)⟩,⟨(R u57 Z1245 57),(R Z4937 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2164,(R Z5641 u114 114),Z2164,Z2164⟩,⟨(R u126 Z3200 126),(R Z6568 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z531,Z4322,(R (R Z7526 u28 28) u104 104),Z531⟩,⟨(R u126 Z1546 126),(R (R Z5096 u84 84) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2431,Z5974,Z2431,Z2431⟩,⟨Z3454,(R Z6746 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R Z783 u12 12),(R Z4679 u114 114),(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z783 u12 12)⟩,⟨Z1732,(R Z5292 u114 114),Z1732,Z1732⟩,⟨Z2719,(R Z6164 u52 52),Z2719,Z2719⟩,⟨Z3644,Z6897,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R Z7090 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1110 85),(R (R Z4830 u12 12) u76 76),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1960,Z5504,Z1960,Z1960⟩,⟨(R u121 Z2962 121),Z6408,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4107,(R (R Z7357 u28 28) u104 104),(R u7 Z336 7)⟩,⟨Z1358,(R Z4973 u114 114),Z1358,Z1358⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5715,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3306 126),Z6626,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,Z4391,(R Z7589 u28 28),Z632⟩,⟨Z1584,(R Z5127 u84 84),Z1584,Z1584⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6010 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3503,(R Z6796 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z877,(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R Z7789 u52 52) u104 104),Z877⟩,⟨(R Z1764 u114 114),(R Z5329 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 Z2777 62),(R Z6214 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3690,(R Z6932 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3885,(R (R Z7132 u28 28) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z4860 u12 12) u76 76),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1996 7),Z5544,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6440,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4182 u84 84),(R (R Z7442 u52 52) u80 80),(R u1 Z395 1)⟩,⟨Z1388,Z5019,Z1388,Z1388⟩,⟨(R u107 Z2273 107),Z5784,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3353,(R Z6674 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4471,(R Z7628 u52 52),(R (R Z676 u30 30) u46 46)⟩,⟨Z1633,(R (R Z5179 u84 84) u114 114),Z1633,Z1633⟩,⟨(R Z2556 u114 114),Z6048,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3563,(R (R Z6843 u28 28) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z922,(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R Z7848 u52 52) u104 104),Z922⟩,⟨Z1836,(R Z5365 u90 90),Z1836,Z1836⟩,⟨(R u56 Z2828 56),(R Z6276 u104 104),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3737,Z6986,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,(R (R Z6994 u28 28) u99 99),(R u1 Z6 1)⟩,⟨Z942,(R (R Z4771 u12 12) u76 76),Z942,Z942⟩,⟨Z1864,(R Z5375 u90 90),Z1864,Z1864⟩,⟨(R u63 Z2836 63),(R Z6298 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z247,Z3947,(R (R Z7153 u99 99) u104 104),Z247⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z4866 u12 12) u76 76),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u56 Z2036 56),(R Z5566 u114 114),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z3059 121),Z6500,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4203,(R (R (R Z7448 u28 28) u80 80) u104 104),(R u65 Z422 65)⟩,⟨Z1393,(R Z5042 u114 114),Z1393,Z1393⟩,⟨Z2282,Z5828,Z2282,Z2282⟩,⟨Z3373,(R Z6688 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4494,(R Z7693 u28 28),(R (R Z701 u80 80) u110 110)⟩,⟨Z1643,(R Z5193 u90 90),Z1643,Z1643⟩,⟨Z2585,(R Z6062 u28 28),Z2585,Z2585⟩,⟨Z3570,(R Z6854 u52 52),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,Z7024,(R u65 Z27 65)⟩,⟨(R u85 Z1051 85),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1903,Z5420,Z1903,Z1903⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6338 u80 80),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4002 u12 12) u76 76),(R Z7248 u28 28),(R Z295 u69 69)⟩,⟨Z1203,(R Z4904 u84 84),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5615,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3118,(R Z6538 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4275 u90 90),(R Z7491 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u85 Z1481 85),(R (R Z5074 u84 84) u90 90),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2342 u110 110),Z5942,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3425,(R Z6733 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z4623,(R Z7735 u28 28),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5262 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u99 99),Z6118,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3614,Z6885,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R Z7074 u80 80),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z4814 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1931,Z5466,Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R Z6376 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4042 u12 12) u76 76),(R (R Z7302 u80 80) u104 104),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z4946 u90 90) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u110 110),(R Z5666 u114 114),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3208 126),Z6580,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z606,Z4343,(R (R Z7547 u99 99) u104 104),Z606⟩,⟨Z1558,(R (R Z5109 u84 84) u114 114),Z1558,Z1558⟩,⟨(R Z2451 u127 127),Z5988,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,Z6760,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z7762 u28 28) u104 104),(R u65 Z845 65)⟩,⟨Z1740,Z5308,Z1740,Z1740⟩,⟨(R (R Z2743 u21 21) u61 61),Z6180,(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩,⟨Z3656,Z6911,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R Z7097 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R Z4838 u12 12) u76 76),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z5514,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6416,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4135 u84 84),(R Z7377 u99 99),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R Z4985 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5739 u114 114),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3321,(R Z6640 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z646 u69 69),Z4422,(R Z7594 u28 28),(R Z646 u69 69)⟩,⟨(R Z1601 u127 127),(R (R Z5142 u84 84) u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2507,(R Z6022 u52 52),Z2507,Z2507⟩,⟨Z3515,Z6814,Z3515,Z3515⟩⟩,⟨⟨Z884,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z7800 u99 99),Z884⟩,⟨(R Z1791 u43 43),(R Z5340 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6236 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3708,(R (R Z6939 u80 80) u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R Z6998 u28 28),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z4776 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5391 u90 90) u114 114),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z6310 u28 28) u80 80),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z270,(R (R (R Z3977 u12 12) u76 76) u84 84),(R Z7163 u104 104),Z270⟩,⟨(R u71 Z1175 71),(R (R Z4879 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2044 56),(R Z5573 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6510,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4226,(R (R Z7456 u80 80) u104 104),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5049,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2306,(R Z5839 u114 114),Z2306,Z2306⟩,⟨Z3380,(R Z6710 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z705,Z4515,(R Z7703 u52 52),Z705⟩,⟨(R Z1655 u80 80),(R Z5201 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2631,(R Z6074 u99 99),Z2631,Z2631⟩,⟨Z3579,Z6860,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,Z7054,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1058 85),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1911,Z5427,Z1911,Z1911⟩,⟨(R u57 Z2935 57),(R Z6348 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4011 u12 12) u76 76),(R Z7265 u99 99),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4910 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,Z5630,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4291 u90 90) u114 114),Z7513,(R Z491 u90 90)⟩,⟨(R u85 Z1490 85),(R (R Z5081 u84 84) u90 90),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨Z3441,(R Z6738 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4650 u114 114),(R Z7740 u28 28),(R u71 Z751 71)⟩,⟨Z1712,(R Z5271 u114 114),Z1712,Z1712⟩,⟨Z2700,Z6134,Z2700,Z2700⟩,⟨Z3619,Z6890,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R (R Z7080 u52 52) u80 80),(R u65 Z67 65)⟩,⟨(R (R Z1100 u21 21) u30 30),(R (R Z4819 u12 12) u76 76),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨Z1943,(R Z5482 u114 114),Z1943,Z1943⟩,⟨(R u121 Z2955 121),Z6386,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4055,(R Z7322 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4960 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2216 107),Z5691,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u63 Z3231 63),Z6592,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z620,Z4355,(R Z7564 u52 52),Z620⟩,⟨(R u63 Z1568 63),(R Z5117 u84 84),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2463,Z5996,Z2463,Z2463⟩,⟨Z3475,(R Z6772 u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4737 u12 12) u76 76),(R (R Z7768 u28 28) u52 52),(R u65 Z853 65)⟩,⟨Z1753,(R Z5319 u90 90),Z1753,Z1753⟩,⟨Z2757,(R Z6194 u28 28),Z2757,Z2757⟩,⟨Z3670,Z6923,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3878,Z7103,(R Z163 u12 12)⟩,⟨Z1129,(R (R Z4845 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z5519,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6424 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4147 u84 84),(R (R Z7404 u80 80) u99 99),(R u71 Z361 71)⟩,⟨Z1372,(R Z5006 u114 114),Z1372,Z1372⟩,⟨Z2256,Z5764,Z2256,Z2256⟩,⟨Z3328,(R Z6652 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u69 69),Z4442,(R Z7605 u99 99),(R Z651 u69 69)⟩,⟨(R Z1605 u127 127),(R (R Z5151 u84 84) u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2516 57),Z6029,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3531,(R Z6832 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7817 u52 52),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1822,(R (R Z5346 u90 90) u114 114),Z1822,Z1822⟩,⟨(R u126 Z2806 126),(R Z6256 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3715,Z6951,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,Z7010,(R u1 Z17 1)⟩,⟨Z969,(R (R Z4780 u12 12) u76 76),Z969,Z969⟩,⟨Z1885,(R Z5399 u90 90),Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6318 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z287,(R (R Z3983 u12 12) u76 76),(R Z7168 u52 52),Z287⟩,⟨(R u56 Z1189 56),(R (R Z4885 u12 12) u76 76),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2083,Z5596,Z2083,Z2083⟩,⟨Z3103,Z6518,Z3103,Z3103⟩⟩,⟨⟨Z446,Z4239,(R (R (R Z7469 u80 80) u99 99) u104 104),Z446⟩,⟨Z1447,(R Z5063 u84 84),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5853 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,(R Z6721 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z4534,(R (R Z7713 u99 99) u104 104),(R u7 Z714 7)⟩,⟨Z1659,(R Z5216 u114 114),Z1659,Z1659⟩,⟨Z2640,(R Z6084 u104 104),Z2640,Z2640⟩,⟨Z3594,(R Z6866 u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,Z7060,(R u1 Z38 1)⟩,⟨(R u85 Z1067 85),(R (R Z4801 u12 12) u76 76),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R Z1920 u69 69),Z5435,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2940 57),Z6360,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4023 u12 12) u76 76),(R Z7283 u104 104),(R u7 Z310 7)⟩,⟨Z1235,(R Z4919 u84 84),Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z5636,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3195 126),(R Z6558 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4307 u90 90),(R Z7522 u28 28),(R (R Z515 u12 12) u43 43)⟩,⟨(R u126 Z1536 126),(R (R Z5086 u84 84) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2423 u43 43),Z5968,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,(R Z6743 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z779 u12 12),Z4659,(R (R Z7746 u28 28) u52 52),(R Z779 u12 12)⟩,⟨Z1724,(R Z5286 u114 114),Z1724,Z1724⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6150 u104 104),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3635,(R Z6894 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7085 u28 28),(R u65 Z71 65)⟩,⟨(R u85 Z1105 85),(R (R Z4824 u12 12) u76 76),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z1949 u46 46),Z5490,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2959 121),Z6398,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4079,Z7347,(R u71 (R Z333 u69 69) 71)⟩,⟨Z1341,Z4968,Z1341,Z1341⟩,⟨(R u107 Z2225 107),Z5700,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6610 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,Z4371,(R Z7581 u99 99),Z628⟩,⟨Z1580,(R Z5122 u84 84),Z1580,Z1580⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6004 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3498,(R (R Z6788 u80 80) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z873,(R (R Z4741 u12 12) u76 76),(R (R Z7780 u52 52) u99 99),Z873⟩,⟨(R Z1761 u114 114),(R Z5325 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2766,(R Z6208 u99 99),Z2766,Z2766⟩,⟨Z3675,(R Z6927 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3882,(R Z7128 u28 28),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z5537,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z6432 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z4163 u84 84),(R (R Z7421 u52 52) u80 80),Z387⟩,⟨Z1379,Z5013,Z1379,Z1379⟩,⟨(R u107 Z2269 107),(R Z5774 u114 114),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3341,(R Z6666 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z657,Z4450,(R (R Z7616 u52 52) u99 99),Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5172 u84 84) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6038,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R Z6839 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R Z7832 u52 52) u99 99),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1829,(R Z5355 u90 90),Z1829,Z1829⟩,⟨Z2825,(R Z6268 u99 99),Z2825,Z2825⟩,⟨Z3732,(R Z6961 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7018 u99 99),(R u65 Z22 65)⟩,⟨Z982,(R (R (R Z4786 u12 12) u76 76) u90 90),Z982,Z982⟩,⟨Z1898,(R Z5410 u90 90),Z1898,Z1898⟩,⟨(R u56 Z2888 56),(R Z6328 u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z291,(R (R Z3995 u12 12) u76 76),(R Z7217 u28 28),Z291⟩,⟨(R u56 Z1197 56),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2115 121),Z5609,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3114,Z6532,Z3114,Z3114⟩⟩,⟨⟨(R Z462 u12 12),(R Z4263 u90 90),(R (R (R Z7481 u52 52) u80 80) u104 104),(R Z462 u12 12)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),(R Z5068 u84 84),(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨Z2332,Z5890,Z2332,Z2332⟩,⟨Z3413,Z6727,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),Z4563,(R (R Z7725 u52 52) u104 104),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5241 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2648,Z6100,Z2648,Z2648⟩,⟨Z3609,(R Z6879 u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R Z7069 u80 80),(R u1 Z42 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1924,Z5452,Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z6368,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4030 u12 12) u76 76),(R (R Z7297 u28 28) u80 80),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R Z4938 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z5648,Z2166,Z2166⟩,⟨(R u126 Z3201 126),Z6570,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4326,(R Z7527 u28 28),(R u107 Z535 107)⟩,⟨Z1553,(R Z5102 u84 84),Z1553,Z1553⟩,⟨(R u107 Z2432 107),Z5976,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3455,Z6747,Z3455,Z3455⟩⟩,⟨⟨Z811,(R Z4686 u114 114),(R (R Z7753 u28 28) u99 99),Z811⟩,⟨Z1734,Z5294,Z1734,Z1734⟩,⟨Z2722,Z6166,Z2722,Z2722⟩,⟨Z3645,Z6898,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,Z7091,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1112 85),(R (R Z4831 u12 12) u76 76),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1969,Z5509,Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R Z6409 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4115,(R (R Z7360 u28 28) u52 52),(R u7 Z337 7)⟩,⟨Z1359,Z4975,Z1359,Z1359⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5726 u114 114),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6628,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z635,Z4394,(R (R Z7590 u28 28) u99 99),Z635⟩,⟨Z1585,(R Z5128 u84 84),Z1585,Z1585⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6012 u104 104),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3505,Z6800,Z3505,Z3505⟩⟩,⟨⟨Z878,(R (R Z4746 u12 12) u76 76),Z7791,Z878⟩,⟨(R Z1787 u43 43),(R Z5330 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2780 62),Z6224,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3691,(R Z6933 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3886,(R (R Z7135 u28 28) u52 52),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z4861 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R Z5545 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R Z6442 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4183 u84 84),(R (R Z7444 u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1389,Z5034,Z1389,Z1389⟩,⟨(R u107 Z2274 107),(R Z5817 u114 114),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3355,(R Z6680 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4475,(R Z7630 u52 52),(R (R Z677 u30 30) u46 46)⟩,⟨Z1634,(R (R Z5181 u84 84) u114 114),Z1634,Z1634⟩,⟨Z2566,Z6050,Z2566,Z2566⟩,⟨Z3564,(R Z6844 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z926,(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7849 u52 52),Z926⟩,⟨(R Z1844 u52 52),(R Z5366 u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u56 Z2829 56),Z6284,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3738,(R Z6987 u104 104),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37515 ok37515)
