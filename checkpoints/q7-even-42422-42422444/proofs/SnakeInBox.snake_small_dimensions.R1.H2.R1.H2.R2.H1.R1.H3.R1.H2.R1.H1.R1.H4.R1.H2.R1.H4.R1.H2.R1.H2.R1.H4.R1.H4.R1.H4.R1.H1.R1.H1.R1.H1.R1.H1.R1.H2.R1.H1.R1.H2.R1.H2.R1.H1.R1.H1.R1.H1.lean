import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35312 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 118753161773064) (lf 90117)) (node (lf 15235113123) (lf 1117019160754192486) (lf 90164651491364) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 918836585679126586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1130507970409906202) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 85769020735499) (lf 738667307924226060) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 10469851164) (lf 8781623047872106397734) (lf 11068532859376786292748)) (node (lf 119860928987282) (lf 1008918473160179788) (lf 119860928987282) (lf 119860928987282)) (node (lf 1693419988264583272) (lf 138000118186026) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182836931262867980292) (lf 425995) (lf 882786895388868628) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 8191327250706466537534) (lf 34638576050203)) (node (lf 123160269373646) (lf 1035947768177016922) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178765) (lf 1103509465208782916) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 13422878792) (lf 999913476552638486) (lf 121506572181645)) (node (lf 14161584323) (lf 1117018059967332404) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 134705744510984) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 855766396733407240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3408249) (lf 114361960480776) (lf 1597575)) (node (lf 1026915284114751620) (lf 8412490002516081475612) (lf 114360215715876) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 8486421113790339317824) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317388120112) (lf 137999447277600) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 647185) (lf 864785690750451723) (lf 7231889365801174908940) (lf 647185)) (node (lf 3288719403) (lf 11543167020) (lf 1044939574134423600) (lf 3288719403)) (node (lf 53332287348821) (lf 126457528238156) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854496202495295672) (lf 12349038640) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14564139159) (lf 125353386082358) (lf 999880487445512212) (lf 14564139159)) (node (lf 12685107373) (lf 7113982004) (lf 1044953867785797702) (lf 12685107373)) (node (lf 123710025113761) (lf 126459138850916) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 1130534361910591562) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 9060401236) (lf 114359544447002) (lf 6375596055)) (node (lf 125907840311429) (lf 12885426230) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 134699570216972) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 972862187813158920) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 94567060045835) (lf 972888576092618760) (lf 2483200005)) (node (lf 7046832167) (lf 85769020948508) (lf 91264163119142) (lf 7046832167)) (node (lf 7449731147) (lf 136352327729216) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1130514568150859812) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 94567328989228) (lf 882782497476739084) (lf 1695903)) (node (lf 4362477615) (lf 109962706092076) (lf 1044953867785797680) (lf 4362477615)) (node (lf 136354476007624) (lf 15033172052) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105533) (lf 138003608223792) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897410068490) (lf 102263910383674) (lf 828752501456273430) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 1117002666804314164) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 137998775795720) (lf 7181492323) (lf 7181492323)) (node (lf 3211553) (lf 738667307118723080) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293649) (lf 123151745466379) (lf 747685502295261216) (lf 53330676293649)) (node (lf 1646665) (lf 126450682986550) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 134700107087892) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539285) (lf 90163174998024) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899020805) (lf 85771235541020) (lf 6272568601973985820684) (lf 4899020805)) (node (lf 102815948431523) (lf 10469670940) (lf 8191210143922015158310) (lf 102815948431523)) (node (lf 123709085556881) (lf 8486511190180933402696) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 101166210834470) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 9060384820) (lf 720657308937617428) (lf 1812127763)) (node (lf 1387172460461703204) (lf 1008900880974135340) (lf 127555697705030) (lf 1387172460461703204)) (node (lf 9224371956933029609626) (lf 1117015860944044118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 13960151163) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1116998270033264704) (lf 114359276011542) (lf 18143888187405)) (node (lf 141300197744801) (lf 688180) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678058756990325784612) (lf 134702925594632) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506485) (lf 81367081844744) (lf 3506485) (lf 3506485))) (node (node (lf 15101075617) (lf 1035951068926492768) (lf 972865486348402720) (lf 15101075617)) (node (lf 128107668971721) (lf 123152416636982) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288167125515646877738) (lf 134700241305622) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375457) (lf 114360349671432) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548871) (lf 3375473) (lf 104465953177608) (lf 548871)) (node (lf 29140078338083) (lf 136348770959466) (lf 1044925280483147812) (lf 29140078338083)) (node (lf 981897982089117834) (lf 12482953274) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833839) (lf 1130514567479771162) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95118293082253) (lf 10469212171) (lf 6272640659568023879692) (lf 95118293082253)) (node (lf 95119232770189) (lf 918828887084269612) (lf 101166478835754) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 13690912844) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956299993) (lf 1130511270018580522) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 85771907383428) (lf 109960223064118) (lf 101165002440724) (lf 85771907383428)) (node (lf 105016045559979) (lf 1116987273641803820) (lf 1044942872669372484) (lf 105016045559979)) (node (lf 123160269275294) (lf 136354072559706) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293453) (lf 16443375686) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 112155958018059) (lf 6272631660065350516762) (lf 8117414157133615939724)) (node (lf 1613893) (lf 868404) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1130484879725854732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506497) (lf 114359275798536) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3506553) (lf 909834881834975240) (lf 1335443)) (node (lf 6912663591) (lf 85767544537116) (lf 972891879727890468) (lf 6912663591)) (node (lf 130306155323533) (lf 1116998268757917760) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 1130534359092019232) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 94567060373548) (lf 8560054939110678544396) (lf 1187979)) (node (lf 3154468903) (lf 837764095804915756) (lf 999906875724562480) (lf 3154468903)) (node (lf 66526963769431) (lf 123151745466452) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 138001863180336) (lf 1007675) (lf 1007675))) (node (node (lf 14564139169) (lf 136348502523958) (lf 8560289130689348747284) (lf 14564139169)) (node (lf 12684992669) (lf 105558888153140) (lf 1044953874765250648) (lf 12684992669)) (node (lf 141302345441489) (lf 15435907174) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293463) (lf 138004280246376) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 123154631229524) (lf 999900282681540634) (lf 12819112095)) (node (lf 1026930679425286276) (lf 109958276907062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 860263) (lf 1130525561656688652) (lf 860263) (lf 860263)) (node (lf 3293515) (lf 87964151709704) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 105562176487435) (lf 127557308317704) (lf 11074117765)) (node (lf 7046733833) (lf 102265050841116) (lf 1071947978161651750) (lf 7046733833)) (node (lf 14027448523) (lf 112163608428616) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1103500666968145956) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 11543085067) (lf 972854491232124940) (lf 1140957193)) (node (lf 532529) (lf 8412634126500250615852) (lf 114361961480254) (lf 532529)) (node (lf 52232909840411) (lf 126450951569492) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 138004279394352) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 12483387450) (lf 7010510428015306260502) (lf 120407060603027)) (node (lf 864796144299262110) (lf 1026932871938015284) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 137999446966280) (lf 15369789635) (lf 15369789635)) (node (lf 3408169) (lf 101164465094664) (lf 3408169) (lf 3408169))) (node (node (lf 10625756967207516225552) (lf 9329000534) (lf 8560036935707285307424) (lf 10625756967207516225552)) (node (lf 57730333745223) (lf 119852807929910) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 1130488178931875862) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178841) (lf 909817289648668680) (lf 3178841) (lf 3178841)))) (node (node (node (lf 221195) (lf 900805696709787676) (lf 6125012663782550487052) (lf 221195)) (node (lf 837765199746654346) (lf 10469687324) (lf 8191237165519779430438) (lf 837765199746654346)) (node (lf 941365585509941392) (lf 9150611991234194735176) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007269) (lf 1130511269750145062) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 5771788299) (lf 936838892378947604) (lf 14161191059)) (node (lf 34638307680295) (lf 11543429164) (lf 118761215950936) (lf 34638307680295)) (node (lf 14832853197) (lf 1117018059967332438) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 138001460543550) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305586188) (lf 918844284206678088) (lf 882806692101259286) (lf 1279039888305586188)) (node (lf 1153027620231151800) (lf 136347495612468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474425509) (lf 7852310536) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424567) (lf 909808493555515400) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 15033171979) (lf 747687702794911780) (lf 2885984291)) (node (lf 127557846040777) (lf 125351439925302) (lf 127557846040777) (lf 127557846040777)) (node (lf 7315742797) (lf 1103500666028621846) (lf 7315742797) (lf 7315742797)) (node (lf 3514795) (lf 93461709930504) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 13960151048) (lf 1106053)) (node (lf 29140078338053) (lf 16644104312) (lf 114361558663204) (lf 29140078338053)) (node (lf 1495254455082893324) (lf 123157785346106) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16040706222) (lf 1130534358689366042) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552835717) (lf 94567328546860) (lf 747674508655378444) (lf 112711552835717)) (node (lf 130303739076749) (lf 1116987273641361452) (lf 107764488110128) (lf 130303739076749)) (node (lf 52232775721031) (lf 119860458373196) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185305) (lf 1130514568553513002) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256777044239291965446) (lf 9060384822) (lf 855765297758978068) (lf 10256777044239291965446)) (node (lf 105015911211163) (lf 109955995058228) (lf 1044949475913433156) (lf 105015911211163)) (node (lf 193520556818520) (lf 125359358771296) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244303) (lf 134705073340486) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 1008918476045942860) (lf 6272640667264605274138) (lf 2214846491)) (node (lf 55531042054213) (lf 1026922976333217846) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726957799) (lf 1130493675819008012) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195205) (lf 720660604922314760) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1044942872669356040) (lf 1089541)) (node (lf 1035923583015338118) (lf 900805692213346332) (lf 8191327236412815376420) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 9150593972437638709312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007699) (lf 134701180649508) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 94567328825388) (lf 76970511958028) (lf 1695889)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 122052099489840) (lf 7449468967)) (node (lf 66526426865737) (lf 704596) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915397509228) (lf 13959602224) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 118759605059732) (lf 1138742) (lf 8191048005539336503318) (lf 118759605059732)) (node (lf 35738356244527) (lf 12885426228) (lf 35738356244527) (lf 35738356244527)) (node (lf 9445746397716005191840) (lf 16845283376) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244315) (lf 1103509466550960216) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 136348502523988) (lf 936859783502839834) (lf 14966579355)) (node (lf 47834058006599) (lf 1026932871938015286) (lf 47834058006599) (lf 47834058006599)) (node (lf 860261) (lf 1130488178797658132) (lf 860261) (lf 860261)) (node (lf 3440973) (lf 87965628104712) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221798021) (lf 136348770959367) (lf 1071975465952673800) (lf 13221798021)) (node (lf 1400875) (lf 8043681221830785957916) (lf 909828290939273254) (lf 1400875)) (node (lf 16040714443) (lf 1117002666804412488) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 1103512761596231716) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 102263641554996) (lf 675621311187435540) (lf 3288473609)) (node (lf 3959857203) (lf 112161729380396) (lf 114362364133444) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 16643981396) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249018081) (lf 107764488511556) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043492070650799079562) (lf 105562176667712) (lf 7969741119849947774998) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 13690830900) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 134701314785288) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 909804095508938760) (lf 3391789) (lf 3391789))) (node (node (lf 123705863954589) (lf 704523) (lf 114359947100192) (lf 123705863954589)) (node (lf 48933166948361) (lf 7114244150) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930565173323) (lf 1130494776001740822) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391835) (lf 1071946878649925640) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1269899) (lf 85770967351324) (lf 693631313126834188) (lf 1269899)) (node (lf 26941055131685) (lf 1008892085552283676) (lf 999890383050162214) (lf 26941055131685)) (node (lf 1728595) (lf 13422641224) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 134704134406182) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 125351036878859) (lf 828753600833699860) (lf 12013756563)) (node (lf 65425170161703) (lf 119858310889516) (lf 999917876880851032) (lf 65425170161703)) (node (lf 14832738461) (lf 136347495776342) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 1130531062570352702) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 109960491614280) (lf 1044936278686892054) (lf 86322065875085)) (node (lf 1153027620096901280) (lf 1117012562409111604) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 130307497435301) (lf 138002265882632) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 1044916484389896200) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 125353654567012) (lf 8781397866791225835556) (lf 11208532131)) (node (lf 58829979639883) (lf 16643981366) (lf 58829979639883) (lf 58829979639883)) (node (lf 892973) (lf 1130534358420930582) (lf 892973) (lf 892973)) (node (lf 3457381) (lf 909820588183601160) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 130854232637448) (lf 1597573)) (node (lf 94569074278532) (lf 774704901438930972) (lf 1071957877390688292) (lf 94569074278532)) (node (lf 121510062301387) (lf 12483117114) (lf 121510062301387) (lf 121510062301387)) (node (lf 202317522370664) (lf 134700912214048) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7527046280383705464964) (lf 837764097751072812) (lf 8191102043237306908684) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 918828887084285996) (lf 127555697705008) (lf 1062952877763674252)) (node (lf 52232641372183) (lf 1026932872340865100) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812360920) (lf 1130531061228175402) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416376981) (lf 9328836662) (lf 8191237155624174780436) (lf 12416376981)) (node (lf 9224227824150619963546) (lf 119852807667764) (lf 118761215164486) (lf 9224227824150619963546)) (node (lf 123710025212113) (lf 15033253984) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178773) (lf 134706147213382) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 112157300195339) (lf 7453232287984164061210) (lf 2080595991)) (node (lf 125907571876035) (lf 918839882200645686) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071984270166999206) (lf 1130496974353940492) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3260743) (lf 882790193923571720) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 122052099489800) (lf 4630585349)) (node (lf 3288653861) (lf 981870486713974812) (lf 7010528451209908797478) (lf 3288653861)) (node (lf 8707854109071898083468) (lf 1035933474525855808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 1103489671851704356) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 1026915279751708683) (lf 101164465569804) (lf 1302663)) (node (lf 16040452267) (lf 105564659515436) (lf 122059750096944) (lf 16040452267)) (node (lf 136904298930377) (lf 14630469716) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056381) (lf 134704670638128) (lf 2056381) (lf 2056381))) (node (node (lf 50031738724379) (lf 102260353220619) (lf 7231844335302459260950) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 1008916274136809524) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 137998104625160) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 666609712007053320) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 1138772) (lf 6125057710773940551712) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 13690830902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 1130496974890811412) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 999887084514967560) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 85770967089180) (lf 828743704692031500) (lf 319495)) (node (lf 90067113590792198824411146) (lf 918820093004709916) (lf 1044936279760633894) (lf 90067113590792198824411146)) (node (lf 123709085573325) (lf 109958277021768) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 91267719888934) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 109960223064116) (lf 828747003763834900) (lf 14027071633)) (node (lf 3691405331) (lf 1035922479140995116) (lf 111063023042630) (lf 3691405331)) (node (lf 122610245001371) (lf 14630469718) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 12349038662) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 1026926277217255488) (lf 8191120063133374562326) (lf 1286173)) (node (lf 175926222913568) (lf 125351037141044) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 16844718088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 1044912086343319560) (lf 3375413) (lf 3375413))) (node (node (lf 15100813469) (lf 14630838362) (lf 999900283084193824) (lf 15100813469)) (node (lf 12101532535098123517960) (lf 1117012562409111606) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61030076604459) (lf 138001058545686) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 855775192826560520) (lf 3539291) (lf 3539291)))) (node (node (node (lf 24740957921293) (lf 85771235803164) (lf 6272613637970259607564) (lf 24740957921293)) (node (lf 26941055082509) (lf 1026906484061798428) (lf 999913477626380326) (lf 26941055082509)) (node (lf 5704933395) (lf 112157300260940) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 1103509463195516966) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509587) (lf 136348502523956) (lf 7969741118750436147220) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 9150593961442522431532) (lf 114361960546366) (lf 11437512780695877238806)) (node (lf 12913153249393488019486) (lf 1008926170412744794) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211529) (lf 134704134651972) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1026930675263766600) (lf 7969876227838769135638) (lf 88521223348365)) (node (lf 5033746499) (lf 1117015860944044084) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 134704670638088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162431) (lf 738672804676943880) (lf 3162431) (lf 3162431))) (node (node (lf 11476983971) (lf 15301927012) (lf 8560054952304818077732) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 864793390150582330) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 765696606900404250) (lf 15906676941) (lf 15906676941)) (node (lf 3408231) (lf 107756703318024) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 122052099309576) (lf 155653)) (node (lf 8338730055520019054755) (lf 15436144742) (lf 909817289648767012) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 102261695610938) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960551) (lf 1130511268944838682) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017446539126980612) (lf 85771235967004) (lf 828752500785184780) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 136349911810076) (lf 8560289140584953397286) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 1026932871938097228) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 138001058709546) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182981046450943836164) (lf 102263909990454) (lf 81368558469140) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 125355869110316) (lf 114362363199556) (lf 11585104751532957909034)) (node (lf 1008928926708908190) (lf 126458467762266) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 1130531062973005892) (lf 3195149) (lf 3195149))) (node (node (lf 6936696433977169445004) (lf 13422362635) (lf 6272613645666841002010) (lf 6936696433977169445004)) (node (lf 15235326147) (lf 15301640244) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 138004279394312) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 882787994900283400) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3424633) (lf 972881979022753800) (lf 1204363)) (node (lf 125355869642884) (lf 774704904928591900) (lf 972867685371658276) (lf 125355869642884)) (node (lf 121510062301381) (lf 112163071557696) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 1130514567882424352) (lf 958563) (lf 958563))) (node (node (lf 647199) (lf 900814492534374444) (lf 7453250294686092181516) (lf 647199)) (node (lf 3288719399) (lf 7084387488397454164012) (lf 107756837699632) (lf 3288719399)) (node (lf 48934106603593) (lf 1117004865827848268) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056315) (lf 16845832240) (lf 2056315) (lf 2056315))) (node (node (lf 12416458901) (lf 126452897726518) (lf 972891878654148628) (lf 12416458901)) (node (lf 12685107357) (lf 442420) (lf 972891882278027338) (lf 12685107357)) (node (lf 141302345490593) (lf 1117018059967381604) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 118761215451224) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 5772050443) (lf 882806692369694746) (lf 6375858207)) (node (lf 1026932878649893058) (lf 109956800512054) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274597) (lf 137998105100300) (lf 7047274597) (lf 7047274597)) (node (lf 3195211) (lf 738678302235164680) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 9060122635) (lf 1044946171204288520) (lf 4630683653)) (node (lf 7046750217) (lf 10469425180) (lf 114360349753382) (lf 7046750217)) (node (lf 6375989319) (lf 8486421118188385828936) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 134704134389796) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 1116987274648551468) (lf 7453367388276404027404) (lf 1695919)) (node (lf 4362477613) (lf 918828887621337132) (lf 1071975465952673840) (lf 4362477613)) (node (lf 1794139) (lf 1035953265466703956) (lf 1794139) (lf 1794139)) (node (lf 2007277) (lf 127551201411120) (lf 2007277) (lf 2007277))) (node (node (lf 102815008792731) (lf 1116994971498381370) (lf 7969732112650693017622) (lf 102815008792731)) (node (lf 864796144299262110) (lf 13422362676) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181459523) (lf 134700509380616) (lf 7181459523) (lf 7181459523)) (node (lf 3244321) (lf 747674506507681800) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808796176) (lf 123154631229526) (lf 828753601639006240) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 7114227766) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 138002669142036) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359063) (lf 101166075904008) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 864776899422322716) (lf 675616913140924428) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 1026906483659030556) (lf 882796791127900198) (lf 102816082649251)) (node (lf 123709085524113) (lf 1008916274808094792) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 138001058676774) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 5637570571) (lf 6125057704176870785044) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1026915279752052780) (lf 130854232637510) (lf 1387172460461703188)) (node (lf 9224362949183415074970) (lf 15033172054) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 134705745166440) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 12885426183) (lf 972859988790083606) (lf 1279039888305635348)) (node (lf 106115557171361) (lf 119852807929908) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076771388835266596) (lf 138001460477960) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 101165002031112) (lf 3522869) (lf 3522869))) (node (node (lf 8265006124671624773776) (lf 123154631311456) (lf 6272640672762163413028) (lf 8265006124671624773776)) (node (lf 1044953874766045380) (lf 1117015860944044086) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1941613) (lf 137998776188950) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 972868784883023880) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 107764488110088) (lf 286739)) (node (lf 3557138469) (lf 1106026) (lf 1071946878650023972) (lf 3557138469)) (node (lf 1679437) (lf 8486484160886587736122) (lf 1679437) (lf 1679437)) (node (lf 16040902862) (lf 138002669191194) (lf 16040902862) (lf 16040902862))) (node (node (lf 112710479126669) (lf 10470121500) (lf 747674507178983436) (lf 112710479126669)) (node (lf 130303739125925) (lf 981879282806980652) (lf 909828291207708714) (lf 130303739125925)) (node (lf 12544308434414017740820) (lf 8486484170782192386124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775456473) (lf 134701583482922) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237015) (lf 112155286749191) (lf 114361558532116) (lf 1237015)) (node (lf 105016045559963) (lf 11543593004) (lf 936859786321412164) (lf 105016045559963)) (node (lf 122610177917086) (lf 8486529217773582450784) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326221) (lf 16846028870) (lf 3326221) (lf 3326221))) (node (node (lf 8117414155484147122316) (lf 112159514869836) (lf 738675004505620506) (lf 8117414155484147122316)) (node (lf 55531042021443) (lf 16643981364) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 1130485979237498892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 972859988789870600) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3539321) (lf 114362363183112) (lf 1597587)) (node (lf 30239724199971) (lf 1026906483658752028) (lf 999913477492162596) (lf 30239724199971)) (node (lf 121509793800333) (lf 12885606464) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 1103473179177041956) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 94563637493771) (lf 101164465389580) (lf 1187975)) (node (lf 4228243499) (lf 102266124582956) (lf 1044942872669356080) (lf 4228243499)) (node (lf 66526426882121) (lf 125351037157460) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056411) (lf 16442245168) (lf 2056411) (lf 2056411))) (node (node (lf 101165808402580) (lf 136347495350283) (lf 5903651740395191353366) (lf 101165808402580)) (node (lf 864795044787617948) (lf 981890277923356724) (lf 1044957173300133982) (lf 864795044787617948)) (node (lf 123709622460577) (lf 136354877866086) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 134706148016238) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 125353386082388) (lf 8191210137324945391642) (lf 14966595743)) (node (lf 1026932878448541828) (lf 13422362678) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274569) (lf 1130534357749841932) (lf 7047274569) (lf 7047274569)) (node (lf 3342667) (lf 101165807435784) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 112159246352395) (lf 130855843250184) (lf 13221601413)) (node (lf 7046832137) (lf 7379562406379015110684) (lf 855785095410728998) (lf 7046832137)) (node (lf 14966989007) (lf 109956934828104) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 1103503965503078436) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 11543863340) (lf 1044912086343794700) (lf 2214731789)) (node (lf 4362477585) (lf 8486421102795223040044) (lf 999903583229689918) (lf 4362477585)) (node (lf 50033349713947) (lf 15435874388) (lf 50033349713947) (lf 50033349713947)) (node (lf 1941693) (lf 134706147213360) (lf 1941693) (lf 1941693))) (node (node (lf 120409073885339) (lf 900825483422728203) (lf 7231871356900223533078) (lf 120409073885339)) (node (lf 105565935485086) (lf 1035940071326974004) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 134701180551176) (lf 15369789603) (lf 15369789603)) (node (lf 3457321) (lf 855760899175186440) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516209168) (lf 136348502523990) (lf 828755800662294560) (lf 10625756967207516209168)) (node (lf 48933166964745) (lf 123151745466422) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080077512) (lf 1130491477466808342) (lf 136355080077512) (lf 136355080077512)) (node (lf 3227993) (lf 114360215437320) (lf 3227993) (lf 3227993)))) (node (node (node (lf 352267) (lf 918820094950866972) (lf 6272586616372495335436) (lf 352267)) (node (lf 837764100167843978) (lf 981870487788011548) (lf 8560172046994641551398) (lf 837764100167843978)) (node (lf 1008921229322190992) (lf 125357748158536) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 134701315047462) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 119855827861556) (lf 7969732111551181389844) (lf 10403111059)) (node (lf 34638307680279) (lf 8486484153190006341676) (lf 122059750834270) (lf 34638307680279)) (node (lf 14832853149) (lf 15301640278) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 1130514569895690302) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397525) (lf 918844280247222283) (lf 101165136658454) (lf 88521223397525)) (node (lf 9445602264933595545760) (lf 704564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 125909316706469) (lf 16442245128) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 114359141564424) (lf 3522871) (lf 3522871))) (node (node (lf 3422855203) (lf 15033524320) (lf 936839992964333604) (lf 3422855203)) (node (lf 1044953874766045380) (lf 15301640246) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7315742765) (lf 1103503964563554326) (lf 7315742765) (lf 7315742765)) (node (lf 3539297) (lf 101166478606344) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 118759604551688) (lf 1138821)) (node (lf 55528894341157) (lf 16643981323) (lf 972878685588357156) (lf 55528894341157)) (node (lf 12249124496039062568972) (lf 1026922976736215098) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407076245678) (lf 1130493677161185312) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552966797) (lf 94567060127788) (lf 7453232280287582666764) (lf 112711552966797)) (node (lf 846771849111306380) (lf 11543150636) (lf 12348604464) (lf 846771849111306380)) (node (lf 52232775720983) (lf 1008918473831350348) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185273) (lf 138002669322282) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84023517546408279781031942) (lf 9328820278) (lf 882786895523250196) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 112155286749236) (lf 1071971073677705284) (lf 102816351084699)) (node (lf 1585320401457315872) (lf 1035951066711900256) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260687) (lf 138003608223814) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 1026932874287022156) (lf 828753601236353050) (lf 2214846487)) (node (lf 55531042086981) (lf 102261695397942) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 747674511809495052) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 84665616777224) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3391869) (lf 111055641034760) (lf 872488965)) (node (lf 126455045701766) (lf 918820090991263772) (lf 8781695104366632828964) (lf 126455045701766)) (node (lf 8707800064226900869260) (lf 123158187999296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007667) (lf 137999715532836) (lf 1007667) (lf 1007667))) (node (node (lf 1302667) (lf 981879282806915083) (lf 972854491231944716) (lf 1302667)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 127550328717360) (lf 7449600047)) (node (lf 66526963769417) (lf 1008926169741606996) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105595) (lf 16443375664) (lf 2105595) (lf 2105595))) (node (node (lf 118759605141654) (lf 864793392096739386) (lf 6125039690877872898070) (lf 118759605141654)) (node (lf 35738356211759) (lf 918844280247222324) (lf 35738356211759) (lf 35738356211759)) (node (lf 9445746397716005126304) (lf 16443179131) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277083) (lf 1130531064717836382) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 136347495596043) (lf 972891879056801818) (lf 12819095703)) (node (lf 56630151028807) (lf 1035940071326974006) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032805) (lf 1130491477332590612) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 909815090625380360) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 136348502523915) (lf 1044957166320730120) (lf 1105927)) (node (lf 58827831877675) (lf 8486403079600620503068) (lf 114361558679590) (lf 58827831877675)) (node (lf 16040845519) (lf 13422461000) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1130534359360454692) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 102263909990452) (lf 7231799298206673846292) (lf 3288604689)) (node (lf 3557187619) (lf 94563772039212) (lf 972885284000301124) (lf 3557187619)) (node (lf 121510733373595) (lf 1008926169741606998) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 134703329247300) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539944263818) (lf 105558888153099) (lf 8191102048734865047574) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 5772050484) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139264581) (lf 137999849668616) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440941) (lf 114358604627976) (lf 3440941) (lf 3440941))) (node (node (lf 12953329823) (lf 119856096428122) (lf 1044923081459892256) (lf 12953329823)) (node (lf 57729259970569) (lf 136347495612470) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930565173291) (lf 1130496975025029142) (lf 59930565173291) (lf 59930565173291)) (node (lf 3440987) (lf 765703198936973320) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1400971) (lf 85771235786780) (lf 7453178237092054122508) (lf 1400971)) (node (lf 26941055131661) (lf 9150593952646429409308) (lf 1044926379994955814) (lf 26941055131661)) (node (lf 5839167571) (lf 136352864600136) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 138002669289510) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 125353654517812) (lf 7231871355800711905300) (lf 14161240211)) (node (lf 65425170161687) (lf 8412724198492798189612) (lf 1071984267011932264) (lf 65425170161687)) (node (lf 1826911) (lf 868438) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1130534361105285182) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 1008916276754251848) (lf 855766397270605846) (lf 103914386186389)) (node (lf 1597507) (lf 14630469684) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 16443375624) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473723) (lf 1071938082556772360) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1117018060974129252) (lf 765702099828031524) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 7379562422871689527354) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 1130491477735243802) (lf 7315693645) (lf 7315693645)) (node (lf 3506533) (lf 114360618139656) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 882809985133166600) (lf 1138823)) (node (lf 125355869642914) (lf 7084324429206577840156) (lf 882795691616272420) (lf 125355869642914)) (node (lf 130306155323595) (lf 136351925076026) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260479536) (lf 137999447097376) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7527046286980775231620) (lf 837764092583575563) (lf 8560036924712169029644) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 1026915279751790636) (lf 130854232637488) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 9150611993433217990732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360888) (lf 1103512761998884906) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563860629) (lf 119856096297014) (lf 909808493555925012) (lf 14563860629)) (node (lf 9224218816401005428890) (lf 123151745204276) (lf 122059750096966) (lf 9224218816401005428890)) (node (lf 123710025179345) (lf 136354475212896) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195157) (lf 138004682096710) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 112159515033676) (lf 8191102050933888303130) (lf 4228112411)) (node (lf 125907840311491) (lf 1008911876090232886) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108013067185963174) (lf 137998104920076) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3342663) (lf 84667093172232) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 127550328717320) (lf 1409392645)) (node (lf 2617548809) (lf 1008892084880850972) (lf 7453250308979743342630) (lf 2617548809)) (node (lf 1695823) (lf 126456722931776) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 134701180829732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433735) (lf 1035922481355735084) (lf 114361558466572) (lf 1433735)) (node (lf 12819226791) (lf 900814489246040108) (lf 127557308317744) (lf 12819226791)) (node (lf 15101272265) (lf 1026943867054456916) (lf 15101272265) (lf 15101272265)) (node (lf 2105589) (lf 118755510911024) (lf 2105589) (lf 2105589))) (node (node (lf 85231410240267290920763402) (lf 981886982677020730) (lf 8191075027137100775446) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 1026930672914726964) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 134700106678280) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 675616911396012040) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 119855827861590) (lf 738678303040503840) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 5772050486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 134700106907668) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 1044923081459761160) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 85765396856843) (lf 666609715362562060) (lf 581639)) (node (lf 90068884478223274941366282) (lf 112160655638556) (lf 1071957877524906022) (lf 90068884478223274941366282)) (node (lf 123709085573321) (lf 1117002666804428872) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056518695862450) (lf 137999849750566) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 109955995041803) (lf 693635711173345300) (lf 1204243)) (node (lf 12550824099) (lf 94565114216492) (lf 13960151110) (lf 12550824099)) (node (lf 120410684874907) (lf 1026943867054456918) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 138002266783818) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 1026926274868150283) (lf 101165136478230) (lf 18143888236565)) (node (lf 106115691421881) (lf 126450682986548) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930162274341) (lf 16443179016) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391797) (lf 675621309442588680) (lf 3391797) (lf 3391797))) (node (node (lf 106113677893777) (lf 14630469643) (lf 936853186835628064) (lf 106113677893777)) (node (lf 119311039013061) (lf 14630469686) (lf 119311039013061) (lf 119311039013061)) (node (lf 58830516477995) (lf 1130507970141470742) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277151) (lf 882796790993436680) (lf 3277151) (lf 3277151)))) (node (node (node (lf 42333143932933) (lf 1008892084880637963) (lf 7231844329804901122060) (lf 42333143932933)) (node (lf 59926403915789) (lf 125354795368476) (lf 1044949473900167206) (lf 59926403915789)) (node (lf 6107619411) (lf 1117004865827668044) (lf 6107619411) (lf 6107619411)) (node (lf 16645021926) (lf 1130531060959739942) (lf 16645021926) (lf 16645021926))) (node (node (lf 46732801122323) (lf 136347495333899) (lf 8191102047635353419796) (lf 46732801122323)) (node (lf 16711688377) (lf 123156845821996) (lf 972881979022819390) (lf 16711688377)) (node (lf 12913148743045081579550) (lf 123159932829786) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227913) (lf 114362363633732) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 1035937874518523976) (lf 8191237156723686408214) (lf 103914654638221)) (node (lf 5570617411) (lf 15033172020) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041038983332) (lf 138003205521416) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244351) (lf 747680004065902600) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 15301640203) (lf 101166076002340) (lf 12013854883)) (node (lf 120410416455883) (lf 105565599039546) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 1130496975293464602) (lf 15906676909) (lf 15906676909)) (node (lf 3457383) (lf 4698013704) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 127550328537096) (lf 286725)) (node (lf 1351717) (lf 15435874315) (lf 114360215535652) (lf 1351717)) (node (lf 981897982156300426) (lf 12482936890) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449927727) (lf 134700509741082) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136398098442) (lf 1116978477548142603) (lf 7010501415318493364236) (lf 81000834017453136398098442)) (node (lf 11068532859376786243596) (lf 94561624293420) (lf 101166478655530) (lf 11068532859376786243596)) (node (lf 12544308436063486623812) (lf 1035940071327055948) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693419988130267224) (lf 1130507971483648042) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10537312403) (lf 105562176487478) (lf 114359141793812) (lf 10537312403)) (node (lf 11585104751532957909018) (lf 1035922479409578028) (lf 972885277557702724) (lf 11585104751532957909018)) (node (lf 123160269373598) (lf 1117012562409242714) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244301) (lf 1130534361507938372) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 112159246417996) (lf 828750302701420570) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 15435874356) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 134706147213320) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 82468069883912) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3449251) (lf 999903577189629960) (lf 1335435)) (node (lf 3691307043) (lf 94568469331996) (lf 1044925280483328036) (lf 3691307043)) (node (lf 130306155323589) (lf 1116998268757901376) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 138002669240352) (lf 958547) (lf 958547))) (node (node (lf 647215) (lf 900814492802809900) (lf 936842190377009164) (lf 647215)) (node (lf 4228259887) (lf 7379535393577343860780) (lf 114362363183152) (lf 4228259887)) (node (lf 66526426882133) (lf 13691076684) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007723) (lf 138001460478000) (lf 1007723) (lf 1007723))) (node (node (lf 14563942549) (lf 9060565046) (lf 1044949472692207636) (lf 14563942549)) (node (lf 12953559213) (lf 12482723892) (lf 999913480042299466) (lf 12953559213)) (node (lf 123709890961617) (lf 15301689444) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 138003609157726) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 9328836692) (lf 101165405093914) (lf 10805829787)) (node (lf 918844288368394372) (lf 981894675969933366) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274597) (lf 1130514566540247052) (lf 7047274597) (lf 7047274597)) (node (lf 3244363) (lf 747685501624123400) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 9060139019) (lf 118761215164424) (lf 4630814725)) (node (lf 3288637449) (lf 7379535384781250838556) (lf 972868784883105830) (lf 3288637449)) (node (lf 7449731143) (lf 918844282260521032) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 114360216150052) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 1116987273641295883) (lf 936856484028383244) (lf 7600842271574581133446)) (node (lf 401453) (lf 8043699245025388494892) (lf 882809992917844030) (lf 401453)) (node (lf 52232909905995) (lf 1117018059967332436) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007261) (lf 134705744511024) (lf 2007261) (lf 2007261))) (node (node (lf 120407194837147) (lf 12483354682) (lf 747680004737122326) (lf 120407194837147)) (node (lf 105565935583406) (lf 112155823800372) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181459491) (lf 137999044263944) (lf 7181459491) (lf 7181459491)) (node (lf 3277089) (lf 765688905285599240) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652048) (lf 126452897726550) (lf 7231871362397781671968) (lf 10625756950164884652048)) (node (lf 57729259987013) (lf 136347495596086) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093924) (lf 1103503964429336596) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408215) (lf 882795691481792520) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 900805696441352220) (lf 7231799293808627335180) (lf 1138699)) (node (lf 6862972516324592599178) (lf 85769021210652) (lf 936856485773213734) (lf 6862972516324592599178)) (node (lf 1008921229322191048) (lf 9150593976835685220424) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 1130507971215212582) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 9328820276) (lf 738671705970737172) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1035922479141011500) (lf 999910180299456586) (lf 11363716796102272647188)) (node (lf 9224371956382669815962) (lf 1035953265466703958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 134706147819630) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 12886007872) (lf 999881586956959766) (lf 1279039888305635340)) (node (lf 141300197695649) (lf 123151745466420) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678076773038304034852) (lf 134703328296968) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359031) (lf 882786895388639240) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 1117015861950873696) (lf 747687701318516772) (lf 1335331)) (node (lf 118761216090308) (lf 15033172022) (lf 118761216090308) (lf 118761216090308)) (node (lf 893035) (lf 1130514567211335702) (lf 893035) (lf 893035)) (node (lf 3440993) (lf 1044926379994693640) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 12348604424) (lf 548883)) (node (lf 6778363941) (lf 868363) (lf 855785095276511268) (lf 6778363941)) (node (lf 42336231399437) (lf 119859250413626) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902830) (lf 999883787524096026) (lf 16040902830) (lf 16040902830))) (node (node (lf 95118293049477) (lf 94567060111404) (lf 828753600296828940) (lf 95118293049477)) (node (lf 130303739125901) (lf 1008900880973856812) (lf 1044936280029069354) (lf 130303739125901)) (node (lf 12544308436063486509076) (lf 981896876067078220) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905775456441) (lf 138000118366250) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256632915856606773254) (lf 112155286749195) (lf 999900282278887444) (lf 10256632915856606773254)) (node (lf 103916399583387) (lf 136350985551916) (lf 972891881875374148) (lf 103916399583387)) (node (lf 1843297) (lf 1026943867457142880) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 134704670638150) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615890572) (lf 981896878281670732) (lf 7231862351899992031258) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 900822184887795766) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214755541699262988326) (lf 1130488178260787212) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 999881586956746760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3187075) (lf 972885277557686280) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 10469408796) (lf 1044949473765949476) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 119859653066816) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 1130494776941264932) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 94567328809004) (lf 855760899175481356) (lf 1302673)) (node (lf 7449468971) (lf 7379562415175108132908) (lf 13959217200) (lf 7449468971)) (node (lf 53332287332425) (lf 7114244180) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056379) (lf 16844898352) (lf 2056379) (lf 2056379))) (node (node (lf 118757994446996) (lf 136348770959414) (lf 6125012669280108625942) (lf 118757994446996)) (node (lf 1564735) (lf 1026926274868150324) (lf 8560289168072744091736) (lf 1564735)) (node (lf 9445746397716005191888) (lf 16643981418) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162395) (lf 138004682899566) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 126452897726548) (lf 882790194058133530) (lf 10671579287)) (node (lf 1026932878649892996) (lf 981896874993221686) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121032805) (lf 1103464382010146836) (lf 8121032805) (lf 8121032805)) (node (lf 3375437) (lf 855771894291628040) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 9060384779) (lf 999917870841004040) (lf 11074183301)) (node (lf 1333122667527847972) (lf 8486367050803601473564) (lf 882806693175001126) (lf 1333122667527847972)) (node (lf 16040730831) (lf 1008916274136907848) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 1130525563267301412) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 9060139060) (lf 8191264172823892541452) (lf 3288473613)) (node (lf 1466419) (lf 918828889097732140) (lf 107764488126532) (lf 1466419)) (node (lf 12765696389844703002698) (lf 136347495776340) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1810621) (lf 138004682096688) (lf 1810621) (lf 1810621))) (node (node (lf 120409073868947) (lf 105562176651328) (lf 747680006213517334) (lf 120409073868947)) (node (lf 105015844126878) (lf 112157300195380) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007363) (lf 137999715434504) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 882782497342062600) (lf 3195179) (lf 3195179))) (node (node (lf 10805829789) (lf 136347495612427) (lf 882793492458635296) (lf 10805829789)) (node (lf 57729259986953) (lf 125351037157430) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084363) (lf 1130493676490096662) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277145) (lf 972867685371379720) (lf 3277145) (lf 3277145)))) (node (node (node (lf 614411) (lf 918820090991050763) (lf 693631311650439180) (lf 614411)) (node (lf 837765199679471754) (lf 119857237147676) (lf 114360349933606) (lf 837765199679471754)) (node (lf 1008921229322158224) (lf 1035937872572366920) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 137999849930790) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 119856096297012) (lf 8191093040436098662420) (lf 12013723795)) (node (lf 30239992635415) (lf 981879283881033772) (lf 127557308973160) (lf 30239992635415)) (node (lf 15101305037) (lf 126450951569494) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 138002669486142) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 109960223162440) (lf 114361558548502) (lf 88521223397517)) (node (lf 1153027620231151776) (lf 1035947767908483124) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 130307766132933) (lf 16844898312) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 972858889278226440) (lf 3359035) (lf 3359035))) (node (node (lf 6644080675) (lf 1035953267681312868) (lf 7969741127546529169444) (lf 6644080675)) (node (lf 1663051) (lf 15435874358) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 1130525562327777302) (lf 893029) (lf 893029)) (node (lf 3391845) (lf 855777391849848840) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 122058139484168) (lf 1204357)) (node (lf 125905692565667) (lf 16644137080) (lf 999900283352629284) (lf 125905692565667)) (node (lf 1495254455082844172) (lf 125356808634426) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 131407076245678) (lf 1130494776672829472) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 94561624227851) (lf 936839991353720844) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 864785690750533676) (lf 13960151088) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 123158993305676) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956054201) (lf 1103503965905731626) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86871553228934) (lf 9060401206) (lf 936856484565254164) (lf 86871553228934)) (node (lf 9224227824150620029098) (lf 5637586996) (lf 8191327254005001420868) (lf 9224227824150620029098)) (node (lf 193520556818464) (lf 126458870415456) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293455) (lf 134705744511046) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1026932871938015243) (lf 7010510430214329516058) (lf 4228128799)) (node (lf 55531042021381) (lf 12482723894) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365787996386) (lf 747674512212148236) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3211591) (lf 101165404733448) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 13959217160) (lf 1409359877)) (node (lf 126455515504774) (lf 85767544553500) (lf 765703199339659302) (lf 126455515504774)) (node (lf 8707854109071898132620) (lf 8486529200181396406336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 101166076616740) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 981879286095626284) (lf 1044912086343614476) (lf 1433739)) (node (lf 11745452199) (lf 864785693569187884) (lf 114362765885488) (lf 11745452199)) (node (lf 12691792317210438565960) (lf 119853881704532) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056429) (lf 13959651376) (lf 2056429) (lf 2056429))) (node (node (lf 118759605141652) (lf 900822184887795723) (lf 720658406972850198) (lf 118759605141652)) (node (lf 34638576148527) (lf 109956800512052) (lf 34638576148527) (lf 34638576148527)) (node (lf 9445746397715736690848) (lf 138002266234954) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293467) (lf 1130534363252768862) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 1106004) (lf 1044949473094860826) (lf 14966579351)) (node (lf 56630687899719) (lf 112157300195382) (lf 56630687899719) (lf 56630687899719)) (node (lf 991337) (lf 1103473178103300116) (lf 991337) (lf 991337)) (node (lf 3490125) (lf 114359946969096) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 1071984262045827080) (lf 73735)) (node (lf 58827831894059) (lf 900805694495195164) (lf 972878685722574886) (lf 58827831894059)) (node (lf 1071978771065200842) (lf 1008916274136924232) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1859795) (lf 1130496976098770982) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 105562176487476) (lf 675621312663830548) (lf 10805715085)) (node (lf 3959873587) (lf 981879282807242796) (lf 999906881764573252) (lf 3959873587)) (node (lf 122610245066955) (lf 119853881704534) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248821441) (lf 107764488560708) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618171440365453450) (lf 981890280943468608) (lf 8560036930209727168534) (lf 8043618171440365453450)) (node (lf 175926223028256) (lf 119852807913524) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930162520133) (lf 138000118136840) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457325) (lf 972854491231649800) (lf 3457325) (lf 3457325))) (node (node (lf 10805813393) (lf 1117012562409111563) (lf 882806692772347936) (lf 10805813393)) (node (lf 57730333745161) (lf 704566) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076801099) (lf 134700241125398) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 91262686642184) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1663115) (lf 85770967367708) (lf 8191048000041778364428) (lf 1663115)) (node (lf 24741897609229) (lf 123155772080156) (lf 936859784308146214) (lf 24741897609229)) (node (lf 6107603027) (lf 1008918473160163404) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1130522264866586662) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 126452897726516) (lf 747678906701889556) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8486511174787770613804) (lf 882809985267433534) (lf 65424633159703)) (node (lf 53332690034775) (lf 16643981398) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 134703328313412) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 1008916274136809483) (lf 7969849206241004863510) (lf 121506572230805)) (node (lf 4765294659) (lf 1026943867054456884) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 13959651336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 693636807732150280) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 1117018061242564708) (lf 828755800930730020) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 8043645209526441345082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693613) (lf 1130493676758532122) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 12348424200) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 104458302767112) (lf 1204359)) (node (lf 1026915284114751620) (lf 774704903452196892) (lf 7453367401470543560740) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 109964048269376) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522370608) (lf 1130507970812559392) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 253969) (lf 837764098019508268) (lf 828755799320117260) (lf 253969)) (node (lf 1062952877763625100) (lf 1035922479140749356) (lf 104458302767152) (lf 1062952877763625100)) (node (lf 103367511432038939215151126) (lf 125358016593996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 1130534359763107882) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416458903) (lf 123154362794038) (lf 114359141974036) (lf 12416458903)) (node (lf 9224227823600260169882) (lf 125351036895284) (lf 127557308317766) (lf 9224227823600260169882)) (node (lf 123710025179297) (lf 1035953265735155812) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227925) (lf 138002669584458) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 1117004865827602443) (lf 828755800259641370) (lf 6375596059)) (node (lf 125907840344261) (lf 1026926274868150326) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365787996326) (lf 1130507969470382092) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408201) (lf 909811792090447880) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 130849266253832) (lf 2483134469)) (node (lf 7046750245) (lf 1026906483658768412) (lf 8191120071929467584550) (lf 7046750245)) (node (lf 5302214727) (lf 1116998268758081600) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 137999715713060) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 94567060553772) (lf 999900281742016524) (lf 1695879)) (node (lf 16040452263) (lf 8486403088396713525292) (lf 130855843250224) (lf 16040452263)) (node (lf 16711950553) (lf 123152416637012) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 138003205521456) (lf 2105581) (lf 2105581))) (node (node (lf 85232590831888008332066826) (lf 1026922976333217803) (lf 6272631657866327261206) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 1035937872303685684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 137998641561608) (lf 7181475939) (lf 7181475939)) (node (lf 3522845) (lf 693631310173929480) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293663) (lf 119856096297046) (lf 7231862355198526914592) (lf 53330676293663)) (node (lf 98531217821735768226848774) (lf 119852807913526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 137998641790996) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473749) (lf 747687700647411720) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1237127) (lf 85771235524636) (lf 5682272791614206427148) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 85767679016988) (lf 855775193363628070) (lf 90068884532267569981440010)) (node (lf 123709085556937) (lf 13422477384) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 101166210785318) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 109960491499572) (lf 6272613642368306118676) (lf 1543675923)) (node (lf 12550824083) (lf 1116987273641623596) (lf 118759604551750) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 1035951066443415638) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 13960151157) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 1035933476472012864) (lf 882787994900496406) (lf 18143888236557)) (node (lf 106115691389089) (lf 7114227764) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280644) (lf 12349038600) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424565) (lf 720657306387382280) (lf 3424565) (lf 3424565))) (node (node (lf 123705863938193) (lf 14630871130) (lf 7969876233336327274528) (lf 123705863938193)) (node (lf 128107132035269) (lf 1026943867054456886) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261609034) (lf 1103489670912180246) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 91264163037192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217805837) (lf 1008892087766876188) (lf 720652910891106316) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 1035913683316555804) (lf 8191327237512327004198) (lf 11068262641749675245580)) (node (lf 14698569923) (lf 13690896460) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 1103512761730449446) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 136348770959412) (lf 8560036929110215540756) (lf 46732801187861)) (node (lf 16644571321) (lf 8486529189186280128556) (lf 999903577189695550) (lf 16644571321)) (node (lf 123710025195727) (lf 1026940568922259546) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 1130522266879852612) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 1035937874786959432) (lf 114359276191766) (lf 121506840682637)) (node (lf 6644359235) (lf 1035953265466703924) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 134705073340424) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 82466593488904) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 15301959780) (lf 855774093315014692) (lf 15235080355)) (node (lf 120410282221763) (lf 8486403096093294919738) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 137999044444186) (lf 15906480301) (lf 15906480301)) (node (lf 3359083) (lf 111055640854536) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 130849266073608) (lf 548869)) (node (lf 3557072931) (lf 15436177510) (lf 972867685371478052) (lf 3557072931)) (node (lf 981896882577490058) (lf 102261695627322) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 137999044624410) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017453136196747268) (lf 10470088732) (lf 8560027917512914272268) (lf 81000834017453136196747268)) (node (lf 103915460059301) (lf 864785690750517292) (lf 1044928579018031146) (lf 103915460059301)) (node (lf 12544308436063486623764) (lf 112157300277324) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956300009) (lf 1103489672254357546) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10537312389) (lf 105557411676171) (lf 1044916484390125588) (lf 10537312389)) (node (lf 11585104749883086422042) (lf 126455380754476) (lf 999906875724578884) (lf 11585104749883086422042)) (node (lf 1008928926708908190) (lf 14630600794) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260685) (lf 138002265882694) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939732) (lf 112159514853452) (lf 720660607472500762) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 136347495776308) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 138004682096648) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 909809593067159560) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3473785) (lf 107756837699592) (lf 1597579)) (node (lf 3691372583) (lf 85765531271196) (lf 936859784173928484) (lf 3691372583)) (node (lf 114912724033677) (lf 12885590080) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007735) (lf 1130525562998865952) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 918828891312324652) (lf 8191120057635816423436) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8043618180232095678508) (lf 972885277557686320) (lf 7449485359)) (node (lf 53332287348809) (lf 136353133035596) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 134703328297008) (lf 1007707) (lf 1007707))) (node (node (lf 14564139157) (lf 9329000502) (lf 8560262109091584475156) (lf 14564139157)) (node (lf 12953559197) (lf 918839882200645684) (lf 999917878491463768) (lf 12953559197)) (node (lf 123709890896033) (lf 136354743648356) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 134705745363048) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 123154362794068) (lf 114361558581274) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 1035937872303685686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274569) (lf 138002669076492) (lf 7047274569) (lf 7047274569)) (node (lf 3260747) (lf 765699900402040840) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 102263641554955) (lf 122059750096904) (lf 10000375941)) (node (lf 7046832165) (lf 837755298235498524) (lf 1044926379994775590) (lf 7046832165)) (node (lf 7449862223) (lf 9150503904843137646664) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 138002669273124) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 8560172032700990390284) (lf 1187857)) (node (lf 4362477613) (lf 8265060173910305767468) (lf 104465953243198) (lf 4362477613)) (node (lf 52232909905947) (lf 15301640276) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007229) (lf 127551604064304) (lf 2007229) (lf 2007229))) (node (node (lf 102814874558611) (lf 12482723851) (lf 828753600967917590) (lf 102814874558611)) (node (lf 105565935583390) (lf 112155958018100) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504023779) (lf 134700912082952) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 76969035268104) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225564) (lf 126450683002891) (lf 747685503771656224) (lf 10625756967207516225564)) (node (lf 40136939708425) (lf 688182) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 1130534358286712852) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424599) (lf 90164651393032) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106507) (lf 900805692213133323) (lf 6051225687487578062860) (lf 106507)) (node (lf 783720904639398026) (lf 1116978477548617756) (lf 7969876236634862157862) (lf 783720904639398026)) (node (lf 8265082710607389065360) (lf 123158724870216) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 1103489671985922086) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 9060401204) (lf 828752501322055700) (lf 12013707411)) (node (lf 1387172460461588500) (lf 1116987273641639980) (lf 1044946176573243466) (lf 1387172460461588500)) (node (lf 15101305051) (lf 125351439925334) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 1130511271360757822) (lf 3285391) (lf 3285391))) (node (node (lf 1279038238836817932) (lf 12885426187) (lf 1044917583901753366) (lf 1279038238836817932)) (node (lf 869299194305118368) (lf 125351037157428) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108474425541) (lf 138001863180296) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408183) (lf 81368558239752) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 15033491552) (lf 828753601907441700) (lf 2617548835)) (node (lf 127557845983428) (lf 1035953265466703926) (lf 127557845983428) (lf 127557845983428)) (node (lf 7315742821) (lf 138002669158422) (lf 7315742821) (lf 7315742821)) (node (lf 3490145) (lf 1071947978161569800) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 111063023042568) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 1138794) (lf 101166076182564) (lf 6778429477)) (node (lf 1495254455082893380) (lf 1008908578226700346) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 131407076245678) (lf 1130525562596212762) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 94561490010123) (lf 7231871351402665394188) (lf 112710479093893)) (node (lf 103915460010125) (lf 94565113954348) (lf 104465953177648) (lf 103915460010125)) (node (lf 48934106587159) (lf 9150566957436944203852) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775325369) (lf 1103492970789290026) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256777031044682629126) (lf 112159514787894) (lf 1044936278552674324) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 105557411676212) (lf 999913479639646276) (lf 105015911276715)) (node (lf 53332690018337) (lf 9150612004428334268512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 138003205521478) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1008918473160097803) (lf 738675005982015514) (lf 1302559)) (node (lf 55530505183301) (lf 981886979388424246) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643239) (lf 1130491476795719692) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178821) (lf 1044917583901540360) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 999906875724562440) (lf 7158066364012550996100)) (node (lf 95668720124038) (lf 864776894657511452) (lf 1071971071530221604) (lf 95668720124038)) (node (lf 8707854109071898132676) (lf 1008911876761583680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007715) (lf 1130496975964553252) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 94567060389932) (lf 882782497342357516) (lf 1433745)) (node (lf 4228243495) (lf 864785692227010604) (lf 118753161953328) (lf 4228243495)) (node (lf 66526963769429) (lf 136347495612500) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007725) (lf 138002265882672) (lf 1007725) (lf 1007725))) (node (node (lf 972878685320429716) (lf 1105974) (lf 7010456384819777716246) (lf 972878685320429716)) (node (lf 35738356244535) (lf 1035933474257109044) (lf 35738356244535) (lf 35738356244535)) (node (lf 8302034753247350751392) (lf 137999850315814) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195163) (lf 1103503968992739416) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 9329000532) (lf 972862187813519386) (lf 12819095707)) (node (lf 47833655337027) (lf 1008918473160097846) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047258185) (lf 1130485979774369812) (lf 7047258185) (lf 7047258185)) (node (lf 3391821) (lf 882793492458504200) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 9060401163) (lf 1044953867785797640) (lf 13221666949)) (node (lf 1333122667527831560) (lf 105563585773596) (lf 101166210400294) (lf 1333122667527831560)) (node (lf 14966972619) (lf 109958277005384) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 1103509463061299236) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 9328574516) (lf 6124994653782087483412) (lf 2214731785)) (node (lf 3691421747) (lf 9150503889449974857772) (lf 909834889216999492) (lf 3691421747)) (node (lf 12765696389844703002650) (lf 868436) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445858999802391134396) (lf 138001461477438) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 6862900449933387776138) (lf 105558753935371) (lf 936839992024809494) (lf 6862900449933387776138)) (node (lf 1581121) (lf 1117004865827602484) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 91267317153800) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 76970511663112) (lf 3309867) (lf 3309867))) (node (node (lf 106113677910173) (lf 1106006) (lf 87965628235808) (lf 106113677910173)) (node (lf 57730333745221) (lf 126450683002934) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030211084331) (lf 1103473178237517846) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 1044925280483049480) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155211) (lf 918820095219302428) (lf 828747003226963980) (lf 1155211)) (node (lf 1417261) (lf 8412724189696705167388) (lf 972868784883286054) (lf 1417261)) (node (lf 1008921229187940496) (lf 126457259802696) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147479) (lf 1130514568285077542) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 123154631229492) (lf 747678905225494548) (lf 14161207443)) (node (lf 34638307581975) (lf 9150566939844758159404) (lf 130855843856494) (lf 34638307581975)) (node (lf 15101304989) (lf 15435874390) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1130525565012131902) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638235) (lf 109960223178824) (lf 999900282413105174) (lf 103914654638235)) (node (lf 1153027620231119008) (lf 119853881704500) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108474179749) (lf 134703730999304) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 999880487445102600) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 125351439925259) (lf 8560036937906308562980) (lf 2886000675)) (node (lf 58829979623499) (lf 868406) (lf 58829979623499) (lf 58829979623499)) (node (lf 893005) (lf 1130531059885998102) (lf 893005) (lf 893005)) (node (lf 3424613) (lf 93463186325512) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 127555697704968) (lf 1335429)) (node (lf 125905692565637) (lf 774704901304713244) (lf 1044936279626416164) (lf 125905692565637)) (node (lf 114912724082885) (lf 126456320278586) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 1130496975696117792) (lf 7449944113) (lf 7449944113))) (node (node (lf 7526974222789667537028) (lf 94567328563244) (lf 7969741114352389636108) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 900814488306368556) (lf 118759604551728) (lf 1062944631225090188)) (node (lf 52232641470487) (lf 8486529206778466173004) (lf 52232641470487) (lf 52232641470487)) (node (lf 136904835801273) (lf 1130525563669954602) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805764245) (lf 5771804683) (lf 7969876226739257507860) (lf 10805764245)) (node (lf 9224227824150620029082) (lf 5771804724) (lf 8560262135479863541828) (lf 9224227824150620029082)) (node (lf 193520556769312) (lf 1117015860944126048) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326223) (lf 138004279394374) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 112157300195335) (lf 747682205236772890) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 900825483422728246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 1130494775330652172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 855768595756695560) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 118753161953288) (lf 2483101701)) (node (lf 1035923583015338118) (lf 85767678771228) (lf 828755801064947750) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 125357211287616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 1130507971080994852) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 1008900883859898412) (lf 882806691430170636) (lf 1695883)) (node (lf 12819226795) (lf 9150449846254446313516) (lf 118761215164464) (lf 12819226795)) (node (lf 12691900407449987498056) (lf 1117012562409111636) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056413) (lf 16846028848) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 102260219002891) (lf 7010483406417541988374) (lf 1269787)) (node (lf 34638576148511) (lf 109956934729780) (lf 34638576148511) (lf 34638576148511)) (node (lf 9445746396616225063072) (lf 134699569741832) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391773) (lf 1103512766159634536) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 688139) (lf 1071971070859132954) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1117004865827602486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 860233) (lf 1130494775867523092) (lf 860233) (lf 860233)) (node (lf 3375445) (lf 972865486348091400) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 6272559594774731063308) (lf 188423)) (node (lf 58827831861283) (lf 109961632350236) (lf 999900283486847014) (lf 58827831861283)) (node (lf 114912858317001) (lf 1026930672914841672) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 134701314867238) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 105557411659787) (lf 6272586620770541846548) (lf 14026940557)) (node (lf 3691405347) (lf 1026915279752036396) (lf 1044942878038360132) (lf 3691405347)) (node (lf 122610245066907) (lf 1117012562409111638) (lf 122610245066907) (lf 122610245066907)) (node (lf 141303889002688) (lf 16443179078) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043618172539877081226) (lf 981890281211904064) (lf 828755799991205910) (lf 8043618172539877081226)) (node (lf 1441187619047604256) (lf 123151745450036) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 55531981545509) (lf 16442064904) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522861) (lf 999876089398525960) (lf 3522861) (lf 3522861))) (node (node (lf 12953329821) (lf 14630469639) (lf 101165807747104) (lf 12953329821)) (node (lf 12101532535098123534344) (lf 119853881704502) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 61030076801067) (lf 137998776008726) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490139) (lf 101166210138120) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155085) (lf 85767678558219) (lf 8781343810401557757964) (lf 1155085)) (node (lf 59926403964965) (lf 8486529180390187106332) (lf 972891879862108198) (lf 59926403964965)) (node (lf 5704933443) (lf 1035940071327039564) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 1130525563401519142) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 9329000500) (lf 936839991890591764) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1008900881645305900) (lf 7969876249829001691198) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 8486511200076538052698) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178761) (lf 138001863196740) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 1008916277022687304) (lf 8191210135125922136086) (lf 103914386186381)) (node (lf 5033730115) (lf 123152416636980) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 16846028808) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 720658405899026440) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 15301640199) (lf 7010528450110397169700) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 8486367067296275890234) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315497005) (lf 1130494776270176282) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 104457765781512) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 909831583300042760) (lf 1335431)) (node (lf 125355399856260) (lf 8043555121041219354652) (lf 8560172045895129923620) (lf 125355399856260)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522337840) (lf 1130511269347491872) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 385041) (lf 864785695515344940) (lf 7010528436916257636364) (lf 385041)) (node (lf 1433647) (lf 94565113970732) (lf 972881979022753840) (lf 1433647)) (node (lf 1777753) (lf 1035940071595622476) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 16443179056) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942551) (lf 123154631229494) (lf 972858889278636052) (lf 14563942551)) (node (lf 12953559227) (lf 126450682740788) (lf 999917870841004102) (lf 12953559227)) (node (lf 141302345490641) (lf 9150621013826612281444) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277077) (lf 1130525565817438282) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 13690830859) (lf 936842191316533274) (lf 4228112407)) (node (lf 125907571875973) (lf 105560230330422) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 1130511268005314572) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457353) (lf 114359544266760) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 114362765885448) (lf 4630618117)) (node (lf 3288653833) (lf 1035913683047727132) (lf 101166210220070) (lf 3288653833)) (node (lf 6375989323) (lf 12885770304) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1103492970386636836) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 94565113888779) (lf 855760899712466956) (lf 1433759)) (node (lf 16040583343) (lf 900814490588217388) (lf 999917870841004080) (lf 16040583343)) (node (lf 16711885001) (lf 1117015860944044116) (lf 16711885001) (lf 16711885001)) (node (lf 2105565) (lf 134705073340464) (lf 2105565) (lf 2105565))) (node (node (lf 85232590957989897477251082) (lf 1026922978950807610) (lf 738672805482364950) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 109958276907060) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806339) (lf 134700240912392) (lf 6778806339) (lf 6778806339)) (node (lf 3178785) (lf 720652908340805640) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 123154362794070) (lf 8560027928508030550048) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 125351037141046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 1130507970007253012) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490133) (lf 765702099425329160) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 85770967105564) (lf 6124994649384040972300) (lf 1368199)) (node (lf 102816082665643) (lf 1026906483659014172) (lf 7453340380972290916390) (lf 102816082665643)) (node (lf 114912724066449) (lf 119860189937736) (lf 114912724066449) (lf 114912724066449)) (node (lf 991349) (lf 134702523793446) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 112159514787892) (lf 828750302298767380) (lf 1812111379)) (node (lf 102266595197074) (lf 11543412780) (lf 122058139484230) (lf 102266595197074)) (node (lf 9224371956933029675162) (lf 123152416637014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 16443375800) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 1116998269764829248) (lf 82468070096918) (lf 15944730714125)) (node (lf 141300197744825) (lf 136347495596084) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280612) (lf 16845832200) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 747678904554258440) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454621) (lf 1035951068658057312) (lf 8560172043696106668064) (lf 123708011454621)) (node (lf 128107668906181) (lf 1035951066443415606) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261609002) (lf 1130511268676403222) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 909818389160312840) (lf 3342687) (lf 3342687)))) (node (node (node (lf 80999653353768227677749252) (lf 1026906483658555403) (lf 6125057699778824273932) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 126454307012636) (lf 8560262118987189125158) (lf 11068532859376786292772)) (node (lf 14698569875) (lf 981896874993303628) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543863466164312) (lf 1130534359494672422) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801122309) (lf 1105972) (lf 101165002260500) (lf 46732801122309)) (node (lf 1531963) (lf 1026915280154820652) (lf 972891881472720958) (lf 1531963)) (node (lf 123710025195679) (lf 125358956118106) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326217) (lf 1130525565414785092) (lf 3326217) (lf 3326217))) (node (node (lf 103914386137229) (lf 1117002667811340360) (lf 999881586957139990) (lf 103914386137229)) (node (lf 13624713411) (lf 125351439925300) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616163) (lf 138003608223752) (lf 61029942616163) (lf 61029942616163)) (node (lf 3309887) (lf 101165136265224) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 126453166194790) (lf 882795691481890852) (lf 12013887651)) (node (lf 120410416439491) (lf 109963645616186) (lf 120410416439491) (lf 120410416439491)) (node (lf 130307430383788) (lf 138001058578458) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391851) (lf 13959036936) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p35312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14342808e77093239b2a31c4451cd9518602b80a72842044aa2fc0d11aa5516606d80e128b1517635584990a1639daa2dc83f0ed9505e06880cd282e4f9469c5459a7da37daa2bc6ab00ea10146d1841d1e15515606980d11a91514e332945185c24f1c340544f84e23642a26ce6f0b0e3c1aa25c82f0e05512673993e51b2d4d5631d86b126aa2052a23c0d700920252a22c82f0e99510e0ef8370a88306440ae80a7010250fe386882d0e014f9622493e4a87b11042228f068dd31e6c05386e90e2d50ee37194398e22029aa1bc0a707721c44a1ac81d0f2d50ce02c805b1cd94f9603786ab27c9509e35c86b30d5a509aa18c37909320efaa17c6ab0a1550b637a82b7285700a41365429a81a386aa0cc4451d594f7603893dc8dbf1aac2238e9326ca3a5a004d3d300121b7ca1453f38d5a06a41a653f180ea287e22480c48dbf50249f382bb00be1ae435b86ad0d564fcc1a6822f016603040c781b7035e00b40f281f103121024a0c86df1c3637f46cd8e331d023b04757815d099209d450f46df80ae506ca1593f10dbe09c41398d90a7e30a9c7118da51c123c7c069815d088e4fc2a15c6b90d6e06243558d991c5e37ec70b8e911d2e09e40ae84c9143d50660d980b327ce50646e940098576017c9e58008a8531ae435986ad283a06a4a13c37106895096a1080a6a83f507c0535423903a1c92a10c725103a1c42a0fc713271e0432a0dc06900d637eaa0bc0d11aed1c864168720a7e3015c9f840098012505615d83f780be08ba004c6b90d6a0aec0379415052a4f4c3558017005200b49f6941d015a03040c781b70352026404a84090816056400481b3282d002601493ed03ca1ae435a82bb282a0a5403582ad2836015c004941f1bfa3b0475780e1088e13242ec83f727fa04f2399c8070e65507e12282711ae21b7e156806b0d5611042ec8aed04b61d3436f870f014e034c6f984c91c4d00267198df51c26393472080e101a60022a0ec2bb27dd506e35c86b50576505414a86ad069a506601493ed005a1aac06081b7036610246eb8dcd1b9237946f682710bb2132457654179ba6385c7408dfb1d2e3a4406982a700d20384004c44709920022a0ac6ad03f209b2a09c57d077d50469ff873ea81f0aec1a6540d82da4fd2a05c82f0e5d502635c86b50d5a0a6414e8073056e5012a03c29d280b07cc1365403883a3cb2a00c44f0a154ffe41687928f4f1cbc373c82f0e1d002609e872f0e661b7c373870f0f4e029c00483f2a7fb1ccc40387a6a7f71cfc0e253f981a64fde0e193db814e4f6c39f53f58d5a1aac0a9c07102a5371e6e3815d00de36aa9f9c6ad03520d741a453f181c2029c386870f0e221b6c36f86e30e7e1cbc39281c5027a13d408753ef8d5a0d329f6c1af0de94fae390882d0ded4fa63a0882f0e354f9e356822380e6088a9f2c41d08091ffe41a87fea7bb1ab435593dc84470adc134421b8436005c11153e38d5a4f861ae8344a7bf01c49ee53d3a7aa4f4a9eec0eb02ad4f6e416870c9b8f05640ad815d1b8e36ac9ecc04701294f5e2218f1aa7ab1ab405c80bb06994f4e9e982bb1cfe3b3411f8d86a7a7361c766823f048a39fc9e8d3cb1ca54f3e057834ca79b017c15d93cb83e208ba418c23f1d99203630d86ef8dde20323b5c019005a08623b3c8310d611bd635686ab068f01c40ab4345868e02fc1a246f38de61daa375c3050eda1dbc37a86eb0eb2207c3b382e10d0208f417b41fd83f607f432d53a9864e13c49d453c984524542378c6f110514f1e410875b906a1d6a376c8230dda1e1c1a953c58ce60ed424d53c3818614229dec6b10a2a4ef441953c18f061d9641f8764a77f14443dc93bd906a1f8a9ddc1bf06a94e0e171875d8d624e0c3ae46838cbe1a0a40cc8190c754ee639c87bb904a1eea9dbc7b70f9f20fc3e753b583be14da3e1c83f0f854ece356831706320b6c13353b18e724ebe412875ca75b13c404581dd03114eae10082b904cd4ea60ed808b03114e9e19386cea74b0adc13253a3856a099a9d0c51108df208c41287e488cb1194058846ea73f198c251847309094e7600a802b07494e6e0fa81f327294e6618b939500e607cc15b8266a72f4e5c82246a18da21a829cbd049079240d218dc6ad06420c6a9cac6ad06351de64168778a7270c9436753918f324e3e4038726a71b06d408a538b816e02f401753898bda4e1e3308565270b1ac43f79383904a20da9c0c1f503ee196a9bfc45301894df62768434a6f706ac28153798da61a829bbc6790d3d4dd60158108a6e702ac05c81e2a6e3199c350536f8a424db6225846ca6d702fc0f153698d5a30629b3c51f0a321b3a9b1cd71099235fa282c07506fe4d8a280c505018214029b2c1ab0a42112c2835363882e112420053618d620d4c41988350f094d7e2fe86510c864d7627883290d9d4d6e27886cea6b31a9c1f785e9099a4d5e35887cf26ab20fc418535383f209929a8c65f0d02157c9a7c8210fdb20d43f6534d84fe4d2e3588755101e20e29a4c6a707de13429a3c45b08c603129a2c6550c96166c2ca9343857a08ba9a0c65f0b7212cc342533f8cbe19c4341533d8cbe1a0c31682e0a67717c499cc2c70c414cde35482d5065e0c0a99ac1f9056a08da999c6a709ea11ec26653318bde103a997c2c70be209fa33fc65f0cfd) (ReplayFast.packedGroup 6 0x52cc74b81370dd6030405f80b901661aac124822f1e6600b4a7184091e6a176478f47938c0e02fc05986ad0f2638f4a7ace5529e709b40f994ef9c5a091472d4e3d8c0e51e40d78e65297204dc375818f018202fc02a806b0556029c388881d0f2e38f473785d90c2239faa76c033006a365ca438db6a827015401c83d300c538f630394791bde030405980550d561024736837306fe12641db83c71cd11e4e06080bf0f2636fe223861127ad1e4ea598def035e38f43c987970f3220b440e88070e021c44393941329da3a146df82ad1de60924a718ef0a9db504c71e8797103a1c44a5981a5031e0154a778e17019e0924a768e9900da538c05394f185663a72a77ce3d0f2e207438881370dd606940c780c1017e015403582ab014e033ca7694a18bb25282a09ce3d0f2e207438881a5035e063c02a93d11c5e38dc709806b0556033c0534e2fa9664f447174e3d9c7a53b211bc0c1017e02e405986ab1dd61024774802d06e61264a098236a9db52cc6f781a5035e063c06080bf017202cc02a86ab0d5a08bc014802d02aa10240ac8e231dd63a44067806b0556029c386882d0e7e070c783832f29d712646044e3da96637bc09b86eb017e02e402a8e3d0bb208d42be94311d194f4605f80b9279538f671e8dee9e2f02fc05c93d09c7b02fc05c8055045e08d40f8857d28623c6ca718e3d04923c5a6f7c607026e1bac0d281b1035e4f740c780551ba2372c6ed8ded2966033ca688dd300d60aac0538711103a1e5ca748de50bb237c4a718def0496375aa74c0c1017e02e405980550d5610246f1802d06e60dfc11b8ddf0afa539e1e383b8a9cb15f411854e3818202fc2c986148c0f4f7430394e1847e375a303c1a50c0e535606794551c35181ea6a81370dd606940d8818f018202fc02a823f04763b0470d8e330c0e201ca6d94dca9bf111c9eb54dd8d562f6aa6dc7450e4e063c05980550d561ab4086811101b613d40aa81590389533e0c780b300aa1aac356810d0386036ca6754d985de535e11f8ea4a9ab06bc9ee94d3847e5332a68c4431bc5533e0ac81549b7f06bc0d88eef031e0154a678dbf01ba043c24c8ee8a99f06bc0d28e1d019e06c4777818f018202cc02a86ab0d5a521c0728d9d02aa019c0ac80a7087e110ca2f8eeaa99b3a941778dd68c0f0aa40f7806b0e261d1c053822d0afa181c30a93d71e69532ea118730a80b52445fc46e7801e029c37386dc8e9f1f743a74e338d5a38cc740807328095316a628e10a993102472054c7818611b2a62c3011d39530e2048eaea98307cc14c479b8f021e6aa1fd43f014d52fe0248289297b07cc10c54bb8e1e029a3d3c301014e1e9c09d54b9819e032470a948b1b2d52de06f80dd1bee4f746e854b59d020c0475254b380e64da2a38c04d28e152c602a80c900fe018ca57c6e30e0952b6070810ca9570c0412c54a988f613d426754a789ea3442a52c06b04b1528e37a80e503190b0e1618358a6d31ab49b454a18c2238a23b7c8350edd527e02a80cf0326070c08694230e851c263a787dd0e1152760eb8186a937078429b536983f20ad41364ecf878e380a6ffc50d0a0136e63408db18d62208441a88329b131d7c3a5c80f0e951bae375949129260cb435c86b317de0db46ff86eb14161ae435a8ecf1b624f740d286f5281a36bc0148d8905de36dc11782b51b7a36e414c827316153b3e37594912926075c5408b891d4703f46674dff8dd65244a49832d0d721acc1b4812306d937d63088df08de31bc43df446f88de144a3e8c2451be91bae9b486eb17dd1e0e36d8e5a8edb20d43e846eb85aa1a8c3b68d2d0cbe19c43758b888edb0b545c486650f0630fc35186ad060a1db441f875905f63b3c6ff81af069a0aec5c48e631d4608e417047838d46526c16a8782a9371a8c59082d10f070c143b6883f0f06526616483529047209441147158e2a029aa4bce0127ba376a3dcc8350f71525633282d105c552461a7949126d1524e3568bf929232fbc1978c3ea91f0b44170548d80e21ab41358269005202fc37a548b834a50329eec1ad27b9521e03886ab0d5a521aa44c0710d561ab401980351b3a36fca43c0e502e20552a42c2bf29071134308471b8e3620bc37c54818cbe0b44182876d107e207c340547f9bf61764704547d88ea4d52a27d47d0012513c731823f1abd51f635682bf28fa0d329b1d3631a8951f6a2781a9284d51ee22680c4a8f3110c7365477835e0d32a3ac2451c5951ce15f8610a8db03949f6544fa89e51b436d547183e208629ecc0ad01664f62a37c6ad05f60d12a36c2bf0d5a51ae1a682bf01821842a34c43b0c21514612d80a70dce1d32a27c6ad155608e41208aa1068a0b5417d8b0d1526197c3389450a7c74f8ca278d98a8cf0304061834ca8cb06dc285545f8d561014a2b840b00660202a2cc10d1ba550b606880cd1a714fde11c823f1a994f8e13c82731c5d4f8611c8e128df71d0c371c81d0df51b6e9e982a700121ab4a31945f0dc61b6c0d993dd27c637dc1a28e15069e064408c8d531b6e01540ad93f68db70024371945f0d56374436d81930342385473b93651ce51b8e356806500d201ac6fb8e55035e50b236dc0091ba2015c9e99463054e1ab4053870d0e221b6c371873f0e4a51649f08e14a8b3516402b86ad0d56043c1a2834f0392)) (q (ReplayFast.packedGroup 6 0x4fc00184c91e421014205944104bb36ac9f28f2c80c3205c00081b31b6e181c0308e771dde383c1748e97060209742228f1284bb0ba474b81ef0c0e383c034818f018202cc02a86ab014e1c3c388882f103a1d343cb825d0bb23c7c2048f1306e60dfc2c394e71dfd0ba605f80b30d5a09b40f9823b1c99018640b8001034e06cc0c780550d721aac359844706da01846c88069014e1c4440e879705d2376470a8e651cde368c72d4dd9817e08fc11d8e329b470d442648c2c9b23181c3c940618c0e01843c9c7931bed0bc611d8d9085d3030405f80b300aa1aac3568409005a0dcc1bf826d1d1239546df8e8c80c3111c40b818f00aa01a40538713100e1df4388881d0f2e1c3441687010002069c0d980c101661aac327864705d21014204859f08160dcc178837f27ca37646cf80611b460574a2f4d9f80d239a46cb803902ba0202030c06900aa161c1dc8061078e51046cf4dd980aa38547108e1f1b7f161ca7342f18002069c7128db70002069c35986b70a6602cc06081b3088e063c02a8069014e1c4c403877d05d21c3441687010d5a3bb4180833b182e30440df945f0b0e39ca174c18f0d560ba46d78eea85d31aac35186ad0602303419e8c190992131c2eb85cf1cde34d417882e926a9205e00081a729a9000600080bf01661ab46e888171ba609b40f9823b1b99205e00080c1017e37d40008dd1055236dc6f694d10c0e372435588171bca36be26485d91a0d205e40b86071b9201a40c780c10166015435584091bc60dcc1bf85871bbe00e41e383b90f2a1e5c417881d0dba1c4400780a701be033c6d78dcb024637626dbc001036a53846e84817817e02cc35681e503de09b46e94225888a38820dcc1ab036e3872000c1b9044a000405f823f1d4a4fcc70d477b906a205c31d41b9844a00040dc877b1b1f08fc760477b835608fc70d47319c1e06ac6f941b985de06e43038bd50932381a0dcc32d0216181c27981b929ba1cc409c8a4303a22f9427a8bd48e631ab45ca42258002181c06080bf01661aac3568df71c2a4fcc0d58e651cee089436d84c91cde1024736802d093209b472a830118111b6e35586ad29ba0cbc606422d8d5630b2112c0011c2a02fc9f98e650c0e37dc35682251caa0c040e98bfa844b02fc05986ad29e500063bd8731000206ec06080bf1cb6509c30886da800306dc0678607031e030405980550d5608b46c787430e8a207440386e10e4a1c4c000823f044e08946fe8ec100d20384053800f087e0dcca614001819e063c06080550002000c019810f047e089c76080a7093210fca2b8eae9b1f063c06781c303921acc35683450d7206ec1b881b70c0e08fc6fe8ec102b6143c6de81271d791dee3bd8dbf04591dee6df81bb0216181c0dc8731031e01546fb8e6501c252b46c7949f0e4a365c0ac815b103a36dc3bd93d91bde39541558e2786020ce26dfc1bb0216181c0dc873129b237dc7328d8f1b2e36fc0ac815b1b6e4f646f786071bee399472a83010d721acc356836d17f537fe06080bf0c2137be14494ee9b7f181c6fb80cf031e02fc05986ad0e8e0c04a7a4d8f8c0e37dc0348731019e063c05f80b30d5a05740e187470e8a0c044038e550e0e09a4137803300fd1d1e07080691b1e04ea398c10b0d5a0d3c3a3834529a61cc26c7c6ab0e5e20bc3a08dff03891cc61a786ad0e8e0d1406781bb0c0e063c02a86b90d6e37dc732806901c20cbc7318d8f02b2061c09d81270e621cbc6028e75103a20bc3928741021e12840e24d8f8c0e37dc0dd80ad01661adc35986ad1492056c0ae81bf1b6e365c6088047024e025c73a8537084e117473483d117fd1d1e0678607031e01541168df700d252b439388070e261d1c05382c11cb51d1ea3c8e77036e389c732422d8c0e08fc6fe818f047e033c02a8069295a1c9c40387130e8e08ec0c780c1017e38cc0f782a9014e08b4a0c857d0c2a3b323c9c23f1bf9181e0c780c1017e02cc35586ad035e06c40d286071bde1e4c6c78e651cee385471e8e55291a09b41378029005a055420481591cde01b46df8e2786a2396a6dfd4ed2972070ca4f8745296e201c6db8707290e01fc6cb4d8f818202fca598e271e6636fc6c74f3380d6019c0368d991d224f947494d8fa96606940d7818f00aa363c7428e17019e522479980a6a91352cc06080bf0566184474e4f339bde0694a598e17019e06bc74287930e1a1c44416881d0e7e1c94a6783511d01363e79987931bde06bc0c780551b1e000ca44810d055650926c7cf331c4e1e4c6f781af031e030405f80b90166015435586ad1b1e0554014802b01b610240868727100e1c4c3cc80a7055608c4775857d28623ba2799c0c92941363e0d294d5035e36cc0ac8e270f2604dc375818f00aa029c3898d8f100e3ccc3be827304a60cf47524db385560a847524d8f8f2637bc0d2818f00aa1aac3888713103a201c392810d01ba363ca6d8bda9b1f363ca438db2a94304dc37581a5018202fc0678e251b1e4f94a508e229e67032471387931bde06bc0c7805500fe1c14381881d105e1c943878111014e12641558ee89c4f52cc3c98def034a06c40d7818f00aa3bbc7138e97019e01ac1558f33014e1c34388882d103a1cfc39294cf06a23b02799c1b1018202fc78984450c223cd23c9c7930362181c73b93d11c9a) (q (ReplayFast.packedGroup 6 0x67403480550d564f5c263805f29663a340dc80a70e8e14142248e89031e102211ac05f04694f5e03a80010d5a031c06880c91c3e09b400f8d35818a112475b44c79b1a0cb417486470d56044c327859f00ea537c0ce806900aa1ab4053870d105a1c0426385cf04d209b401681f3080e34d476dc1391c2730643018c169bdf00cc0414d35881609bc02a80a70e1a20b438086470c9e167c04282f101261b7e540860314fd0bc61788d968b9f3634a6f8069033a0cb41748055014e1c3441687010c8e1aac089864f0b3e01d43568e8d1caa161c60b81391d26387c22480330fa20202263c07500d21aac3568e9d04d209b4137802d03e6101c729840b280600dc0418daa8227132408993d709921b7c7488113053e36347908d35098e537c0ce806900aa1a8c35683011832173c2eb8eaf01a2029c38988070efa0cf419d83511c463b6c175811d1bdd1b7e08984c91d5e02d49b48e24822736342648f2102263a4415694df033a01a402a86df014e034475746df9b1a13240898e9100021ab47098713100e1df47838f21055a0674180833b0dbe3abc1a88e23023a3b6a089c4c902254f5e77582bb1c6d044e35681129b1b3634a13948327ad509e15e93f39d824f6611f8e76a7af36347924ecf80024fba6c6cecf1b1a0af414f80c3016a13240ce80690d563bfc20293e5082e10241b993910c1615f472093d180aa110ca1d8e68a72303440648d9a9cd301543cb83b9078e39a411f8ea89e2f3a04782c23f1ca93bfe15e8e369d9f363415e8ebd9ce6393611f8eb69c8339b471ec23f1d5938de7578e25847e39ba709c34d1dd53636a418d8d09923c72089c07326d2044a6d7c271289d363622886109b171ab403982b904da00b43558451081118fe226860785721842089c26d1cde07cc11d8e40800302fc0608607022603240008d8d1c164f94308863e8003362c06081130192515c7838d8b1c2602fc06080010c223c6ca598e8d03523ba418086ad0bb2074ca024d918a5611b26c5ce13035606a40d3811301920004a5986ab0d5a37fc6c58d911be636ba6edcf35093237c26d7c6ab1dde376c7798eed1b3a12649f28daf19a936463558d909b17384c0d581a70352044c06480d1000252cc70f8d8b1b6e0c0471286df09923b02712ce251c5f36a49f28f249c4b1ab4a7546df8dbe3c7a6dbceef1dda36742648db69b1737bc6c593e51bcd387e74b8d991d2613249f28e909c2753540894ddf9bbe38826facee90d561ab46f9c30118191c5e38b80a6844b0c0435682249bdf37b42648de49bbf057478d844128ae3c1a6d1c1b91b4536be2ec8eea9b473a141568ef29b23374c74b849919b1291635586ad181a0c046e98e97093213ea3e8c40b08091d1ea598e928e63038c08446df8d561ab46068c09099212646f2463f800252cc30383bd8dd651fc70842378bb20fe20dcc2ab29e1063e388881d0f2e0dcc0168055078e53941dc41138002181c0c780c1017e01540898dfd03723a940d981b70012375c760861529c603842be8ec91d5a0f342218499021e4e441de422f82ba29120dcc11303723ab2112c5d9183106e630381131bfa0004a598e810602063c06080bf017202cc35c86b50372386c1128ec1036a375c3a3815902b605746de8d9b27a20a549ec4225a9663a0418086ab0d5a30342648eaf081200b411741b98d5a069c0d58dd729d63b02089c0c1017e18446c88607000252cca0d80550d56002440b81b91b2208dc112811285e70c045fd41138c0e0004a59941b0012205c0c78055014e1c4c403877d02260cec17982451c5d0bce303800106024f443e842378002091478b4113800252cc00488171b22181ca0d818f018202cc02a86ab046e044c7088e29298a069c0d58df11e6a03849eb80a70e1e1c44417881d0e5e1e5c0a084c91e42102478d837306fe12641db83c71e09044e02a86070002364400494b3102e08dca0d818f018202cc35594910226173c2ec85d7044a029c388881d0f2e0bcc6f987311c12069c2048dc91c0e0dcc1bf84991d9e0eda112c225088e368a179c3010d5a1aac6068d910c0e0004a59941b031e015435180a70e221c4c40e88070f2e1df419e863f0dbe069c17982eb08f6302236fd4b30d721ad435693d11c260a541388aaa85e70004a748de485d70bcc17593548c7f0304059863f0d56193c35a86ad0cc234d460a93d1080a10241cd85788227506c0c786ad1c2e37ec36f81a70356029c6e98e970e22038440e87251d1a1264089832f1811368e22281ab1e2508dea59941b0d5606e60dc8e1d1c023bcc7428eef034e376c6d7818f00c2029c388881d0f2e08da6c8c2c90002030405f861100121acc35c81bb06da0b14a5986070d6a1ab46c88ddf1c223a746d1829503e2000405f80b9045d377e00080c1017e02e405986ab048a08bc7179493005a07c42ec94c89b2300041228d909bb350f478d843d1e41371e38680a69b6f4f947754da386a20c045514d91a7a238da40bcdb3054a3a12000c0c1017e1844000406188863ba2000c00103660184174c2e905620acc73242e99cfe0abc7794061902e00040d381b31b6e02fc05986ad00c239fc7148ef31e6a0ba474e826d03e608ec72942e98c0e3844034818f00aa4f5c053870f105e1d3439780c1015a02cc355830103de09641378dc70276) (ReplayFast.packedGroup 6 0x291209fcc0b00d2015430084fb2966205c053870f105e1d3439782bd0c7e04fc776844d0c2a164c1258ef0827f0af408980690d561ab4180893b028204fc00580df02b20964137827304e2520c6e18da71c8e367c02680b1012918fe15e94b31d26113430a859304963a6227dce410c0213ec77b81131cf513ee089863f1b36191c327859f181601a402a82e9014e1c4c40387db0c021aac7168e7f1caa1f446c684fb1ced1f4606187d09c5b08fc3004d9b8c8e193c2cf86ab1ce63934796463f8c7e302e0cd81911c3a39d231fc63f181636cc300811300d2015435586ad014e1c3c417872f0e9a08fc73283011276050409f800b02b20964137827304e2365ca238e2c8c7f1804605863f1e09340620584689817366c300c1131d6e3bcc3008aeb9d5a002472d8ecd0d721aac32786470d6a1ab42c3859f1a02302c11d8e2f04a217641298eaf15d64f9414c4e2f9d020adc71946019de60cb475b8601089a38ba779cead181a044c77e94b31de5303675b844d02261aac356860718192e3e18082ef171d20c611f88309dfb191c327859f0d56396c7268ecc9def0c0411f8e649de71aac3568c0da96a3032773cec10932375a76dc23f1cfd3aa66ef8f12846f0de411b4e7b8d561ab46064e75833606747774ddf8d5610ec0008507022604dc35c86b71bb23c2c03a840527ca14149b2851b08ba062477b8ddf1e1e0f4452844fb89f6340c24883b50b0239d462f83e11cf53a963ca8e89905e1e8a734c075080939362c38d029c5f51cc2634225814e5084087411382261aac00082250a1538763558eed26ca387270fc6ab1c2701d42044dbfa7aa0312112c2250226114c2258eed1d6e00246cdc23f1ce52a962ec8b92845f01d4355844f08120dfc0008507080a0c04128832d0d721acc35a86ad1d7a4f949b2851b08ba0a641b6822f1b1e2a941638bf29b1f0f2c1e38efc845f1ae435b813703121ab47548d9b1c360f1c11742258d56044c000940104492fe61a88bf88dbf10f46ec8f1d1dfe520a12ec19b00d20972112c11300021aac28586df1b1e0894089844b1e3936de2298d9f857a18426c7c11300021aac2858a4b8896114c796474780ea1aac227840906fe00042838405065a04dc35c86b70d663a3474483c71d264f949b2845d1b32062470b836d02ba3a041a88a4a8dbf044c3a394b30dbd3636000942e8e8f044c36f80010d561d1c72d87d11a6b030c28547d180e61ab413681f328e91d1e00086ab0a16112c72646df80021aac749844b0a15173e21e8e910c7e3c7219dc2a5055e396a12ec0e105de5182089cd8d0226097419d86df1dde363c2e746df8e8e01a40cd86de8e8f032471746df9e6a0ab43558f13088a01d402a80a70e1a20b43808ec11e4a4f9422482f11b510cee089825d1d2e01d49b493f284bb36340898f1f04ba3bbc19d85cf801239da19dc1131b1d09766c681131e6a0974a5982251d2d097608993f2831f19dc9aa41139b1a044c0c7825d0676173c06480091b6d173e0c78d8d0226097419d84c7055a01d4a6f819d00d2015435580a70e1a20b438080091d4a3bb42e78db685e309cc178433b833a01a4180874700ea1aac3e880c308120dfc1b9802d05560944a6f80550d721ad435680a70e221c4c40e88070f2e1df419d86df27ca0a645558d9f1a6a0b1c7564d9f80be15f41194d3580aa0ee416383c71d511f4602f807500021f4406380d11a691f46155805f04a21aac03a94df0002015435c86b50d5a029c38988070efa0cec36f93e50a0a112414c8405018a2aac22f82c71d522ffc1e38eac8dbf0b2475b45cf84e61124178c7d11bdd097608987471b1a044c0c785cf04ba131c03a86ab018610241bf8373053e537c0ce806900aa029c388881d0f2e0bc472093d10b0e20c2178cd8d098e01547748e651b7e3b9a12ec0c3053e191c327859f29be067403480550d5a0c0417880a70192515c12e8c170b0e5122178c29f0c8e193c2cf819d0d5a384c38988070efa191c327859f05e239fa2e7c1130e8e063c6c685cf098e0ab4355811300ea537c0ce806900020154053870d0e2220b440e87011c821b7c9f2850508921014204840b00420dcc0628e6901b2161c6cf8e1490631e0c73146df80021ab41a68eec8b9f363432381130c9e167c0c7819d00d21ab41808e130b9e032412e45cf9cfe0aac323864f0b3e537c02a80a70e26201c3be82f18d5a305c114833c831f0004356818f05e252cca078e8485e3063c78b82f1056e535c73242f19e2e36340c784c702264f5c17882a70562396a178c6ab00ea1ab4136802d080e102c204844903e609a413786470c9e167ca6f819d00d20154053870d105a1c046f782f1083e1b7a263d3d31de5063e08980751b1a537c0ce806900aa1ae435586b5031e030c14f84050812102c016801906e60dfc26394b31d1a3a247408039078e034470f80a700ee1c3414c882d0e021e3c041839727c6154410e44c7822601d4355818f01861024016829f0d5a131c13585cf0e8f03449c893e51d6d173e1378d8d0c8e1aac089864f0b3e01d4204837f080a537c0ce86ad0b9e1b7c9f28e1300d20154053870d105a1c0403a86ab080a102c09c80851b2e08fc6cd46df8d6e1ad4356843901263b6c36f45cf906239fa263cd8d1d3a173c0648e1e831f044c03a8d8d29be)))) (q (q (ReplayFast.packedGroup 6 0x1acc1b4822c8db700043558d531a824d8c1778bda8c0312ec29b45cf8002358a27dc00105de3502263c301154910260008d86877b180c5f742f18896031212cc029003e045211bd43f010506e600086ab0d5a354c6a08d6326c62e3a0abc0011aed05060008d5482270c049b18e7a80c3201c38f400182260184000941c80c3018403a80010d561ab43a6815700561024061814080c3044c00086ad281e0184375811302820adc15f87a327a63c5c2ec8e2482831ab4000834d0227018400080550d561ab40898e01292e01c49ee8157102e00a401580db03723bac2048ee9018610ec2288449089e05041368da31dde01ac0d084fb014d06e603081131c021aac35680710002055c00e80290dd606e473294b31d0a17649a184c68373535c089c06100021aac0dc823729661f4412c81130d5601d403080010d5a0bc47038157005610242248f0a85e31aac03a800100aa1ab41de82f102ae205c01580db081210ec224844f09f63ccc05344fb80aa1c4440e87251bce13ec79242f180c2000402a86ab1bfa3724a0d8e1101a211140538711103a1e5c1788e1f06e60dfc70183c7076e12642858e0e877b018402a93dd1bfa506c70880d1088a029c386882d0dee0bc470f837f1c0600e41e3806285e301842248e0a84b311446cf4113a802044a11bce4103721aac03a80010d5a1d349ee815700561024224844f1bce39cc79282ef09322f520dcc1b91e0e1c9c11b81b900c21baca598f1b0bb23a3211bc1b90e9a4f7411b819f1bc508de0dc82371c4a3ab211bc72705d21d3403893dd102e1aac356800102ae00a406d82f1077a09442e78237088209622e7d48d04de01b435586ad00e200040ab80db27ea056440b93dd00aa029c3868711105a207438087250b9e08fca76807f1b2e0a24a3a45cf80aa375c3008e5a877b1b7c6c685ce83731c9c03086eb0f2652cc1de93dd102e1b6c0dc88130d5600043a3850a90630d440e14813877a1aac35680710002055c06d93dd1bb201843758055102601b40538711103a1c9431f88310bb2376c087483180aa13ec74b463f8c7e37c2409c0551d22379478f806b093208923d1ceaf1d021764766479380c21e4c089874710611e4e39382e90e9a1aac35680710002055c06d802927ba205c178850b0e4e0ba43a6807127ba205c35586ad0002055c01480db05e2376402a87a3014e1c4440e872510261c9c174874d27ba1aac35680710002055c06d88171bb208fc3c947a38c8e193c2cf806d1e42379478f944d0932271a3c9ceaf299a375c773806d28c10bc635680c304da0bc2393c7271b3e1e4c7368e3d0f271c9c6cf87270f2620c440b861105721e8c71b483180c20004355850b0225205e00080cf01a250a49c847a386f210f4036833b0d561ab4038800102ae036c9ee8055014e1c3c388882f103a1b743928f170f46204e6e8945d021d1e8e35586ad00e200040ab80e501b601540f7800f006a08fc6de47938e4e367c3a6c0610f251c9e35680c3016e1aac000872702ae00a422680bd0e9a08c42c987a28fa336cc40b8e808f473ca41258eb68e9b113475e472780c2113470546df8d561ab4038800102ae036c9ee80610dd6015403684410bb239546e982ef021a1c9c4038713014e033c0648e17281a36622e7c06102261aac35680710002055c06d93dd00aa3a7479a86df00d6537c39388070e26029c06780c90b9d0ef603083bc8e8f030c05b80610dd6000435586ad0896292c2278e0b1e3a055c2ec802904da3a4a397c2ef283d0bc621d80610dd60154178806b014e1c4440e87250dbe176473786011bc91b7e02a8df10c0239fa178c43b018602dc02a82f11caa374c03682ef014e5084a2c46db833e37c46f2863f8bb2374a300c2ef0219173e714940d1b5513ee24c810e880b4ffc37b414180c2000435586ad1c023a14038814085e3018400086ab0d5a38247488141a856055a089c19f034637b49ee8e0e80c300040898061018e03440a093911d6e01bc57582bf089a36fa0a0c06101a23bca09fc8130f1a1e2c1ac4061827e01840a093d3001208dc11f94628283018409f843b28e5018608986ab0d5a05046f98060845f0d445fa4061827e0184a6f84c71dde11146ef4061827e018415e946880c304fc21d80010d5608bc030850b1ddd08be11782f1181a050408986b90d561acc3568301080a4d941b68bf506a23882202c40527b23032202c13f181a08fca3c422f85e230340a0813f0876044c09b80010d721adc355843d088608bc7778eeb0a0e38749b2807527ca1414202851b08ba06246ce8d8f02ba2942117c13f088610f4089830109f608bc36f44fb84a21ae435586b50d5a3c7c9f282991b5209cc55342f182823bb4785813f0876367c21e84431e3a08bc792422d8db608b20a0c13f0282537c11b8259088a3aa212cce9d00e64da476d4237a8323b320a0c13f02823a1474684430b9e1d1c74b41418876181a09fc601027e05040048830828304fc15f8ece827f044c0a08df5028204fc605806900aa180427d94b3102e029c387882f0f461c34416870102261aac12c8eed098e08dc775807527ca11241788d9c84b3050435686ab022637ca0a0c4fb29663a0c74684fb29663a4c7428c0b00d201543008817014e1c4c40387db02261ae435586b30db608b41b69365023a) (ReplayFast.packedGroup 6 0xeda1dfc05b077d043e02b810e8223015c088410d80ae04321f9c06d07e502060338080810b019c04242e58cca0b92171c66505c50b9e33282e68913198c244448d8cc61232245c6630915121e331848685c3199417043f980da0fe2340c65f0d010c0e354830289a31a9c26844cf8d4e133a183c6a9060d0c1635483048d0b197c34244858cc612122b2c6610ac91576330855c8abf19842af4803904a20623e3c8250f8d1da641287688fdf20943f747e9906a20ca3d7c8350f5d1d4641a87508e6f20d439b46e1903a1b823e5c81d0f951c7640e871c8f4320b46e346d9905a1b623c6c82d0f411e2e3c6878a8eef1e343bb47638f1a1d8a3abc78d0ead1cf63c6873c8fcf1fa43f347d78fd21f5a3dfc7e90f7d1ed63f487b48e771fa439d47fd901e200a3fdc80f0ff51ece40787b28f3f203c3cf47f1901e1fc2372c83f0dc91fde41f87fc8fbf20fc3fb47818f021f7a3edc8070fb51f3640387cc8e8b201c3a246dd905e1b723c8c82f0f211ac641e86b0906f20ec358483390661ac240dc8390d61205641b86b08c77206c31d46e5902a18ea007c6e5001d1b86370800e8dbb1b7400746d98db2003a388c1910e212e3e332948e95d71a9ca544aa780e64eaa552c0732745294603993a48d43199c3504a4b8cce4dda522c66726f1271e06c936e880301d4200409b80de026a04cc06f013115d63348574880701d4201440780ea101a119c05f046508c602f823084db01cc136426580e60992133c07304cd204e039935284d701cc13543178d5a0c5a34cc6670d31137e35584de89c31aac27044e38d56138a26ec6ab09b9045602e8114812f01bc04b409580de02522b9c6690ae515ee334857a8aef19a42bb45798cd215e234dc6670d351a7e333869e8d3b199c34e431d8d5a0c7218cc6ad06310c56356831482a301c40a8414f80e2053a0aac07102a9139635584e48fbb017c99a47ab800235fa3d1c0011af51e5e0008d6c8eff00046b3477d8002354a3aac0011a991d1e0008d488e5b00046a04727800234f2392c0011a711c7e0008d828e2717e4367471180d2037c0ad813a8e1f109c234470d8ebe1c0e4078754830b0d9436785f90439060e0c286cd03051bae2fe82948dbf06ac28446db81b211a21b7c7dd0efd0d9e35f86cd06d10cee1b786c106cd08be3c087aa845b20b4396411380ce033413c803d00fd029e0898001045a35c46b1806d034a4fd40b58159281a4f7400086ab1ab23504a168d391a7a0a9402b819f007608bc03f8703105e1c3c0538d77087e4d946bf422f800209bc139948d1aa908b60008d63000235c411794b30fa21acc35c836d022601b49ee80011ab251546a08d4900ae067c1a8833b1a7a037436d81b11afe10fc053870d0e2220b440e873f0e4a072408784f504591b6e00093dd1a82015c03686ab27ea05640e18745100e1c4c053843b087e142c6bf433b800235546ac86b90d6a521c69c829904e62ae2117c0011ac600046b881130d661ae41b6822d026e1bac1f8806d06764f74117807100021aac3568d531ab251546a08d4905de067c1a880a70e1a1c44416881d0e7e1c9436d8d3d01ca05540ac81c28db70374086463f80560eaa2eac0011abd08be02b80591ba106e602f93ca8227132c2e7822f037252cc08944c783e21752089c6ab098e044a2eac2bd07ed0bce01683aa845f00046b186b30d720db40dc94b30d5a08bc7578e231d220d44179422f83721acc35c836d045d17360f8821e845f52cc0008d59045e36dc3cb41b98372132e0008d44837306e42e74269857218520dcc1b90d5609a4263d36502ad09a613482eb800235c2134c26900021c7c6bf41138002044c6aa42698d661ae41b481b9023a1b6a0dcc1b906761ae4359836d0dbe09a47378eaf1c4601641a880d3138e3c7c0da88131bc909a636f80bf01661acc35c836d03721ab439384f3036a131c134881705120bac70a93e11c350bae11684cb0d4618fc1a894930e8e17542e6877d1a5e37441758ba08efb08e45d082ef1b991d1e5258e7e8c7f08b426586ad1cb634c4a668ba129224d645ca822d0272290c0498bb8898f1acc35c836d06761ab43a3863f1c2a385c7148dcb05de131a31fc22d033601a41a880d329260fc431f8057014e1c4c403877d0f46176472a881385de2e823d1c19b1cfe3a741778e268e8f1ab43d194b528091c9e35986b906da291439346df8d661ae41b681b906761aac3a38e6f1d5e388c02c835101a61b7c4e38f1f14a2388c35c86b71b4a062440949c79c46066c03486ab0d5a537c0538c2d17f61c3409c882d0e7e070a3a3c7470f2629144e386ab154a142c2258e72954b1aac528c50b00e61ab4061844b04d20a2411c8e46949708e47294a458d661ae41b680010d5635249b183511859271e3558d35102f01cc35c86b50d5a501c13447478d661ae41b681b90f2e1d1a409c15d149d1e5e00086ad1b0e35546a485d906022fe23a3c6ad0f4652d460c41b9837201cc15c86ad04da07cc3c9800127ee354a0dccdff03711b7e74883011d5e1ae4359836d1c460d443568bfa8373055c3a381410d564d9400081b926c6047436f4793800235623a3c157089a1aac28587468e9b1c4c05347478d661ae41b6822e8e4f3b0438fc4c9045908be00086ab0d5a35546ac8d4926c60c0411746df8d72)) (q (ReplayFast.packedGroup 6 0x50c642e867104162e3c9fac7631056274a82bc2fb142a23b49fa905691e7082c10688f2a857082c46f53f38ce2478a9e5c77121bb208c4e950d78a7a157a82bd05720f3094c507505780e6435c82b815d02be437282bd0d700de01cc82b815b20f147de05a80b300ea0d3405351e38cbe36c44e9c5b50d01220e4e988829ce713bc0ef8188931b197c2578837102a1efc73948ef8bd6266a476c327016e02d4059801b00de01c40eb93d70306062470180f709d62394a4a87610ec61efc47693f3130e509c4c648ed8d52197ca1548e58d52197c47788df11ca23b42fb93caa27b47dc89e82ef23c550b62d8855ea85717dc358542987de1332a13c475090d5096243847512355086243918b85c646263b187c0a0cf01bc039807120ce4624139918aa83b01bc0398292a83702cc0118114a83313cc267540f90361bbc30c4df98d5201cc03883071bf2358a406c80d1035460e40d87f10ab9435e037807300e241ac8c1816121ad501629e9404a81b004c012821ea80f206c377861c93a704e44e954058b5a157a9d1c6a927454eae2f78836a30b1d8c9d5506f80de01c48c2906f02c24362a01c829267d50062f58926a7f711b421a53f58046004c084481d8066018ca57881ca7e726442578986a7c726bc25789e2a7c3075c1b553d9922612bc48f53d780de01c427793d583b206229e8c6f1090d4f2e25784751cff39fc40a53c19d5e12129d5c82b0d014e960258098a74717ac129876728b60c0a0ffc1ff0402196a9ccc65b04024e529c8c1f104614e3676d8329012d4dfe056846aa6f30384112537780da10fc3d05375849649629b7c0cd01a63cfa9b4c1af0622053a783c5ed1e0d4d8e23a84cea6a716b42b2934f0d01158e29e856293274d4c4b4839113254d4e1c9838d12f14d0e6d8933ea66b0b1c9b051ab8c3644be37788269e6b13241f9470984e601fc38494a49e5b0664070813a9e531f9c41b4d538086354a792c073056e031238dc3d10906018c38d81029e4303c41a3422580ae089278fc0dd02be3c760cc813b2996043a78dc0b1015e184204dc5790bf217ec04d4f17835a3c4e07581148223064ca12811094a30c445284787a75e1e1a787c4f101260632785c5310a6612ec2344f078a76157a782c4730942121a77fc4bd09de14c277ec6d30d9d3bde072814e9de70adc1a54ef18cc6206a777c0d708d53bb63698eeb85f61a72774c55d0fde20021d6c66510350e8e1d1801907593b9e40d86ef0c413b6e06b80989d9f012c20f8ecd86fe0e92760c6990c9215d275ec2cf0ec60b8275bc6570af13abe3df88369d5b179c7114ea98f721fb42ae8635090938962f78e249d3b052c0c54e998f76121274bc81b0ffa17821c0c6550aea15cc028838107493a4e2758e849d1b1f8c2884e858296137a741c54b005d3a063df88290d0539fe3dd84869cf70adc1a44e7790421a0a739c823090e18ac3414e6f8bde1042736c4af090e03dc0c68e658376145a72dc06700d60b141404e5586421b3a729c1dd03a20312726c2c70501059e07e81669c8f12943414e41894a388271ec127030d38de35886270d0538ce3b382d128b60c1a717cdb10cfd38b63d987d49c530b441834e2783e6099a712c06d00ce1042711c06d00d63872710cdb10d0505960348067037e059270ec53d0bc1386e23a84d09c2f0adc18894769c2b01b422087a09c1f01bc06a80c49c17005410c4e0389e24ea419380c500de0622700c4e909c537f602580969beb013410f4df39bea06646f94df59bea44bc0d091aa9beb067c0cd81a3226137ce0ce819b22ed0bc60d580d905e137c639087009bdf058403f4339854a0d4419c4ded8cd2087a38ac2a506a21c541b783389bcf13bc0c64de580720f1c1dc840500c5378e6ef92af07a24a8a6efc3c707964a9a6edc44d0c1d37662fe84369baf12ec29ac5350d7e14ba6e9c07f1b1e07126e8c19f05de04326e6c14f02a603cc26e4dcb818611a241fc3e1107d372626185029b8f112c28447a780d60aac3d34dc38a5611926dfc383074936f640187d3099934f60268d3d101d36ce0318daba95e02026d4d3c106a5369e39093fa9b3f0d040624d87836e361a6cec375076d366e07181149b2f07140408d8fa8961d026c6c3830751361e15f937e9b071c743824d358dc61c74a118d3500c535fe16883029af700b410f4d7785c21d6c3c283529ae34e3c0074d6d85220a3c3674d678afa17226b1d45b0ecd357e3d093fa9ab30afc3094d558a3611b26a9c483020535369cd821880c301840074d49803e086214bc6e50eb10a4e14b86cb052535162b783a89a8314342604d3d8052042269cc0d7084e026269ac1030946043a698c6b10f160d521c1c3830702196a697c2bf0695303641b87e70a212fee06c846697f31ed441b4bf588ea0e34242483f8d2e172241ec01926e908de0338236907719c4a4048398196510241ac06b29550976157825c906710fca18482f80ce52c2416c5a1272d20963569398903b019c6f7481980024d8a407c04d04311e0e0048782900f01749c6406380aa018a2f0c6a50bc1177e35285de8bbb1a942ee44cd8d4e13322b0c6610ac1158e3308562827701a409d408380ce020a043c067010d096e035825a827b01a409e43bb80b60eea1dcc05b077101fe033807e87eb01b41fa43b780b6) (q (ReplayFast.packedGroup 6 0x39cc445889d0a2a04e483c807300e2467228ac89d0daa2774273807500e21452011c023142901e60118079142921a62de85728ba719d42a09354866f09e484e40798ba601e443c886900f2227443780b7016601c44de8503066d21be44e86d300de009c00988611162269434d869d10de25c443e898b00fa0e341d290b690fb13a443e486980f2227405b80a900ea01bc013801300e213cc434886109c2215c4588879134a13a443783a508ce262c4b8807d071a4312434c079113a174c4e489bd116201cc038825310f204e48ce485d913a02d4059834d06d1215e03a807109d6138203cc0790ba70c9c44e86d3016a02cc1a693e0866f04e48d44079913a01e419b85d310ae02dc059850310ba21a44f5487387123a62434c4f513b92176a0d886910ba495a434c07300e244c48ac82531105217605a80b305de0d349654857816a1f1601283f68ba702dc059850300e222dc42b88b5027213d48d443378da601e4354889d00ea01c4430869b0d3a127c42e84e109c613cc238887d066e22dc45688a70cc6419c60643378da61a6c34e887d016e02a4037807310de119c19b8873130e01f443490a4866f21f419b86a90ba61f1243ec07500de21f41f083df086121f605b80a900ea01bc0138013112202dc054807500de17e49fd47c58cc6127c33b82d50d5212fc4bb887d112e27849e287c50ef615044f14897816e02a403a806f004e004c2dd889188da0ea4218487d92ee198c354833713220e349e0485d913a21840378027002601cc274886f074a21744bb88b710fa26a44c8838d00fa428412989e290df1b4c25f869c90bb13a444e86d310c21a7424f86a910ba22b4453866308e6419c41b87bf090a0e3425f88a490bb13a444e86d310c21a74354806f00e60cdc42e85d310e626bc03e82532139174e3318eaf0ba5217627483370d52261c33188370f7e2174782486984a626ba430c0b7016601d4038864b0a12139242ec4e910de03f446f45d388e612847828485097e174c07e886f071a21a22e9c8df071a237203cc6a9113a01d40388897280201e448f85d31236244c33188370f7e246442e8f0509e61384275886101fa233a42ec6a92802198c41b87bf00de01c425084730c7606ec24380f7030621840ad906e8c773ca428945d38ba62184193891f112e5004354806f00e2244c33189190c76062c07b8eaf1e0918ee48f891909ea244c23a866309e2243c9ac89268ba704e448f84c3112e500435480b7016601c4281891915d613d43eb8e0d106d01e6011892d113a174c7398861027201e444b45d38da6227403a80711236139c28ac4e30c9612f434e4023804624c203cc07300e2467412989268047008c03c889d0a2a50c450789b904a617ac16a806f00e637e42e9909d02ba07848e545d38bd6197c35487e9104219c472389c28ba3117429b45159ce6145448f43358c7609de3df848480f3008c03c833504ee143428a427b89e210d213bc89d066a19c432f86a900de01cc43984af10ba1a0c410875b0fd22e3c13d82772139145616a865f0d5202dc05a80b3003601bc038832703ae06240c18e0309d603dc47282e30ec61ac419bc5f711dd0cd6286865f0d5201bc038940110c20c9c9ec8913106e1efc0eb8189030613ac07b942480f317444898023113a506c338865f0d5201d4037806500e601c42f888370fd21f9c41086830952272416a8253274646748ab909d25160cdc19a807902ba4de421f85148ba3008c32f86a9095e24c43388683104217c43f44023913a225c45688d310ae0b5433886a900de008c00980710ba222dc448810901fa078486f90d902ba41622e8c65f00ea01cc257868310421fa483388a71cca1dec46085d10ba64a2a732c07500e211c423a8e011169234e33883271ce622dc2578683104220a43dc87e71cca421244ec2fb142a234c44e9057112e422416a8671115a215c85684a5116142b644880fd213f0b8c3b1882b0d05422644b8671064e39cc45b88ad095e1a0c41087b903ae421603780710312060c27580f7284e22d2833c5e91181263607b898ca0af0c944a0c06f00e60a6414985fb281924fe2af89038fe21d7a44ec2fb142a240c338889d1042274a44ec8d3113a0bec50a832500de01cc3f6941d040a0a642f185fb1282501449f48ed859e0b8a469c2fb142a23b446989029ce70c9c03780711ce523de07b818a91a719c446988f384160b3c9fa82e091db23b4012826f002608648f980b5004a0fdc03988f31fa6091491a48f380e64222476c25311e61b3435f82fb142a23dc1b6832d11da249c33882d527960c12476c8ed04a61aa432f8927110619c427384e927c6266c2fb8e2091ef09bc0378013004a0d7482b830111ee0864842505784de004c012906691e7506c17d8a1523ee415c47681e111e5422611d82391fd123de13a8271215923ce1b1836506ba02d401283f72876422447b88f2a1131aa432f9401119e082c830c75d171d23ce1378013004a08640378073227a23cc33486cf0bf250ac03e908920c20bbc84f51f380e60b148f948f784a650fc10588f6a87f249c33893e30d0623dca1ec8210eb62e3a833d43d0432419aa1ec06f00e209d4138906ca87709bc0098025043202d41fb806f00e6218442e820b20ce44f41809085a10a09cc8fe505785f62854476905710c2) (ReplayFast.packedGroup 6 0x472c2369010a397049c2ce80bd01560f048cec46d2089461e29e85e70abd454e2a38574a27f007400884f1021127764ee8fe4a1b3172c2e485470af120e603488388b3b167489f812721b144fe8a983cb078e44fc2ce83c1017a02ac02f801f08da460693b930d22ae456611d9228a2af15bc6fa5153837a42941e080bd0156455289fc59d21b20f0405e80ab227e454c1ea812722ab11b498c5153837a42940939320a27f0f2c1e6859d21b20f0405e80ab024e43e623693288b3b0f0405e80ab21f216741e6846d224944f63ad82e68b3b0f0405e80ab227916662ce86490b3143e61e080bd015643e489ec46d223943e61e090eb878e134c88a805f21ee437e6a2823b21d143661e080bd01564364236910aa1b3437c09283c1017a02ac86c81bd2149437e02e909d0265436623692e8a18b4b6c85bc3c725a1351601080111a891da61d98768a15b0074008817302111f862b787e0844f019c01980810e0a1c04a1187a1044e04326c1c1611b0541f6856918702be41f2856c16102b641c2088c2ef055e0442852c4b3094e272a850c5fd012610e284ec3c1211306f4260508586f20fca181c475090a1edc3e7945b099e056c38881c306620c0a83cc82120df1d6c1704f91a0de3cfc0af8f90a0df05840ad8f3ca0cf084c2fa85649b0702046c18102a0c30c8c4d6505988e64f124f1c9e312d9415e2db903aa04b17ec3674de5a1f208ec8754d7788e612124f6c2cf1aed277e3c289c585920d624bdc3751bc925ce02f8fdd12bb47a41229240837b12740de491d80be3f848f58245248523d647a8973094626fa47ac4a1095a25ba0e0c1c1123a16ec47a491d923a129c4bd41c1838223d6008801f043e017447a823b047e480489f9205092a27120e0c5bb0b82070247ac011003e087c47a8fc11f96277c4f68229059225724f6c2c9120923d611c8fff13be23d41078921045227b247ac8cd045223d2787c23904764002783cf071def240c1704e479fc6391c8f64e99a08a399693b823f256d391e122924493bf02f405589de9c1b08fc8b149df8b7e11b24c5c23b240d06f60de805f0022007c4e78df913be49f4121823b265a48c410f85c11315277e0de89cf1c1a37e402e805f22a608fc8b2491d923a08a44ef4e0d939e12540de8df900be49c411f92b09bf301748268f8d092a40e25fcc2c912a127862e0821e938b134c2df897a9317017405e80ab08da4c9c8c0931b079612544b7497b938a08a448a449d817a02e4284435380ba3e341779024837b06f434b80bd017212fc284898a837b127c25f89e105f61a3c0938129093a24bc0de897b139d06f61a981bc92f719dc02f89af0b3614e44da88ff13f2282c3318473059e25ea24ec57d037a08a448e8911093a24524f0cbf9017202f428484bf13c24b7a5fcc0bd0176017c33c8a0f8c2216724f1c86501fa23624f0c98114060ed44e749dd847240124e1c011003e17e42fe822093730ca478749ad89d6052c0c3497b8bce1a949aa48bb80be0f34121926c8fcb13ac367476980be3f5c2d5d23f048a479a1d9c23f047647ea0e0c909045225ea0dec05f037a25ec4ef89ad138a248c23986770a221f8c3f287b90f8e121424d83c5078e3f920dec05f00ba22ec4b789bf109e24544a888e70b5619d416791c922aa49cc87e8511038206f406e83b30fca08943b4833305ed22ee45d897312da127624e85109177017c2d583b524e5127623987e30fca1d6c3dc87c7090a4f141c4890911b20b3c1708205041e082c4bc88bb0bf615ea1a9c9df135a248c4ae88f5059e14443f187e50fd61d6c3e3878b05c208e41a989c508e619dc177849c935f017c4d4c5470b352696806823b241d264611f92928fc3004400f821e8f8714443e187e093174bac269c0bd015611b220cc0bd0042106426984008673065419c483586ea0f0c1db4735854e0334a1c44d789ae0d1a005c1fd07ed00161808273000a04ec001800b0e11001639a87330e9e1c1c41a800500fd261e04a809912fb0c8c9ad497780d601a47f983111f3d1c26150870892e30e1c32d4931809e0eaa493c0ef0229247e0b98ef69233394c46549138ffa1f52487c1370609154e33087590ec61b9441585530cfd22ee45d93c5114523be02e88e583c204b246fc6ad063e1b3a46ec6d52725234e29e855c919f18ac3169420919713bc29948c18b5a23043f8855f0c5218dc34093c705c923063af882705ca18b434048b783523c9245ac5ed041e0b943af87610fe21efc2af8635090d22c64058620915b1b2c3648189030e011c04c48698a8e21a2453c5750ae6014476648a590361ecc20a489797f24cc22eec6030a821772448c3290bfa024c14c485d87320e7c017463f802a18fa307c60f0da6008c192885c9117199483048839fae49341e3924e8c1f008c192806f00e6183c2e285fb0531183e441889d016e02d403a807311164a34973860f13fe1764979488b910602d444e80b70c1e02d401283f711164bcc3018926911708a492c48838b6a220c2d0889d0b6e16a4500897d097e2912441c8830cf216d450a48838b6a22742d0887912921aa4011832500de01cc49682d50b6227d42fd8a09053623f42f282050cca21ba43ec67910f31b4c34d486f902a4ebc17045158fd218c42434079a2b648fc177928e8047252403c80231196))))) (q (q (q (ReplayFast.packedGroup 6 0x409a0c2c4f31b5e0f0405e80bb01560174008801f08d237e43cb8d6b1ff63e142498bf90d9e14c42fe8429115e47cc13381851e9d37e624889ce97f31b545fc4185830a47da6d7c6c11b5d1c9e08884f3078201743938f611ece3d8c69d8f5b1eda12641e18f6513262fe405e80ab08da1b5436783630a61377e7b5911d0796448a4e1c50f1f69262e80892db07964ba24afc2f5272d0df61be930507aa4c221bec3d107a64c82184c3c7079a0f2c98b42f587960f34994411185ea044418483cb078e017c1be9267047e377a1bec2f502220c241e583cd00be0df493f823f25810df61be82f502220c241e5805f003e257c92291571315257e1be82f502220c241e5805f003e257c8ab824523d9257e11f8110908317d410982e70a3f240c2b2437b87820dea28cc3cb00be3992184c37d05ea044400f8309214a445498c83d122424c0a184c2f50222017c184926f0a32090c990451982220bd4184805f24de146411f8de28a330bd4184837d0222017c937801f22ae08ec911430982220f541e8909d06fa0bd442085190a3e00041e0895f26123c544c986cf00be49cc11d83092449264e05e80ab1325257e08883d105ea257c6f1805f12e708fc931495f86fa044400f91571133227c44c491f8956128c4d848bd803a004408448a9858e257a44fc23f12e5226602f9241111b08ec90048418a3e0f0498f92df07a24c1c98d91a91b5d147e420888d255a147c958488d87964afc28f92b69083017c42083cb047e49f428f92769083210496f851f25b5210636886d505f9044617a837d022240d4822882d00be007c1e18fe1209240ac8ab8fcb04723ffa088c37d213a0bd46fc805d0a4204cc1e080bd01560444234475d9f361676190814e84bb40ec1e19030822342741be82f51bf2044412e859d1f9a017c7f182392001167612e859d1f8e017c7ee82391ff5167602f83c31fb63f1411c8ff884bb167400e8011003e270c4078ded04ba4d9a088d09d06fa0bd46fc859d07821094801936702220c2600e8011003e203c12ec3290211044617a811104ba0df484e82f51bf210941e090030b3a4d9c00e801106120c8c0844309884e0c241be83c12006109484e82f51bf216749b3801d00220424194875c8b3b02f405c942e84bb40147fd83c9200104461e09003084a109c20b840b213a0df417a8df90a42147c28c859d0172017c02e801f22ae044446f88410f264d9c1ad891f1fee3fec7ea90011f523df47fe8f471f26125421e80cb04b921061a78841064a0a72420c30926de02ec02e8053003e0994420888d113222a47e38f791f463f240c9889f087a4f6a454c05f00ba00f404187070e8a08e47d28f7b113f064c0e4489980be0a8c1508fd2911b017c7a082391e850c2605d801f04de09948fb8f4104e23d12088c01f06fa455c1e09003084a109c20b909d05ea37e4290805d20a64d9c446832102220c248f9922104f23f1c7bc84951f990c26164889e8223017c02e80531ff63f548008fa91efa3ff47a38193092a01b421e80cb02223fdc18583091f263fa41549378911b0df41e09003084a427417a8df9082e414c9b380bb003e455c213801d0022042419482650eba47648f991f724411d764548899111a22f433186a9292a17943ae522180ba3d547a784951e7547de13982791f7d47ce4a882c7115d47667a38fc104ea3fa2829c0bb01721ab41a480a6a00700840088669075137e61e080bd0156007c8269015207237e41e483c3208e414c8179157235236bc35e86c10daa25442349003084e0b1c14e88aea3530084008919d88460e926d7c1230a61264e212846885eb42741be82f51326146c6d750f9807e09cc11b4daf824e40524d5cdaf0281264e17a90f906f926164c98985071e26aa87cc12720210bd684e837d21f20bd28b7c0bd0156106c23450f9878e0e248b7851b21f145be09390c485eb42741be83c100be0bd428d812725a24b6c8acd253079a4bb46a29128a2ab008400883a90bf20e9217ac2f5024e04948ec42f585ea43e609392de85eb0f041e690f90a4a14a417a812725a942f623485f90b950bd6067800100be0174029802100220ea41d286690bf2102c20b84270d9e049c85691a924ae45bc97290bd01c2066417a50f980be4c3c93c932b1a8a08ec915509da13a43e2894c23b242143e62ce81bd13ca0f0405e80ab134e12c48ce859d037a27944d384b122520f0405e80ab079a455487c80bd0156017c6a2846d22b249da8aac3c7078202f4055846d261944a62ce81bd13ca0f0405e80ab134e12c484e9154a24f18b41715121a2ae08ec910511580be49b2852d31907aa4c721bec37d214a4472875c8210f72123286fc02100220e92852c37d224201746f2851b0a4204b26f2c3c109a50df61e080bd015642941e683cb06fa449c8928d5522510df685283c121d60f0485283c70796017c1be8de521ee437c88a4de58a36445c02f8d451bc90df602f90fb2232351411d90ec86f702f4055846885eb10f4113c15d044d0bb62c382b1287250d41df800d06fa0deca3082f505da19fc372881ea14b3dbc02e8f5b1ec616748528f5d02523db424a8f6b0a4226fa852cf6f00ba06ec096909d0a363daa2cec3c1017a02ac286859d214a472e2368f6aa14b14340de90a5239547a61e2902aa39716741e080bd0156) (ReplayFast.packedGroup 6 0x230a176c05d1f0a14842959039092640da0c2c3c1017a02ac236903482230f0405e80ab022211b4176901105da0612113d03523d241220c2c98b1ed5044617681850222089c4dd852b024e3d72385c4f31e81089e08882ed030a3eac295901082233d7c1768227030a04441e081970e4e17546ad8f63201a402c2218375202214947b3870b1e923d940bf88bc8e171c2c05e80ab00a6007403380cb007e1c5c15782a908d240247f5840b010205640ae93691f293d9e806805d1efe126422180bd01761e6c1df857d0b0e184c80c472785da061439381271ecd3d962948f650d9d106e05e80bb0156014c00f8469081617f420d826720663fbc21f82a9046e09cc7fd4f65817a02ac21484688e4f044427981bb030a089c1768f730e4e0f044c58f65078a3dc425e8f409ed306ec0298f690e2e4dbc0658f469ed30a8c7b445c3888606ec27980bd01761e6c1df857d0b0e170c30990549ee714944dd498587822612393c22705da06147b9811110321c9c36785291377049c7b5481989e602f405c805d00420074355872d1c3e1bd424c881913753dce0938d3a9e831af43648f410a653da61548fe88b8702f405586bd0d9214cc23485f90b8526961e0805d0e5a34fc7c183c51f123e3c29285290d2e2692393c727078a049c7b247278e4e3da436686c70d721b2c008801f0d2e086446e82fc8e4f1b2c1e087271ed3049c7b84f5f85da061402f8fd7024e3d7a297c05f1aa21df44d242ed830a017c176852f249e049c87a49a59e821b3a297c2ed000206142978f691ee614942948f9322123b5c36788bd0022007c194821913493e4e093823f22053dce6f28f6985da061496d812722391c9e34b90d88a5f1c9c297803905da089c0c28111078202f405d80ab00ba014c00f90c522d645bc76881a108d24b648eb840b0bfa10a421f80cf04ce42e494482a9046e09cc94947278a5e0f4c17687271eb708fc9594727830a0bb41e086970e4e3d0605e80ab21793b5613c80829da314ac269484f8a8e15ca297c22705da0614966812722250bb61e683c70222089c0c283c1017a02ac2978f41218a11b402f924d1daa3b4424c81a10886127c029852b23aa12f4067884f047e272c1768685225e187a7a0c185044e0f1c02f812721e608fc8804f3989ee1e04395452f80ba45a409390d2844f0f040108011074a14bc0c28127044d373602e819703423dda113c111044e061402f8f411eb63e4c6e683cd21fa08fc8834dcd8342110c05e80bb00be014c7b58f5f1b9a3dc420b84270a5616147b48f391eba20cc065943528720ac43088f729f27044411381850a5e3d6c24c8389093e168434b8f9307b21e7c413868513953e4e0c2852f0d2e0f042e5856f1f26017c11f824521c53e4e02f90ef047643927adc05d21a201747ad805f047e433a7a0c3c100be3d042698f61a1ee08fc8824f41817a02ac8e54dcd80ce01b479c841f1ed1089e113911d0a5e262e09381848de31bc434242278a5e061408883c11bca049c29287972006264c29486cf0a56008400890e1044e0e9238ac0b9003a0d1c1918150844f3d9c02e90d5019e068402f90f50a1a13cc05c80530816105c213911b20b601b421f8033044e436c38a8dcd02b2365a38acf67019e017486a805f21ea014c17f830b2222440c1778714844f033c113452f8782400c0c28111017a02ac02e8021002214bc4c58993074a102c20b84271e8244248b592d92172068421f8f6108d93db63b182e69ec34034064805f249e01748b585d500a614ac29491d70d9e42b411391a49e83262c1e0802100220e9420b89930a5e17548018185022213cc02e8f411ec63dfc807849909a614a436790ad1f2a138426489ba9e8304444c583c1030a02f4055805d079a3d848b884991e8211b27b0c3cd13160f040c2811100be01746a284d31e8212648a3823b22813d061c4849f097a26844e590eb0d09262e1e0805f25b64564808491f8e561e0427c452f8782008400883a509e2108c00e8109221506161e0802100220614297891f131646744e1c9c3201a0f4496649c387960f0c805498b923e14bc0c283c120264b748d483c725a5247e0c283c100420074008891f09da13bc1d2898b0212270a6efc66f0d05262e00e80110212262c7b383d12225262e1e583c31ec9247e2978185078202f4055805d08ce108c278898b1386247c09682fb26e5270e7b6911f078e445a4c5c185078214bc05e80ab227e119a48fc3c111ea247c4d0422781c2089a297c11109e6262c6ef852f13864c641e0805d11ea45f424989a0938713cc29783c1138623d424889a09387257c02f801f208a0f1c8c0452f824614d20c2c111030a262c6ef8f41208a40d427984910a5e26fc09189c28a5f048c2974f418a3237e688a8727847e4ab20c2c11100ba06146fc83cb1e82383408887271bf13d0602f805d0e4e45426fcc11100be01746fc926f1e8245326fcc18500ba37e411f915e9bf304446fc92af1e83124c4e74df9847e06126d7c681278e0b8a5fcc0bb01721b541a542cb847e4a5a0c2c111078202f4055805f00ba06147fa900d1fae3dfc809844309220f0c15181a12016379423484271e9204cc205884f00a607844a882c7059608dc0018224830b3794088805d030a40dc7c587278932273a0c2c111030a1c9a457c3c9079e)) (q (ReplayFast.packedGroup 6 0x1f848dd44c583d6021c1e381c1045604a411f91cc83d70bb40e083c1017a02ac0f5852508d907ae1768087079a0f1c08881c1078202f405581eb047e11b40c980cf006a037401080110a1a146c2948519098a0e94205841b047642d46a29080898b064c06e84c528461d0c0e28161215d14662868193019e000405580110e1e1314a118743038a08ec0ac80951d4e35b48ff44c5830a4aa20f5c193019e0bb404383cd078e044401a81c101ba0f0402f84d30a3614a425e81eb098a06143879268898b143406780010156017c00894230e8607140ac8097012a10a4213926b1cce35b486c41eb8382146c286819302220374043805f03d6423c93481611b4e06120f5c1c10a3614340c9849f0222037404383c100be014c0108011074a102c20b85190e22351420d8d951b26424c84c907f087a0de424c818513961c8c39586851d121b743cd882107e607b40f58833098a19b43bd471181ba426c94183631be2061228cc06700da424a176c08707820f1c1e682ed00be4aec95292431a8a08ec90242ed879a0f1c1e0805f047e49ec48e8d4524c90706043805f03820f2c732811101ee0174096811105da148428680870382037428c80870796017c93e823f257d14660d084430932247c0c242ed878202f4055846d010e14640e0c08700be0bb424a871112be3f843c489bf096608ac4e582fb03811e2604382ed0e22044424a80f711de25443c0c2c91ffd1c4608882ed010e12543888de503b221d424a88e701fa2682388c0f70e210bb608880f700ba04b4822808702220f0405e80ab05da11b23b4c3590a2e1f9c3c442ed81ba02e4055801d00221434290904d0342110c24c81850e5607643c0887509ee130c0a88fa102be13247aa9041083a025a115c76920220f0405e80ab05da11b2086c03b00ce03740c9836301961c1438094230dc21e84115810c85db0bb408880f700ba14ac098470f817a02ac387442b8042004421583a48ed3021c1e3805f0ed2493411f92908ed325cc3f087689377105c2344973810e0f3402f88bba4b208fc94c41858342126408740879176021c0c283c1017a02ac6c892da9177044402e8087113303dc0984087810e25cc45d8899255e0f54959805f248208ec3f09200913322ec4b9808700be22644dd83d5047e49ca6a4c0210022105c1d248bb878225cc04381851da222ec44cc7e1113134d613c807e9177017c45d8f5b24e525ce0438973030926ee02f89ba92e7017c0948de312e626ee11f926e92e7017c1e8897293174c0c1e9931c82f705ec367489f87a63bd20c2c185239e021c0c2889e91eb17b4358489f80be08fc8e34185830a37e4043459d8042004427483a4865702ec05c830b06850bb608880f700ba04aa147c0b90156007400881770b3a02520c2c185032601740cb917f022203dc6f2851b025906161e080bd015611b4043811101ee0f04055801105da1d0c19581850d964e34213871111ea025425e828f0b6e436444f92b291eb004400f89b904322262388c05d025906160c280cf006a1e5c1e0805f00ba1c448a68e6b01ba34d445e926e8e231e5c07b83c100ba08ec388812d117b14947b247118022007c6f68e3a8657021c08880cf006a1d04a2583c1017a02ac388832b1a020202454c0111a910cae02f832a8e23017c0b0832ba12208fc85842ed8a1a021c08880cf017200740e281c902b205840c2907d029e0bb418590bf06a242c2176c0b902b200740888087030a41f40a884e702c242e407b83c105da264c86083d107a64324865851b0d2e3d02176c05d1b421e5c3678529025906160ad81590f2e03dc1e080b90156017400e8011012e13b4213818505da05443888ef506551c460558011012e1074276879707a21c443218f0d0a361372388c0ab0022025c27680f707820174195cf6502590bb63cb83c11c0a46b47b283d1235d06160558159002202540ad80b900be00741478321029e463c11d9196810f04441e0805d201a3e1406e82ed010e40dc1958fb10326043ca118743030a40d438880d31ff51c46292850d00ba3e140c98d6b0f2e071438881611eca3d3a1b1c16106c51d7603581ef0db91c9e01d836381960202195c087025240da043c3c1017202ac0108011134212b424184b1204e0e9445e832b010e13b40f182fb13c90cae02e849f01ee04b2043d1551ad61e5c04386cf06ca4dcc36889ca810f01747c280dd00be3f7405c801d06c61d74087872906de021c7cd814f0e4e0bfc80e82af05de0cf2043c05d1f0a037408787232896008400883a50816021c4548f4e810f00ec78f815f010e0bfc137832a917b0f044d080210022120c81383a5095a13c445e88f51e9e03dc7d8818d01961c4247ac1d911e922f61e0802100220e94454c42720690bb617690348e4f02e400e87268ebb01747c280b9003a067c0cc901d1f361c9e0b7830b029d1c4602e8f850326037402f8fdd017602e439381c50e861d04a11940b1ba240741ad834305fe0c2c3888f9a8e4f05847a780b901560074008815902b61d7404a441b82c2365a176d057022201740c282ed1f6203dc09685a1022240341e0849f07ae1e7c41386850a3640e434b8529015602f423484ed00ba3e140c9805f1fba35ac3cb892905de40747fd80d30e4e3d943678f4f0076106a393c0bb01720d6c1a188a90642) (q (ReplayFast.packedGroup 6 0x2920f5c52b00ba017c0f59133047e44d20f5c3c70782017c02e81eb051e452c11f915c851f017402f870f20be08fc83141eb819e00d4286841b08160dea0f3c1c10a3614ac02e80530e5a08ac0438111078234fc7bb8f8d1b9a079c157828f03d63cea147c44300ba02ac008870f271a0a3c7c1840b083a3dd41ba8f8701be056c26483f327fa04f20f5c05d00a60704295851b1f1a37347bb850d022200ec065816103d609bc6e941eb80a6017402f8f7b11523de411c8f7c83cf0f0436589931349070602e805305da3e22086c4750909026e3dc87e30a2d014e0e081110456021c0f5809b021a014a0e4c02100220e948aa8434814b0d6c1a4405382520f0402f8053004200440e481e71fc23ed4052840b0749079e0e483c1071204a486f840b03cd0a8e794851683cf00ec033849f01ba017c02981e71f4a3f547ef819302c2032c1b1843d06f2360c38287010e0e1c74a1186e1045a1e343d087450202061416983f305420c0a0f3c0770782014c0528fa91f664dbc151843d06f2079c0d08fb90a3642220f3c053014a00ec03b806701ba0074a0f833905de512c3ae8fad01023e9c0ac93691f21029601d806701ba064c06580a506c5072609480dd078202f405c805f00a6072438790df1ea23cfc7a1840b00da10f41bc81931e8e034c151870b067212647448f5707e6146c6e441c9876204a47da8f531ffe0f042158193207e10f4036805f1fc2400c06e805301a60a8c3858519283e12641779021211214345fc81c5039245540ad834f0d9e0cac7cf410d81360f04010801103ce0e92052c7052896508c19c810f014a0ebc08641e78136107c1e08d4903d6079c0338f5283cf026c1e081c11a9207ac11581291f6a026c20f840b078235240f581e71ea50c3626c815083cf064c0f5811101ba021c02f805302c2032c393944b06723f841518ffe813707ac0e0822b0222021c04d81e71bca04a4186835101ba143428d835306ea010c1bd8193081610741b780a10886106c7ab436f80be014c1b78fd5021a3d1a1b7c19301ba017c069841b1e8610647ab43538326017c7ed8ff9205e0a8c0698499088608921a8c0dd078202ac02f80111a8e3e947d482a306a2134c28d8fb90342110c24c822526de10749c64351a2de008405e8e1f015611b4157c52506dd079e04381c103d6026c186822b0252044406e805f00a61314297843d06f2079c7ed8faf1ff2406c151819301a61cba0f3c0dd00be014c02182af1f4a3ea47d682a3033e3744177941f0e464dbc36e875d03ce3e9ca5f8fa2855f010c06e805f00a6064c1a88ff71faa374417782af0e46507c36e875d0196079c7f48f47297e3f021a8c193078a03741e0805f00a6034c1a98fe51fb21a5c1a882a50a3235040e4435381a6064c06e80bd0156014c151941f0e1612646aa83528a5f0f0402f80531f663f7c7fe901f0326034c15183510a32072428684d2898b021c0e081eb01360c3411581290222037405d805f00a6007c2628fb31fbe40a47fe819306ea010c06982a30672502ca2586dd0eba079c7f88fc90a5e29441328f9d05fe056c796452f84de0a246f78f50898b08ac1d88087038207ac04d8111017602e421e84c506b614bc1a186c70d821b2c05580110642261a297c6cd0d960c3409480dd078202f4055805f086e119c28d852f1fb63fe481782a309323ebc385c19301a60892297c6cb0d9a10dc05c801d0022007c4c2852f0e2a0c2c26e814f0caa0ca42e1c2190af114be07b8f91030621c41c6886a898b021c11583b1038207ac04d830d025204441e084c509a60ec418681290a4a146c29484bd0a5e064c0d08fb88a5f1c443678379087a0f0405d801f06f6102c6ec82670e520f142978fbb0e163ee2297c05f0b8614bc7f245c386f210f4029810d1ed23d5c24c85c28e53017c0298fdb1f5e04347a647118d8619a46b284371309131621e80dd0782017c6f2851b117a35f46a38d511aae10660d0849901a60a8c11243b1817602e49f780a6861b02f4010806d061a387c175430d87620c3403683c1017a02ac20c841d1ade22f42364419861a0f0405e80ab08ce212c45e884d071a35921d8c30d00d201b403383c1017a02ac69b87251e7a3d4420c916f08da0dbe29486ce861b01a4033806b017602e400e801f06de3cf47a2830d04ca0ca40a7436f80d201b40558011051e4e3420e8f9c86731c8c1d894ba8137021c0f58fff038208ac08887891ea61e0426282a302523ed4069819301ba02e400e809b1ba20bbc394942306de1d0c19c81c305fe05640ad814f1f3d026e815804306ea089c34b81291f6a064c26291e901ba0f0402990210e220d7c2e585c90a8e026c0e18519204235d4034885312ee2114421883b108d026e0ab8d73017202ac00e801102b2056c04a809701363e7c6b684e902a11c460c980dd00a6212428c81c90386143441987111fe61d74a5d478183d61e02419c01d02b2056c9b48f9e8f13021c0f584c51ffe0a8c0e0822b02523ed406981930222037402980670076058428c81c50a1a40ac1ba87110f42043438c838d02051c4605e80b90886142482345198e861cfca1187a107630ec408744c580be3f820f5c1eb010e0f341e381c1045604a402f84c5239247143f091b9048a4702262c1eb038208ac04384c5025208fc1e691d30476) (ReplayFast.packedGroup 6 0x3c127c9c4731bc7378c4764c55894a12c462a4f918cc64f027c6c2131e3f3c7c99f4f8b859e41e43414f87811607540c44f7d83760d627bdc2131ef30b3c17044138906158a1d8c3930bd2198c41b8815111a1ed43f7841304ea0ec2393c4eb06461c9a4b8c38512e13db67b686b09eef0c7c69a4f75894a12bc66d4f739ebe34427b8c21305cd2b262f38ac8951317ac2f48a8884d71c4403a826b0646052c0c480c301824ecc0eb834a9ed33af43584f6796162fbc10989129ecb3d942fa85f315993d9657f85f719312b262f585e915913d7e2578f5d81fa37927adc90305c93d5e22485329bcb233c6f24f51894a2d927a7c7bf09193d3626092549e934f1c33f4f458892100a7a0c7610ec61efc3588631091522fe45f848a9e7f19947104eaf9d5e123279ec2fd02553cee352853d0bce3ca69c2855e9e3f0b3c83c4f1d870a03cc9c58e129cab1ab472a4f078cf2167a77fce13089210e277ec0c106953bd61928d349dab014c4c0497f80a625fa768d0d90af5212e337884a9d2f00a4015826d0186384a702c0bf01823812746c76d1d193a1607b94949ba317b46e84e6d80520d1a733d0dd1001399623988029c6716dc30c4913859e0b9222fc45f0189008601089129c53199c36886ce9c4712a46554e1d8cde33aa708c5e71c39383607b89b89c1307340624e0782860622489c0bd1c251cbe278882110521ee43f38e6c8c4b1efc3f946238e5e188c31285e112261342397c767134e1f3c3974201840207cc2ba4e0584da00b47094dfb894a12c462c4df9894a337a6fbc39d10d137c61c485729bdf06b407581509bcb1a0c460c8210eb61ee44604de3a312121a6eec205071215e26e9c0d908d937462d688709b9b20843424da78fd2205441093af224e1a026d0c5bb0a8e364a6cbc0fd05cd213e2dd884e9b2b3abc245409b987e2a04667809b19e5364e33c85949b174ebc1734d838eb20b823c3c4a90966312a1adc0fd0f0d0bd617a835a9aeb11d470d93b70909355675488208f0f06fc476878706b1352600c821e9a8b12bc2464d41883604ca69ac6671df9340616785d298b7180c6654589876a16225fcc1f30af12a9e2f28ee6954b0e449cf409b894203f40df809b1e0929e622e84b90a5929460288438944312b42508c58942f1f043b188ec93970e8410b8578937f197c3318b5e860f18dc18349a78d4a3a5a46cc05311b126961648ee69327208433f486580a621924c3c05312d925de330888c92e7129c656495f83f20ad4136495d8b3e171248fc0e50211247625684af0942316a454c5e51151223635285e71119230624388bf8c720b8a45ec6a91c6522a62f68a78911b14f474b48758bda348a438cdb10d0921ae25784a116d1214e25684af168121363528b88909712a471048498bda17945bf48478b463c1a002c2a50009211635689869087032c6e947a783361e9a088c0d302211c2606687088e6b019c39a483b8bda2302419c0cf038918362f6860c8a53195c29443b18bce0ec2417c03d1da90df61e691e886130c241be482d83b23bfa40cc0e11e39204e01d8dee8fc300cc417472989d61ca2169c1b105a50c360d8830c86c700ec1b1478989e242822b1c5e70ac517762f285dc8f03035c9c6470780d201b47048e0700d637eca598df71b16384432786470e0d055635586ad02aa00ac0a980c11c2606bc053475d81721e5c35580bd1032142c3d5435183620d423a9c2b510251c463888753013109ae7348403005a0e14742826a8ea7005c00c82670186100a397c63509a11ca60a584e08e4f052c38ec4df0cb24e5238ac06900d638a2388c0af0162099c01684028e1f114c15c80c48e171c2c7e4823f24051c2e11c823b1ff91c1e2c3859f14091b7648086dd14191c1610982828dc3077c46546dd8bc61b74352866500da019c40d87b308211b7636e85f9133d0a069a582808dbb27ec2f187050dc217f436e89988e0b178c035806704260a0c3a993af0eae199417086330d611b862f188bf0dbb388c29e88010fde1836107942c8c1706ec1b8454f900a1d5c140452f8052005410f4529862e0c741908aa68a4b07c411945198bda157226bc6570b351316310912f0d0910ae1ba83ba8837366c09a426988a209a220cc04d02110ec61c98562875f17942f785ed19310dee2f88ada86df31bc3018c7085eb0bd4416435ba0920bd617a90a486a716dc2da8c6886a303cc26b434983e6087219cc65b07060cae2a7802e86170d341a5831f27290c0e0fc8aa4850f15bc028821d0b960a1c1458691055e1b3c211846485db257411f888c85a7113c26c8506851f0a3c50b820f14410a3e105820d145508ae0d9834a83d7182c061860c838317cc2ae40a5814a269c25489a0814b12bc25289be810f0b3c9aa405380ba029402f8053010e07041e58e0d22a1070602e805f1f163dec1e183c91f063e3c7be87e104723de2052c0a500ba014c1e0805f0382134c8a7823f22c1079e278818c8383014c02e80a51bca3e22088c1611a690296029822b010e04441e081c103ce0f1c05281eb006a149428d85290a56143402e872d017a02ac36788bd132644e48bd9065019e065c680841a83d701748018ddc814b146c29580bb017201740f5828f032206540cb9131014a45da147c05d017602e489d819d034644ac89b80a58616)))) (q (q (ReplayFast.packedGroup 6 0x2cc87a435f88960fec21743398bf23e9439441c980de01d405480b727f5022e2398f9080432fe41ce84c121e60ce48be808b00420d7c1b2402187420e741cd84f10bf20c8c6268203062a0c6416d82dd227205c49c580ab004211b40e4436583ae0d9402e813286cb075c1b28071016602d405b8e0286cb0e841cd85f90646080c89c845527290ce62808bf9073a247426083a1073643cc191856f06721b5c5bd915d24624bc41af8c4d18ca4afc11c927c867316845fc839d123a13041d0839b21e60c8c8be808b03ae0d941af8c4d067219343358317026e1222626c0710036452a48ecc4d123a1e1c8c04489811603dc3328bf9071212246a290b11a0a3abc65b8e8d195d351634188210f72351466785e5098a16461628ade8913022c07b8bf90712346c34188210f7233042448639213d0d961d0839b06c9115678b813286cb0c8c1b2813300ba3c5c8a543658682366c099408b8bf22fe41cd83a1064613c489b808b040645f4879836506be0c5432b82db043215d21b2c4f106464452101c201197d022e19184f1226e45f42808bf907420e741cd90f30ace15bc8ac836506be061c0c68c650286022c76784270672193433d8591062a11541018cbe8673159c19c85c8a2b32fe419184f122fa44561ce84c122b10ce688a913b003a120419c51158052120488a4c6580be0c0c62ad1390629080e00f820304c6031219cc669222a0ce49c5805f017618442cf4c4d989a3154632515983ae061c78b812e997f456489d4c4d995232fc2558c4ca2fb1b5c879517b80e2009483e4c6598ca128c67042cba4aa0b2c8094eb7815645fa5fcd0f322f61b5c2fc85c309e23bfc037808f17f245f46fb90f30646075c33d918b222a0174010842f231e0d7c18a82191d6d463e191813302560f840b885730cae41f28c5c4f10bf23bfc8be806f011e445489d5181995e129c628517f817a0084236842e97f32fe405d8263227545f619186550cb212042bc8147104945ee2fc917b0b8700b400c85490b8545ee87986d7098213c42fc83231dfe01bc047808b22fa10bc23680bd22f545f62fc84f11dfe023c03790f306460084709917ba27644e406180c100522fe408a8315272a0d7c0b88130a2e3129c5b44e8d95d613d4746512b96422c648958b1696db1a9c3528b6e965719c43378b1695172a2c5b78b2b16da0b1c30192bca2df19c4717516b89ea2da28b4c44f0a1145765b984f516d5456605d8266a2a30c8c83e81870316005c0ed809890e3197c438514d8bee2d328a5c317063201cc89c513f80e201cc18c513b864644e4017814720f944e616d82dd005d44de038806f031544d63329382a2671a9499a5131858e2c22682c6a70d4a3412897c4f526b144ae1f791109c6f20ac71b51278c6618b479f4eff9dfe10da890c66f0ce22f2a081c10327d2071288fc66519f22f843539342a2370dfc20151158cd21ab416d854b0cb542be2f290aea22313d47469332a16317948585109a21217a42f58acea2132c242fb8ca2a20f16ec34f4acd8bca2b32881c5f1153d44060ed836c9f4715cc7d1857aa1ef082c17050f5817e06dc9d94df78bf237da879c6690bf225f2877c2051ef22f521e7c251079d43ae09b84d0a1cb0cb40dd8356a1c71d7c3f8860ca1c31a9c68348f78cca205440d93af0e060b94141807711ed42b616782e3213b0d647b3c0f70376061a208cd191ece10441c28e9321593d9e2788d190136333c191909d02961c9c1fd84df0cb20c5c83e801f1f0e22dc0c380f719e63c143e08d250ec63d9a84ec3ed0136423c84e8d18a1bf03dca4e50dd897e292a856c09b211e42b2868c20b1ef142fe3388f3e9fc71a9c7f150b98b4e3b9a3d8c7e90f0a0d62208c40709d609ac393409ba17e0fb468c809b159a333c5858a81194a03f420890dd0f61104603e8410813742e427485f91a3242fc35690d11a5a3ddc04d50dd8f763c1467950db858e187286ac0fd11da2f8284ec6652139434666790cf9ebe2a02865c2050a8e43162d08576a17f42e485ec4eb0e4e09ac2fc8fa4a173346485790aca16317c458450ad8cca42b2857c5f1161542b61f6909da13a341a82dd05b030d0ce6356802f05b60ce2852c37f080d2b362f785f1159942863388beea13b1a9c41b87d7266633ca84cc66f1e7d20ee07b883aa0df4d44410863720dd424e3168ef6a123084c7b4508f961617d46925089a66633d2840c21320a541fe3528814a0fb4e5418b82b704cd41e632f934317d5419632f8e20a0c7494c11f9010a0bf19b43378cee9c5f197c71743cf865a0c621e4c3cf07924c0a82dc0f711d9415e1058afaa0a719947b450478cca331c7dc8ade97f32fe413350418c9a166a376c6ed0d0140e623d8caea0674ccc5a948d38cda19bc67647f391a609de13b87f2a0074e144694ffd977234046504bf98a962fe27e3c7631f8d3fc61c98f909fd712b41c8848492fb1ab44be4fe98bd620da7f1c4751f2139de167877b1ced3f6e9d78fc78c5a0b827e2c4a519c53ee61098f3a9f6709447084fb1a31612327a7cf4f0fe50ec635283b09f5b1f7c40f4fab859e19d43724e838af615d41d08e829f53388c65d4fa792060b9a7d2c32309d20fec0a5872709be195432c8825062e15e415b841f04ce06247c3801f116d3e8e32b88249f4308142ba4f9d942e) (ReplayFast.packedGroup 6 0x4d2423d8ca888df052c7d286650042330468c85e50fd21ac441b880b0eae1f5c0a58c650bf204dc0388c3313ce2bec67d82c71b36386c23786030bb2345499785bb1f4111be2f8861c804300840078acd013626fc2378b5f16f22e1c352886b0a2911be2378323001e052c010809b137e13ac45384f3109a2b345b0890d109a2d84257863a8e3b0c8c1b288ad01621422237c02101362ddc3528b57137e2b3440c409b8042003c04d8d1b15de19945668cd10a2a128467a409b801e026c45384f3004211bc191814b0cca2b34275871d095e1fac352863b121b06ec4c681868fd712bc191814b09d642845f782cf21be427a38ec665199e1a9440a93af277a2f1c0dd905a88df0c8c007814b00422b34660866510a6346435287e9102a20849d78be513ce27ac1678671217e320434082e109620b6c16e85a1040a319c42e857681371994010800f0646052c275846f22122b84563809b187a30a435284a10a29026e0108323001e052c237910915c213ac3328ac701361a943f487850a2a12845738bd3058e0b3c1ac8f67226914563f487e3029613ac19182a30a2206ec27981890e3a1c44270409b80420c8c007814b08de442457084eb0cca2b1c8988cf10942026c27985110a2a24343f5409b81361382563d1090cca333456e8c25158e2f1257cc34b27652bbe3528d2c8a2b14443f187b90a292b86237802122121994007814b09d60c8c57c8d1718620b1c35287e9102a1e149d790ad17c52b562278402958f1a9416782c70fd244d43c2909c921b03dc3c58f7d030d234e1c6939e88df0c8c007814b10a613ac01086690d5a229c27986d70d9e234c566890d065a11bc566866515be333c8998c26921b0c8c0a58365063201cc9e193b291a70c8c0a586651d5e27ac6198d1915f61a9416387e926c21e141968359276606ec05788ac88df12bc33291271bca38dc07b876301aa062c0c3804b037611bc48648a7829613ac85e84e08703229c1c084e2801f008400789bf1512234c5b88b5516da36c45b148d3801e234c5af8021169e2de44df8475170e45ac9ac48d38042003c4df88d316da2b1c56a8ae116da2a24257934322552b862578a8916da2c4a56aca89168a0fbc41b87d720652b1e5448b6d16ba12bc9a18b2091a72d5c5448b6d103336c45b2413b9d9e3e8c16d82dd10b9003e010800f221204ec3328d0515de20549d790d117b11e3e1679134827719946829109106e1f5c6968d1b194e0fbc844400f8042003c566813b0f1e12bc40c86a5217e3cfc3378bc890332b343328bd715da0b3c71b876321ed15ee35e857a8f1f2b343328cbf15aa20549d790d1177904ee7d28cb30cca36c4669400f804204ec0078b1884131b643c78396801f003c25784750d4e19941e08323158e20dc40a90bf1fc61efc3eb93af10460e2424380f701f603fc10488d3026e214c40c82cd121b1a1470182e091a712bc23a93490d061a1499e90cb11a5242e2a3857684130e2425783230aa22a64104813710a64cf470186848413242c48684af1c360ddc1cb878f0db2082499e4ac78d4e377240cc32322b1003e5d78eaf0d4e19945638db122422b8433286a71b6220dc3eb8475269201a440a93af0ece1d940ac82ff10322f2c167935505c244d417c8545042201640074db18cde3902563c6651d5e1a9c5634baf9d5e37e488f4ac7902a4ebc56390d1175d3206191907d002e199440a88230d0244d42d080f7229a3b3a5a0c4a519012c6656186a70cca2b7c5e38b15859e20549d790f686bf2bac656400f8d4e4d644019349033a150c06f800e8277008409d8a8906be2c545a78b4116be2dc45c3847507de45fa58ac13b00422a241af8b6d137e2c546d89343163136c65448b6d137e36c48c793431621463e23a838d22fe04341f787bf28062c828c5c47522fe0fbc5c44db195122c4e9a18b12962b04ec0108a8906be2db44df8db1267e2c5209dc02102754606256917f871a4316242840f1d031ecc3de4e03840a43126eec5e322fe19c46ee47878ce2380a09dc78702763a048848d09194e31cc89bc4ad226d3a065668e80a2ff45fc2fb85e9153d377623a8665059e1a0c410875b0f721dec170810d0a7237728bfcbb50bd62a62740c4af1c4242fc5ed84af217e3f8c5dc838d175504ee3c38eaf0275380e740810c8277380c68d400f82761ccc007478799822b0c3c3517da7421a0a3c3ccd10f0e388485f8bc695872b0c2fb85e915b52b0e63c85eb158545c69ab9362a2b3214c412907d0af2005c8a6c6c901a92a26544914d151d44de1c68fe281ab061c0c580d50131445623a9348a1c3005c01683a49f4b1a9c3528cf89d9f214c41285749c431a948704e0398ce33ec70184b11fc518b671b876305c218cc3168e209d5f3abc2f485eb158d3abe64985f715ed3a3631982e09c0732541c68c669b37152c2a4913a9a8b0c8c42985f90ae615d41cd939b22750dee2f2837a997f1a9c3528cb498cb13c42fc8019011e0e8477f4bf9a97a086416d831496730b3c33882f690a7195c2a5907c89130c8c18b8319189a0b6c65f445581760d2a1afc35f168245c45bc435f86be214c2598b3486bf2ce42588b5680430c8c010814b06720d9427885f90a1202dc05e83fb08a60d7c700839b073a0e8432586550cb211fc0179395060608042cf85c886cb)) (q (ReplayFast.packedGroup 6 0x3a4c1fd83650a112b262708ac788420622562cf791206435a561c6a70d4a2bb2545c2cf04262a2677b90d6827f04fc3104a458d4e1a9467e4a0ba6ae2baa4f5c5410cea180c2c5c2290b1526be10d8b0f150e2cbc5948b2d0452083425091ec931b1f5c2e14503823204740c3445f889e140a22bc45708bd24361f7840e915b2ea455f9091167d229e1c88fe28ffb0fbc1c9810d1aea1ef409b87fd1f664e52045c393011521e623d912e90a714f4167847b031d0e865648f6483ff1ab483e9395005200b424081fe8673198479d42038c4a159204dc2bd001500862b980510431003e007809b16c1003e04d8b7b001e052c04d802110a643cc19c86d309e606f41d085bb0d2217041014853801e0c8c0a584eb114e0d9457388a7004213ac35683231a6a052c1b285090162075c45645c38d4a3fa2262c66d1cce177206ac5b505921312007c00f01362e22007c00f01362dca007c00f01362dea007c0d50136170c1ce8c650bf2003c19185c11f4615cc0388d9b22ba06f22e1c09b16c2026c331847516a245749ac45158d7a37c222ac44f1cd1035606a800e87030e2486c413b889239a206ac09b070204ec2dd809b01aa43cc3488b7b16c2080e0f58b8915262d0c5988b85095a0b1c30192c281ab04ec2dd85a101362dec2328acd03d62a2c06a8b27168a2d3433182028277026c5bd809b16c204ec2fc84f1039226bc1c4809b08aa2dca244c2c7280d115622a84ad215e3f8a22ac09b168504ee09d809b16a104ee04d8b7b16e603565b0840b151204ec06a8b3e87031b4c8798b7b16a22a245b98b4316c204ee256918a81ab0fbc23a91811685026e191809b0276145436990f301aa052c1c0871d09110e06326860a86bf4efc08640d588aa026c09d85150702170c38e8e210da643cc1af8137159a03521afce210cca214c5618cb50ece1f3c1af48539a0e2b3489b8c708b87388422a83810cca17a43b386b10f9e1d8c2e183ef26662ba48688bd488ab026c09d85150da643cc22a8ca48e3b12fc17d8a4488ab1b4c87984550c3b19e4305c2fb10f111567108acd0cca1ac43b18c7d08aa199423a8ffc8a2b008409d86d321e60e0433283230d5a16842e085bb08ca182c2758d350ada1874566871d0d4a1fa4405851518b6186238ecacd0e3a3bec638838d199d1c7628a8ee7058a2b6a30ec665159a32943528c7d0a2b1fa440585150c3212b41b7460b8da643cc2e085bb0b420c8c56686651c421fa4405860b0c42186430182c5160d182e3328e210fd2202c3698ccf0c320dbc25682fb0c160a8a06ac6650d621d8c191885309120b3489a82e101ee08142ba85770d9203542bfc04b0315115656290d11759080e35289a48277008419189eb040613ac0a588a709e60d940de83a11562196432684e300ea04ec35e871d0d3604a434c42039c4227ac1c086650afe080c30e8acd0d621d8c22a85c397b6434457844558a8e19947108acd106e1f5c35887630fd21e14191845507de225c999838921de15da22acbb918462b44163890d026e2632101c57f1c4227ac3328203159a1fa43b3880b0fee2b8422a8665159a20dc3eb86b10ec61fa43c2832308ea170c6508b0718762fb488a82c7026e214c48645c38cca1d9c3fb8a0b059e170a505c7670fee174c2e1cac717711226429907d104a005c01683a50aed11566818af1185a180c86d42038afe27ac1c083230bf2319424480710286282c1ce85c30ae6080c32b8d9b08aa0c52505cc65091217940388e210cca26bc1c48a0b18be340c5788c2d058e42e2505c6650fd2202c50584751fc612b45d58d0118dd282e6658c2715be2c4c62949af98ca13c42fc8eb71b3615ca4c6caeb19124454658457f9c4227ac332857f0c3a2b343588763161643445f7461d804219e44d78547064617e42788c651bee0e842ba85730392050c1cd913b17f207c469785968aff3884332898d159a1fa44058ccf187e2c2c6948d0717de0b1c33a84750c4218742bf8086931b17e46328489215e01c4505898c891317e4191848894170e742b98a0b1b35263671087e9101631c469485a713192c4e2d3933a95cf2ac432c916909c52b8663e8cb919962b1e1f785dc95634e54779831693d700842e085a10b7627ac2f286a50cca1fa44058ac715822ac45834ac78d4a19943f4880b2676307461d8ab18c0638ca4f5c0210b8216843328ab1159a11944f58c3f16160b1c75a4ab1804217041c0866521e61a443498ccf158e2ac42f88ab5157e12b41649296958f30fc5858c71058e12b475d4ab18b4227ae3f4880b131b2c2c99d8c3e9033199458a4809825238f21c0c66500420e0436990f31d5e34645f286a50d621d8c167905705c111be3ef880887030c8c23788530cca20647578c331a322bec35287e90d621e144058763058e0e045f2890d859e3de41ac82e3040a06ec07b85750d92061a1c0c5a1267504ee429813b0701206623786650042346435285e50fd2202c61989e715f60e8416385a10b76186c3f5c6031a2912267d183a1073602e405d834b09110e8627885f906463e8c1ce83a10392351231dc2c505922ac2237c021026e052c7d2846f0da643cc7578d190c7604dc33288370fae1faa31dc665106e1f5c31d446f82963e9409b866508de3abc41b87d71a3218ec3f5cc95222a33ea31dccb318ea) (q (ReplayFast.packedGroup 6 0x2b263538ac90cf22b7c2098cca9593130c333832303fe04dc353866115be309c65885c308f61f5c268820d06ad0ec61d883411592341a2e8c6d109721742564cac915e12d3636884bd1dd52b2633085b11f722dca1a0c32302960c5c19f8341167d0ec6007832309de1ab47148ac9134e341c29e800f0d5a0c8c2778e29159238843308b730762205259fc32322f6003c0a5907d275a007c06283fb09fa1ca214bc661052d2c661c88c46961f049c29b4b09999a3fc4651498d931a133a045ccd70116323a576c323001e13bc35685ff1c51180622e860095cf0c8c18b90e5030d21e623a90388827168c3018878810f118422c80c4801f2bb4209800f15ce021c6878f7519752bb6209800f15ce34343528af30bd6021c6878b752132336a573c413010e003c5738d2315da12a46734aed801e021c2098ae71a462bfc5f48b7f04163c7a573c00f08262b9c57686a5134e41e2576cf751c45212e32f884a90032f5c7c68aec8fdf198471b876305c2084c5618b088a9b424c2af432b8a9a0caa209c801082634622a9c6710aa5104e4008b0f15ce179c352866119822bec40a93af0fde104a587c80116f52c2685f8a9e8ac73bdc2b1429784260b3c14b480195ce003c5878b19100238845848b0b16532fbc8408b8896133884257865f0a7a2c242d98fb922de2c8a584caf108ea2cfa400c00f16322b9c58784af0cbe20044d7cb09161520064d78471001e2c6457384af0d4a14f45948801167f197c54988531541200632f8fb9041a2cac4004b298b662b9a587cae7001e333c5b085b3208d2c264fb8b8895cf021c0078d27010e2c340438ac50cc22bbc358876315c32e2c7bd8bf0958b17d42f38b08882719842fa82131ee2104c3164a0b8bea19843f4880b0b5a4ce22acc4af0cc218b43f48fe30ab237324fbc2130c5923de1c48430916b1e3438048798bea19843f487671e76202c3fb861b04e22b122a9c661059e1b9419a8553103e0b842ac867e90df0b3ca3e48538ce239da41ccfdb1029201626684e2900719846e848018cfe4d3c86b4489a312122a043c489010e003c5ee8cbb0912021c0078af31a1a17ac3528663102a4ebc8688b748bb719844374489810e122468c44f78e9a1f6c27b4489891214f435280870bb51fae87182e08bb7198467d8afb17ca338c5bd8213059e11ec14bc677052e3de2266c4eb02960c8c1fe8ae722711226275814b0a7a179c3528661010e199c007832309121b4c46f89af0bfe11c432a8659275245ec18b939520fa0d0419f82510606007c06283fb0e52114c78387eb158a2f946718b7b07e22002244c14b064626bc32c917b062e4e5415b8af902960c8c4d78659272a09448bd84eb0912021c2f381cd21ea0624270807707da384440287570e0a2bea244cb7b010f021c19186d305f6075c1b843f1859e19dc40143b199b22f6c65c82cf0cee39921acc137030d09ae2d888b48423083c549408784d6003c043821119fe32746928ceb170611ec27a866526b108460078087074209ac71082110cc20d645688b0b10f22ba21acc6610d621d8c1ac83b11712084c7bc8bee876319843b387cf07de4ccc1d88cb086b32d441098f7917710846007826b010e0e841088af0810f003c4d3808686af19843588757265e176424442118cc238845b982130d623af45ed40878422003c1358e21010e04dc6758cff15d61f5c41b83338cca2e0a108c661010e04dc1358e2104222ba45058af08423198471088150ece4ebc3e7821116e62bac5b5421184263de45ed8aeb17a9021e00789a7001e09ac1ab840b1c4230dc5c18d25160627dc6758cff0cca13d423d87670f9e133c26683f117d619943f48785102a4ebc1638677010e3de499a83590bb60844199883905010d5e0078b190cc20c8c278826b1c420d5c429832d062e0c64166825115c2084c47b4ae18cc238845508ae915e211ec33b80870a7a2c2a429c32309e238844298b0f0f0a0d540dd818701ee2b82587c6610fd12b8657082130f1e2a82570c6611ed9214e3308e21174230b46158853187d0d5e710832317122cc45498b6b058e170c3f487bf0f0a2b840c5818700ee06ec14083cf06ad2b8607b8f0516c12b1629e85de8823083c562428384260a0c58790d684d71044135488d8d5a4e6483e441182960c8c570865916520c8c0a58ae10cb241f42758f87062e4e54128801f08e2223400784e107f622dc0c380f7082217945a68b3f198e12b42508c56969b13ac0a584e107da25da59fc6a51706199473f8cc6882310445c4488d911a09ae0a58323135e19649ca826b16530d94558426b89d6052c13584e0935f13ac0a583231d26138c1b29168911b003c44689a78bca423a446c88d001e2c0c4d78ae10646052c32c8ab102960c8c5708659272a09448bd866509d643d427083ed0822269c3528637041623da593c65915912c662f3908e911b0c8c0a58ae10cb222345584b158d4a400a589c21320ce0a0c587c7570fe922360a5832315c219649ca825122f626bc33284eb21ea13841f6888d082126be4d7800f17052b9e083808f031526be007832309d612fc4248661109a052c570864b0caa19649ca83171562094418182b70182073430881890b3e01dc5b089af15260a061638280959313ac0a5832322f62ac40e690f515912b860a583231c02) (ReplayFast.packedGroup 6 0x29e2111c793014e088c3aa4ae79b8e1382570c32f1645147e0a4851e95931b3ca518188958f14242704ac580a215ca55dd3e7289e09cc0a040218cae07d40104a97835e0d1a547c0291c152a2e3ae8189031a01c44ec80e528da013c0538a7986fe00ba505c4070a920dfc2bc49f781ba043a4d5c2b704d9088e11189aa93b300b401486ab068e4fb406089bf9c3e029a4d7c665137d263615d823091ef306c1978bf0917b0f1481b45c389d611fc0a485c315aa138a2e1c4eb0b86137c2018149271522ee01a80628e5317dc14243b38e523f0c1d991e6915b082c12648a784162e3a439c04b1a7121160da81328e532114394486f8896119a422c24504723f5a402c9e713b213d44e74803936a12844e748019176405a3fec18d031607341a347f3812609ea3f7c66511791f5e346868b022a04c2394d23f07663fd2384c2df070517fe2778e2881cf039c074865a8bb712fc34c41d583aa382222cc459247e090c7fa45d189e237622e1c4eb09b9158e7588ee68a9f02240c4451f88fe137a267d13d101513362f78ee688c3417c34044598482092c7eb43658cbe39021abc5ef23c50a0e0db834a85030b2440641d1867e367a045c08b093e074400784ef0daa077c29884d10a6e116423083230a16052c14181890c8a023c214884483a30a0404589a706ae074458586610d4a14f456f8a9315422bc4338886e83a3127c00781d903a10d5e140808b134e127c00781d903a20d5c7108b2886af0d9426685ad09622d0c5458baa83a3003c27783230d5a052c0c481d1085210741ab87290c864d9a1b2c00f0cfa127c22e81d106c913362d9854e86cb003c27781d90c021af422e8dd709a20c8c9eb850b0186113c57c937d1e2e05c479e42979bf6313c2558cac8503269c266829683a3003c277832302960744558865906ae01d457c80bb05010746007832306ca074429a44cd801e1b4419184ef0d5a38a441681d909a2133c59384cc8743147c17043578296138a1a0c0af015a0d2a0ffc03f0e11022e4d383a1001e07fc36a81df011613bc19186ad0bb642842d6867f10421ee43b683570cb2191436785ff099a1f5c23a848701ee0d021abd0a10b5a0a0c7108e2e86831b540ef84ef030e063409b94190ac50a0e0a5834106ad07fe045828307420b344d381ff0fae1fbc35385d1151d07fe322800f09de0c8c35681ff0bfe170c36743a18742022a2e8c6610bea4d0c2e847d790022dba2edcb5d15b63e345e142838506022c71088028ba327dc59043a18d4a200a141c3230116052c9ca8251074201dc4d382830ba219844d745d18b5a1a945058ae90cde38ba141cc3f0b5a2cc41418ab887e31a94667418f87262c62045c08b031e0fc22e1c00f0daa1964277832302963a4c27184ff09fa148c03a840303122be400c80af0131158e27786cf0852232a266c32302962b1c27142818cb20a021f8cac5052f2bbc3308815275e2b8458641ff8cb2003c277832302963a4c27184ff00ea2be405d84cc831f2bb40c7800f064613bc3568e290bc6104c66785c31c4207fc6834281829620120ffc4750501063e007864d169a003c19184ef0d5a38a42f182cd052e158c0ff8413031e0fc410986a5059a176a209c4ef0fe507fe5b9841315e2084c0ff82130d4a414c5d243f188ea14f435286611fc620541c88abb07e22a5a0c7c4750a7a1a9433088a7166e063c5884297801e0c8c27786ad1c52178c32685c315be32e45b086d10a9e168434c84b90b5e0a5a2c4c6030b110a5e29e86a518962e8c23d82968b87003c2b1c32309de1ab471486590296138c21093d48a9f2d845458bc68743003c277832327a90a063308f91072222b20ffc3910ac5022e0ff8aed0a9e022c69683231a121ff4653408b801e07fc1d08aed01161b540ef832309de052c140454f83fe0e84576808b15de19846578ccd18f614f41ab8137029632dc43c93490fa62f141f88b5e86af003c36a81df09de0c8c140d07d22a2062400b8edb161e0dc2045caef06463344140808b10f22bbc65387fd16110a06191814b272a09445778661001e13bc0ec818900ee2c341408c4083ff07fc1ab44d18646050c1b243579a5a0d5c00786d503be2b142778cf519a211cc5b8860118e50d5e6968cf519a211cc5868c4115de2b14330800f09de0b1c2a78d090b861fa43df87d70f0a121c07b8ae7026e13441ab82131715153e00784ef0646052c18b939504a20adc59f84ff03a21ca40c483ed00ee153c708441395e230b416386d109de12e453c85d10356142c22992c30c06340c1d8c67916c507fe00783b1098607fc0ef84130286133e36884ef105a12f428584590a6d104e00781df0da20c8c27786ad1c52062421484bd0a6d07fe1d889a703fe003c6678413114e31c20ffc9a703fe0ec2209c47509861b44277832308ba29e42e884f303562ac4285813702da113c267843110e61f4a0ffcac908ea1a9c0078b7103fe19e4277841315821fce0ec85d0882719842098c6f1876174416381bb0f6107fe56484750986199c00784ef064607fc09b81430fe611d45b8898d15811fce36884ef0972117453c85d10d32142c0b685a1089e23dc3f9498d88ea2dc4368866116da29e4279898c96e30e442d787f296db11d43538661183a170c3eb84d106ae084c5a14b638da212e45aac5bf0d31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33363348ccd16cd2c562f38b1494cf2da43338caf01fa299a666c0fd14c532de33486670b6a16c46744cb3892a124c788458b8cea162a456cd891159328e3ef8758861b03941864c8fa66e3206128829498eb0cbc354936089ab0e1426a8e1293273aa44c9440787de101c985431b84c20c6a62bc20f0a9931363538814989717ec2ba45898b4e16224eecc4713ba3f3a623cc47047e08ec9044c47a3de09149234c3180aa30c261ec0d11879088e35c86b5052a088a61ec0d31f6930c602b805b1f0930a606791d0984b015406882a10e992fe636486cb03112f660168025003e005c1918c5497af07c46fa410381ba064c0814bd380923b6a3c3c4af0f0d2f2633889d2978b114ca394bbd80e60ae45b64baf8d8e1b140c34bad857209b24f2c675045227925d2c5ad16292e8e0da840300560452590c5b516412e1e105820d17012c862d885a91a3d287e2f88ee693f3032c0b083631b1e072a3e2c7c5018926b611f909a931700cc03f498581c2043a4c0d3811be92566070813c92ab0c9c0c4437d83260df24a8c44908d125360aa84ca928b0de421e83b8926700cc0314915815a030423443058892446a16ac2d506091c26016802b0e1124462fd8572921f1b4429b49058a8e16ec2ba42b583f20ad41fb48ff86fe2b52475c4470a21239e02b805905f10bde17c82f700ae35c2470c2bd0469235618f84df09c6113c1bf81d12295153646a86290a992356837868091a30af49c848538cca214a110c0510441225e32a84df09c60e1c56a42f785ee0be40cf810e910f1074777486389424cc47408d7690b301748a580eb005d1c5e2c3858325c105f60d2807101b2287a0a7c1a5029d05ee0be817a845f0de421e805b00da066438b94bb045e5114a2583f3294a04e4042484b82e2054241ac1fd046520ce01a80df02b6033c09e8b2100c520ae2218834901310f41bc83b6900b037c0c8813c90070f442068db28faf143c0cb88328e3703ac1864683812e0064201459d806a1c6a200c0d70892107404b80190801155e2ab8784817b083c42340a591fe24bc05280bd139e1a0c24f867d024e04a417e89e71bbe20843dc89b51e0a03f4443866f064e16744a289ad13ce20148be459d9bbe20843dc8d77071211cc3ad865f0d522e3c4298db1040a083c29c859c8d07127c4978ddf10421d6c02f8f79040a0eca05eca11014a12fc76a40a5817a02944f3805d139e04b40dd8683142206f477689650592200c38ed16309324aba341c9cf13ce12a46ef88290fce145a2adc5ef112d02f64e788ff01ee02944f3801d0022200c4da81091e0a1f043df87631052273c05e80b90a1202eca4a89450646377c50881bd1dda20141a58e930296196418b40a593ce200c052449789d6052c1918808814b125c0de80a4892f273c24b80a5814a284224bc679125e014c4c084bf1406017c02e8ba527910296052871d11aa125c27989e70cd6192432587d712a2241478f82050d0620843dc82cf1e3e427c4a680fd1aee218c1c48e9312661aa442585e30ab615e44ac47d793ce255427a89508e3b1c7433580a50fae24bc167909f01ee06ec33e805d1e791f5e335868310561e2c4e2471d892e13cc4f3864b119a4cfc410882910561dbc3f3878b11ce13d4475871d065e23447498859037e145a38ec71d1d2613ac46884df05aa243a38ed3bb10b1125e4f3866b0d0620a43f387d710421ee4052849711c219f402e871d1e09125e4f3866b0fae029434188290fce244407b867d00ba125a488c68310421ee4782909f059e24423ebc9e7014a19ac34188290fce19f402e88e7122a0b3c84f871d81ee125e28981bb1e79089e029896e814b089c05284968aaf1dbc24e4497892e279c113866b22f9134e07e88ec893b0b441824497939e127424b89e7044e12a447f865f0cd619246ef88210eb61ee426989450d520b445c7877b040a26d46bb8db10712155c2cec5e30af227e2269c22713ce12a46ef88210f72201427988ff0c963a4c44384d31e0a26d2269c0fd1369127647f89e7044e19f433589cf0952014c6ef8981103e1d9433d892f059e0be47c5805d0476083c11e89f90b7a3e3a24dc47309350df606781c30df6018a113ca11037a1274369871d0d1612fc402863d0c9626042ce84df1746134c8aa822713160df41e393108b3b1924364859d09d2134c2b98227130a262c1be93108e3b3b5405c801d00221c7417d8d41170e1f5a5d2c05f0932124c501822924dd2e8e3ae80b9003a237c3678327029d2e1e0eb810896ff1aa416886e496ef3f5c2c3900c961311cc9e8867e93cb0b5419782f6936302944d884a113c9044601d81108ba3024c2e846e18daa1b824e5c5fd139520be066882e905b1b4441648138196204a28fc4eb0a3d27662fd8b088ba71ab44ec428787ba0a1a219c6a50ba510c621986c908612dc60c989f696df03f4a4a4b6d81b251ea5b1d3b129292d762f285ef19452d36044829c967f01bc03a8436965301c403a84e2917b0c2481688bd209d2c9e19180b3016a0d2c6264005819a0012590d40b0df12c6619381df1bcd2c4623a848a961f101c0534b098a9608542ba4201840209b257cc149020a062a47bc8f718812bb6925823b201109fe129827e95771e4c55d872495d31aa43528c18866f4a1419b91f484cb39b41324a7980ea) (ReplayFast.packedGroup 6 0x1a9c33191708fe717f43f9441f883e4292425c0e5109530260698c08999b0c9c1b64cbb99764a1c13a9208997709e413991f8996f107c9d24a678a3a299a4ddc449137532ce28d936c96eb11a45ba846d195f17f446e49bb87ba26ea604c2a72871282606c844d14112dd623484ed08d92b1e0cb937694cf113c5334a15805208ca507c0d100c51f6e067806289f3124441584f90fb61e62504c3e11b2106ce0d98114940f065415287a09403113428d850889ab113c26a4305882e0c120f3c32303cd27f61948089031927d698683c72089277661d8c17065e2fb24decbeb186e0cbc60a49ad95722a841978aaa92c319a42e6495782f224ea4a4cf371e2a161c73c4943892a140a40ec0c9103924ee0238108925b013c08442f38cd2005c179491b8a062186333891b10c212842548b5e90c3246c33388611975246e3348667123632ec252820f1a1d246e3348667094212a45ba48fd892a12446f548c79bc23c346e08cb30a05227644e85830b0a3c6244ece7d0b0239aa430c4a516f1214600683b6847b08f490b92590476405a11ec851048608f47e14851a3ce09247eb4801897a1a623e2c7c510023d1c1208f429003090c125908a8f8b42d44d68f588c2b116440045078a0e135c062461393ba185412a861313ba185412a8fc08dd32f1c602832f184d1b9e6048bd5065e30aa30ac9dd048e092411e8fd48c2709047de460f897a1402110c3a9005a0882305c017005a0ea21b2c66f06c914a623984a5090d139607e9134803716d400d44d7816e02cc03a8071158d0a6e03780730d7a1b0414d431d8bfa4d7212bc3f70b2d01ee32686570b29008e2f893348037008c50a801b016602dc05480b50f8a01ec009802506960c746828256863b02d4059801b016e02a43e285a1063a333443085a9141e281a18ec24b0486006c05980b7015202d43e28075004a01c42d0831d09ca4d1430a8a0724921604920431d80f6006c05980b7015202d43e28243063a0d2c03a807300e2135c8c8923b2472132449d8957065e246a26bc07b003602cc05b80a9016a1f14121831d283601c41a58df300aa01d4037806509ae46648cb9069225a465421f83cd0192126415586e91011135ea0d807b016a02cc1a58243003602dc05487c500ea252492f914924ba132424c89bc863b02d4059834b00e601c491e92611292466a03dc5a100f6227443e860e80f7006c05980b7015202d43e28013004a01ec12bc21904ab090c125824923c901ee037801300e60094149807b043d07262fc81c9073a2cfa118c585207908be3ad8f7880f701bc03985fb13f9008e03d8023016a02cc03980710b420d2c18586130c9a182c500407b804602d401285a107ee02d4059807300e2135c185402393ea01d4037806500e601c42d08023195e21444968a0912c208c418e941b128632dc1978f971fda3d2c80f8ff71f0209541298257019a10f41bc819901c208bc3a686e707de1ccc03d813c863b02d40398071063214a43658ce0846327d450486a512c224b405a8073004a01c42d08a01046234cc69a8943063a0c6468288fd0cae1b2c46385750bd608147b44d35996e0cbc2c28fd89a6735a42c28d4e995f27d46998a070c2702d405b8615004a08c43098cae9a6702dc05a86111b4132de03980711fde32dc7cd46138b0a184a670c1b922a5008e037807319c2008c2fd8325053127fe308859893fb0c8414c49f593fa27d226bc64d09ad14a62cc807300e20c74294904093fb02dc05a80b3003602a43e289ff0b42283c4fe486180ea01c4325886109ce138a4ffc67913fb281c2d189fc8c2702d405b861313fd2526180894893ff02d4012823100ea3f7c0398d331fce16044ff4d339fa617647f34a0f816e02d45074d2f82ba071268bc0b701661422670c07300e23382682c07300e20c8418c4ce1863e0c624fac5b113e9333605b80b30a1532de180901c995f40f42c18fdc995717e47414c57805a00ac16f4b818bf215ca5b2c6a50bd21fa2208c5e708212cde2d98c56829b0c840a6826118a90536017814d229519765af8393169d140e28186670cba2d945a9465d996e2cdc24186690cce1974674820f0cd2199c66b8ce88cbb140c257865c966f19a43338b81195d299e26c937a9133034475945038a06226408e8d33166e076465b8a6709063334107938896eb083c6624a67966e140c0ec8a67196e2dd25c0ccab19c2153244cc50303c2199c17e889896eb345c5dd4b698ce246147bc4899893e226259bc50303c2127c07b8667166e0bf40984b378a0632dc333811d16a62da424184b11da62cdc77183dd1dbd2d964358b6495232e041068a90951b2dd41068a8c8a07140c5b54baf80a235ec1d44503893e03dc09685031e2e2eba579c20f04162bca281c5031a0a120c5338ccd0ce2083c2f69352946f083c66b45039a0a03f424f80f7025a04d436286c71e2e140c51b4d238c6e0b8268fc0630df6072a682ccb719c2341268bc6710d0220843ad8ce11ef134165a986691956199c2a68cae9a030db417e4cf18cd2199c2e54ce18cd232ac1078b52997719a465d820f16ad335e2f685650fea1d8c74693888a9b17b42a64405880a20224a8c41d01ae2542669c1df0a6132a62138dfc974b14ec8c1465d8cd2199c32e8ca919c2336c24185ed174a337a533c66714cd)) (q (ReplayFast.packedGroup 6 0x83c41d401180be13bc19385b50daa1d7405d80ab0022007c33486cf0bf617e44498099124a099c1628b19125e203c49185bd197500760ac801d002204240e5c05f097623ba0e3c1cb013a071a172c2e510422f2450842e580be12ec4778011003a0424277832701ee1b543ae875b0c4a23e416782e521a2083c4618e3313e5189602f88ef01ee1ee44da8529139d14663128518866b11cc19a45a3897a168a691d2490476401a501c0fd0ac124be336892e93c3180c5c449658fda1d6c691860c80bf017c76a492f8bca180c732405f80be26d238ecf7d22ed06f619481bc80bf259402f41bd812617f414e4079865217ec2ff405f939e24bc03c805f00ba0bf425f81bd07621c745018229228a1254920471d80be004400f9001248a08ec121920713c24b020dec05d13ce06f4250871c934312648b14993813a018a4b2c2c912c925b69f589848c3317cc4c945a380ba04cc0ec8eee8957168c25884ab1341168e4b784a512d902e633c869c80f302ec4b280b900be01741a5892f059201e22bfc5e50c0618622aecf7d22e9153e29d85a30ab9076e0ed854e8137013c2bf407b8cae193432986590b36026c03d4b49a3f61a5c9034af3873a2e0230dcd2f05c618cc31c8d948af727ac237861a8aef17042bd85c10d3219242bb4a8d95e62a3246fc8df16b20e345a4400582ba00121a9c5b106a53e3600480a69f17111c220932484e309c484143a587520e942fc91529f0f064c0cf91da9f0b019c0369072862b0c8418a4eb18cde3ac27c0c49509264ac27becf7d0932124c97d4f7da5fa12549804f7b80b61114a1b4f7188fe3dc27b9c1d909de36c27b8c47d005d03d632a80f49ed34a4c24a915a9ecf125496d40e981d210627b2c537035614b26b8cd71014d3d6620c892d0af13d2e024821e9e8f1aa460d425b83de0aa412d4f438cca03f47b6470f80e61c3a7a0c49313092a2605680c108d929265448a489e7f13d462e4f3da87a19fa108c20d04211c5e979871724b13cee5b584a516c13ce627384fd09c13cde222897a8b9b01442e64ea580d60a84a1c4d8999a63a94404424f9b12093a79ac491092645ca70fc1b1089e1bd40158e1e9e3b024c2fe8efe9e3317b478643a1841e16c41d04f118bde1d9a1aac13706a93c362d8855e9e0f4624a134da9865e36a44f24b158cc22c526d3c65f1b4d3bee2de91528aaf151c6b443558aae0d52097c2fd025d3bde2f28b889ddf004400e8eee82c704742984139827203f40b14eeb9dd61d0a779ca4301fa2f1a777c10902613bb603484c9087e13da775d42313092a265448a4e95c34e74496432b95c22c9207ac0f506553b7e1648c4085ab0cbc16a4a89865e290a168c2d1041e2a2263cc5e518f12d8e066823682c72d8c0b14ecf84da0a4a75ed18905c93ade6638f7314f53ac63388bd4988f19dc5f849fd832227f2419c19110651bee01c86fa940306dc5004c25864e440213fc5eb04fd095612a8c4684471ab41114b4d80d630922e1c0290b852a2e1938b4c8aa31ab4545408b8aa2022a002c19b00093abe11f937499a710f48424caf8daa334a614c4ed195d2aeea048aba964f03446144933819224ca443c449110d181e228860690571244415480582b62012013c027164d3aa60d693de9d07191c327859b03d532a606b8ca8850f07cc14343358cc60cd2311c6a70c452a262f38a888c5b199431645598d4e1562697c6631e81170e00a85c295171ae45454b138bea2c4a382c5f50e092c9e0098b268c0313b430044db89b63c7254bcf3913ed27f60658d2e930b06644c2498b84e6262a132c311015a02bc54b826501ca27f2713c1af1e490ae615c8e2693eb3a0c4fa83cb078640aa741d31926060f4481a4e81857608d24c9c393095e264a6aacd550d091cbe239872e8ed306fc3b44e7f801e39f62fe897c9cef197c3f444c78cf236844d484c722a539b62df887c9b6f17bc30c45958a8e26a46db85949cd7076427784bd121d399e19383709ccb46ac3404e4189de4ed21acc0f706b1334e2778cd297eb12c45fa4e3d8bfa395271bc5f1102938ce33490249c5f16fc86e416381fa058a711cd2b0c0634b2709c4e90bf20ff41cd84369c2311342364e0b984e03f45274e0980fa4d2c1424e0380d651425fdc52b17f5380602783a893d716a44f54dfd841e3e9c3064dfb8cc639fa6fcc6711b73197c6dc455f841e199440d86b10fe21d8c691855e9be712a46ef4d39894234e26f8c3e108c9142e285814b069936360c981c487430b441d04aa78d4a2a9a59dc59311c12cce03b8273066d237e59d87cb96660e4c59a47c9809e3632218c43909d2384c21844b58daa237a050c4b50f921f2c9ff8743076e028c05081c4983b0cbc60e46fb87a21f5c37d87da9bd7037c2ce4de5887e3cd26eec0c126fd37660c48047030d375e02680490315374640a862f0ab937362f985e91a49054607281509b83011c04b4caf8c7a191c6574561841e15841734db38cca4d82584c6770b6612945844db18652061a2b0c9030ac1367e2f68b369b3717bca074d91889210747344cbb997642d484382712151363e35e86cb06d135ee2f68d109ae32f149e9427d84fa0b8638682e09ad317ec2bc4d4f894a34e26a2c105137134e62398393090934d60db85089a6717f40074d0f886e025606b809499c3) (q (ReplayFast.packedGroup 6 0xa5c62680d50b1237e41c681ca81ab300c0a58cb480c3390429486710b6a1a04410875b13e620a43f380d500c20404649899b1682070435386a909523232080c5ef020107062fd86710b6a1a04410875b13e620a43f387b90ede0ca42578b8916d2081464782e50382301c66a89c90a25070623982d91aed040606a80610bf619c429485b50d02207c3b288210f7239040808cdf11a612946bb8c63071221a45c48d1316d242fc4f282051f4a303c2bc84eb0296225a080c5fb0cd219c42da868110421ee4720867d095e2e245b490bf0b12081435183890af219543248547106a0bf4730823b1ab9018606a86710b6a1a0441087b902b2390432f8365133232646438b41132e11cc6bb83950716070435785550aa60404030877a838319c42da868110421ee46498f0501ee2e24649899b193219c42da868110521f9c85f85590d520704254c51318010d9606a86710b6a1a0441487e710421ee47208787095e18644f88ce71e0a03dc25483af06c91e1e66f8d4f1a1912a653c8513148903562948e41197a32b42548c7901a914462f78db70a2e144431088eb054e065c9fc45299c8230fa172c4af08ea1e1c16cc853071214e42bc42d7a84e043407b82e480c30b6416b806082031ee4338865f08e614a43bd82d902012aa65a98b35076a2d6a300ce8516a612a45ab45eb8d4a17aa0c1c5e50fd104be27781d9097604bc78b818703061b0430085310a6e06d43c0801502291bb62da86ed21a22aa27a5c20f1ef12dfe2f28b7e9e4b15bc3c446ed8ce23de4376823916712abe1628aae9e370f842e54e418bca374635293f29b2b08fc9474cfd8f1223bc3f94b7f8d4a21c2543c20f041a2a1a0e0c5b519f233f40e08c8c8bd717ac3f445a3817e168a401c0c910052d963328b6490af19945bf40a590ae02920e0c4af03811896278862483b70c940ed4c478cde311a4c5c0c91315230e2a488c2835f1b54720405f835e017a2a7c5ed0a9d02ee27580ba8b8700ac2e145518d6e15422a4c5491b2934160348f84965319846e844078986101a46acb2911a920063688800900700fc40144c78b76131a503c0d3140d13e622184f89747113c5d14859a27e2162445c6a911150536682814c80bb19cc02e4be98bda17945f44aa9865e2aa2492c64b12493bfe00c8091009e3bfa1c1c38312613bbe7588db89dab077c2778b1901ca2552172c38905c9144e2759061017606ec046851309e602920a2c0ad02893af635e86c10529394e0998e5303653a7625d86d52935154e25284730aa53a4e36a81e10c013a162578f509ca704d4071813298ab31542578fc480f7191403d4e279eea3ea2708c47528512f065ef84af1781383e5f284af178d242618f89089c1b1a945f74df381860fda1a6c34d136116266f985889c1317942f88abe9be718c42424ddf8d521a945544dcb865238ca6cac39b170131e62f78c78831b0124026818c959717c42f78aca9b0f13bc36a93a69b0717ec46e4d298bca17c45824c9f8bca17bc64f4ce58d4a34a265dc39d08ba0f8a2cac90b19760f6c8a986c90d7a16542994cbba2a61b2435e85950a6132c605780c308d532ae78d8e1098d32aec0534b41895e2d02602c6a91809315666084a91961008632b80210ae9078e05880c103c531467428c14983b139c367421d805a006410e4c1399ca342c7828cc294f31aa453c4145839e0c9c27581451bb202644aa404b8096063226ec4dd0d8a196a5f9c2b3054e4a7a5dec2951e960a622fbc5f71c112db62f78c4c96131a946924a798d4a304a508c47301fa3af4243490983a224224f9c0f711da2e224f3c475091252524f1c4ed0a6d273e19489c5812613c40c449b59b3e2d0a4d8c6d503be3332172c4f105c9261e4c38b97130e30745f9498797fe0cbc5d5497f8cc2460a4bcc0af1b9525be057936a92d314ec6fe492fa2b645041228f7e92530d1c4aa49258caa167a387c66f1b710046008870e924700447b840f5802203d2490c0111c4d246600893f0829b00440a645078022141a48ac011177924260088c5491f300445b648d5802223520bec01102f9075600881d491df004453c41d180220742043c011010d115e008845691b3004489c48cd8022452a461c01119552176008885c916f004445b48a380223c92449c0111c1d21960088e5285e30044178485f8022361a062c011018920ee0089346805f0044017480fa226446424c90d28ff31ffc3fc475d837e2712393c815275e18ae7bc82050379189671e808a8673081419c45a38022030448a891884a3094444845899f2218ac83242778bfa3bd20e0c3930c3218a43158277038112ae107853b059e3eac6c142e58652024c2e8818b07da43aa133c5ed03963c32113c4af10e1072e3528c70831f31440c78c6881770c8c74e40a580221c9c74982611ee1017e18881528023017c00882fb0022168c052405d8a821622029c6d5064e510a008c01112fe017400884ab00a6261c4b78ddf10421ee43ad805300be078436a875d11b224247ae90d110ca228c19384ef1c6625e46a78b091c1a25a202ec01100be01744f381cb136213040298df3130e208423987b9090e03dc05d812c8397004411340bb83ae278a055c0fd1f39007e11c8d5080230044052401d9c5608fc718401185ca24a400e885f0022248449488cd0396) (ReplayFast.packedGroup 6 0x2940308a0b021a274c410881f0eca0e646c382f91ad214e42a383570ce2197c2578fa5156e125a17cc0a50ce20d5c052822700c20c2c2fd8669153e282c33889d3103e1d941cc8d87021a127c167867d095e129417c8efb12390be603083890ce2274c40f876510421ee424b847503ae122c07b812d02160be41148cdc821b0c2c0868d690a8e14e42da86710cfe209c3fd88210ffe02942fd8227065238841cf8c810b150e7e2da86710cfe208432f8a9f059e0c2c0868d690a721dec2a380a508ea0e7c6468abb1915125e67c8abb19ed04360528671021a0d5e63c8cbf23c504361c480a50b6a19c433f88210f7235dc0868c7f071216d4338867f10421ee4242863106ad0e7e33883568733029c1968b3927ee1e4a052c30b044e19c42da867d0cbe1a04411839900c2029457488150bca17bc652429b8bde3002052c4eb0bf62a2c19483650536052c0528ed121c2026c49188d48733089c27586ab0bf619a446e806086172a7c33888f30616377c56693f286172a7c33888f3044e003c030830b093e1ab43348d87029a32bc22a8a9f0ce216d4340881f0eca2bc44d8832d16721c2c56883ef16150c2e334822700c2003c3568d87029a2b3454f85b5181e2b0c85f414d801e077c277832702962fe46ec8edb00a6125c0d740a589d6170c26b814b112e35a41cf839910ba02940a688d904c206dc19f830a882b08a4665438181fa233c460867e844f16d445782e5044e38341c08db90cde2eea1c0ce0d05ca0e042da8415098b2cac6dc441581fa369a1c0ce0d05ca16d432f8a41144e28cc1c08a19102a36e41058fda8703018433483250bf62d5c51c847507de0e042628a3e870317ec2a38efb1ad228c41c484b12189089e45782e50b6a089c5e186a502010b962f282e4844f0e0445785b5082a2c6c4268226882b03f47af8da70d4a2f821c0c8af00c216d433e8a41146628ec2f284af0d0a10544108827064a17ec3d786ef070215fc77d8a3e915f16d432f86710d02208c4578c7907e22052457c5b50ce21a04410875b153e134c52c8a9f0b6a19c434088210eb6134c03088e70daa208c16786690cbe43dc6e88a23064a17ec4578c4d14d5239e2da867111ce31e41f88db891cf16d4338868110421d6c54f84d311ce29662f285ef14b1239e54f85b50ce21a04410875b09a6296c54f85b50ce21a04410875b09a60b3c40f876511ce20a43f388270dde208c030834f0cbe41fc538888115312a7e5c485e50b6a19c44268db8891303f424484d2953312bc2884a858bde1882316cb7f171117ae2de890a882b2b3432f8685104210543168a9f16ca2a6220aca850bd62e221c0c29d052a01dc15a84150702184a607c6711e924342316c20b0c59301e9099013048a4a5a601c4b107e237e45e34bc18dce261c1da89dc8bbf04d409881a70229162e4758c790bbe2f0c2c58cc896b72aec5504b578daa22ba5a0c5e522052cd6258810c95db2bb49064a9783422a5a21cc4570871214e1648852944317c45104ab788ea1dea336c8710cda36e23fcc3ef0ff1214e1628ab681eb195c07a420d841a214a3fcc5dd0ff227aa55dcbc91f5a27aa552c83b0a6d29e611a8612948b04540964a21858a399245ec4f11e3921d62f28874831f22f40c749f3a1663d5411f909693e34a04828823f2585279667984a5199d19b633686711781270e1ee85368fbf27944e187de93cb4bd480d83cb25ed27264228d4093870f441e1901c9337078c6e94997822a04aa4b9c0c31df91f9635587e491d7316c66747298e52345245ec8bd198a0e341c88c9a917b0e3c1c88c7a915f1aac60e48538cc23ca23efd023078e4bea3dbd4a719fd1cb63018d208e53340c27a8cee8b0b346c68484f519e90f4e0c8819309964f7439643c9889611a203ec07d0e510c262c283c907a5097645e8309115e09722c2c3d326220f44824458380560ea21e9d30d208a0f4c99440b98da602e2254c9c3095116062c085830b0a4b8a2c0d24f0b02496a118c2311fba16047f34787a82a0db2376ce471e1e3f3411f92068463160c11842218ade08821b5ce5306d51a8ea338a89279e11b2315cfc91fa217647df4619857e51aa2c4cc5f1e7e319a2accabb06d10976184825c8aab112c2984553a5b642dc80844a989524b4a2a7c7df0f6d14d62dd887c8a532f14a4185348a27144c62c8c4f0942318a289c5131442128c66f451392e632f2254d013078e4b721cac39104062a921c5cf4f0a9d0d9635584eb1c650b962f78bb485ab17c46dc406185aa01845f742d98bca12c443842d58b6a1a942f28eee852f0b1413f41c19d621a02080ce0f10e101867208b890b6a2da41058e4117120b3c2da867100c236bc0808a2301fa2b6a080ce411712018408086710b6a07043408821103e1d6c3b286ed0ce216d41678daf01ee07648308e21215e37e20e0cab5025f19c44794101820239040308b890ce216d434088210eb6207c3b286ed21a22ad2080ce4100c22e2433885b50d0220843ad800f21a22bdc5118f5f15b501ce039806f053101860308e410ce216d45c482cf1b5e3a8c54040d58c6a122a030ce410ce216d434088210eb601843158b8880c3390465285ef00c2390429486710b6a1a04410875b13e63dcc33885b50d0220843b7813705aa39043ad89f30f72208c33e865f025e)))) (q (q (ReplayFast.packedGroup 6 0x22f210bc1d900be024c27883290cd200ac2a4839b1c26174422484db0e26085c0ec86d689b71ab43fe81230ba9085e2e08dd31e4a06f2042cac30379017e0eb8329012613c42fd805f05f63bd4369855880bf024c0de87f313720ca44e280e51586384c10b82150fa215bc2e884db0ad219a42fd805f1bee26e419489c501ca224437a867b0cb60c4c62b405f8ba20ca44e289b901ca1e2422484f101260564205826f0b9215f444886070dea361c5ba8a8905a6031c02f833b022a0ad435b891d186227cc4f88067010a2fcc380883f0b12111c3ef8a33032a1e8241fd31f209a3cdc98a46f58d5a381437a47d18fa21fce03a80a9016e39cc3f985d1073a11b23e8c1d714150d66130808a86ab199435485ef1e2234c4358945b03760d62128c35501ee52543ac945b04a235fa1aac4f101260ca44dc818b03760d5230dc6630c350d663b1835888af115c3f9439f8be20e7a06ac7bf01a90e7e868820b0ebe1c0c1cf476b882e0e8a38fc0cf1abd1c760678d1e8b9f19a42bc86b50cb515762b783a289f717942f78c448997164c46843d38e3a15721aecb4f04162b3a199c491078620ac3cc87cd096d0c0601980c91bca22d404042b18cc20cca0f7c18d0431016602c8b87160101661078a90800b175418080190d5a00ac01684fb00b23a0c30c8bad1bfe173c05381410dea1e5c47784cb0efe055c3c983c312a21e8c3928a09000a1d1a02cc4fb0efa1024158805906021ab401687930e3e029c175834513560d74220814104461d1ca2a81ef0bb21dac1e9826f1c051c7e204864f0c8e0064015802d11de1e5c2cf81570efe185c1e1871f107e1e8a27dc0190d5600ac01694b3282a0fdc0a087930fa2173c05380bf01860af4a0b88ef0dea39a4204879702ae1dfc265840b00b611144a8819b21f21c92180c6b90d561acc3568373005600b45828301296608cc59d941507ee05046d1857d08121e4c7c685cf017e1e5c0359417130e1bd40ab8f7b0f0e132c9b28e748603175435c86b30d5a00ac016877d161218645d68dff0b9e050437a898709960db4180811d09f62e32584c64f0c8e10242cf836e960b193c323871f160a3a0c204859706dd2c161fb8793057a185c20448398cbe20e48f14adb8cf2441a043c25f04c231940438cfc95af1ac47e38db8943319e450c48ad8b520b1411488ad21a10a062d482808e1b0b143864a218b6a2882564c5b516d1229e31b860c8e1b082c13fc27f0e1a229a559c2c9058a2aca561c217042a00ba55dca3f255d2ade02d806d087a50e2543ca87165a082c5594aaf95ae082c5ac4a9f80de01d421a4a99a01e40542648f948f6f161426287b719d52a2e2db862094d717bc6974a5b868a029a52cc6651ed91e064f58ca311d916362d2853b0b190a46024878117a60a449b34851819a3a92221c72127fe126422188510309294695f8a3f9f024594248915e8e3b3cd438e4a3b85922aba51cc6ad068a173c5e08796946747748f083c71f6d28c615a82928b0700542c14a27a49e110c92b42a980b20aa2109c6610425288e73d8298943316ec34d4a119a1e1192154c1ef0552380a505c5491a8a248a4e1c3290bfa024c2788ac8925343842a5492393b200bc10b88c28a9717ec2a582150af123ce35584e904ed212607e884891cf1794692458b8d4e13d42c545639d6a158a46acec71d863b9a02ec5a700b9233e27885f915911c4e2788712918329ec5c180fd198d0e561078394915f11bc7c846359f2218d44bf489787222d1228cc4e709fa3d5c79c405d80ba15fa04ac049012911be317863103963fac2d7851880bb11bc02e486b96f221ac5af4857994e0e4c6684213962a4e1c5d28b8904262c12411c4af16c11ffe1308bd88f0717b4310477b8a5e10623aac75b0ede0d62047c4f1011e29423a7d28f241a0914804470b828e4e5235bc129024e26e22fac147020a061a2f9c425084e15446c3449d805a35221acd49506b212722d1c1b10b4516b610d83a4841b17d410643a98cc217b440a425b8e9e096a048c091075113162d684c48bcf0b3c50844c58be613142f38b36898b17cc2f386a5098917ce6cf8b888b7b288c1c08ada8b6708a45be45958726122a29bc6b30d6e1aac280853708ba04ec053845b28c9162e2f78c0c8aab1a9c6de44dd833a3bb2203c40b080d12ae35584dc8743199425542658bda0e8202fc26500bd1536107854c89af0b142fb43a5874a367c0528497993a37345848e1d23c50f7e70b8bf8874b02945c185b316a22d841c985f31e763552097cb8317d604bc581439f858a0a121cccc5712e10d9619387e486af0ca41b242f985f2129463c404b820e012a1a6c5550a6d0c2e3528cf285f317942f78c86844f11cc42b414d9c162cc20a2c0e71eb104360ef84ef1daa24a2080c3df1385029605282e5021a16d47068100821b089c030866909de1b5408681450bf6237472a8a0b014e18642ea87550f2608e43c14145959a0294113806103be38342da81451b7219ac82f85bd0b290436052822700c20c9c3348b570bc638342da810d1b7205142f5905e828b21c46018baa821b089c03083270daa0d940a2866916ae05342f186ab03be029470685b50ada043458c804f1b7219ac82f87090b2a0e9214dc5e5053504369d280af0699029654f82cf0ce2089c334830b0bf6) (ReplayFast.packedGroup 6 0x1bfc20589850fb636248c991c3098606944254193889600e4927801b00ae020c067819306fa504c4bd86f70b0208b43d08a01053e492c062833103623cb48c942b9821e493401c815d07820564401908d02f205c48e1919312da1f6a087d25302ba0f041ed92551fae493c0879147092a0c0492882a1101242343cc8ca9271e05c415c43019fae493c92a9147092a11041cd410fa4a6020c087841706c5043e928815d24a6045c9278fd707b649541e0810f1952423415084910601043e0ae9253022e470c92792511fae0f6c92a83c102b2043c180c9c924ad043e248841b0fad00369ff8721076e0034087415d8666057409291c282bb020c1998fd7019e0c049268039074e046c8a3819324a6493c441806318ba1bdc24c822d0f1a495c437840b1b8e183c0d884c323262564669815d24a2107484643a789820cce92a891d074e495c33e92550602493420483332385102608b8fd7228e0f442498c5c86670c04926850f0666493a180d24f060249542a49257092210222a4c301074f494c2258dc70dbe2112180d24f0a92494c20b925106f2109c84684250846102c08d91471fae13041d3804f1cbe398c2ac9257093231741e692590d221b3c084815902e60c048c94559a4a6020c9b6454988ca494a26dcfd7084e423420b925105420f3492c843d06f2136c6b383be89b73f5c06480330816013c3ca944b010205640ae891f232511062138417211a0ba4928441ba82220221d3c583074e038c8a3924f1cbe398c20d925509823f5c22080e70ace15ac11e44418d1649641e6836f86de07ac92d441b892a102662e83cb1fad0e9e72f8e630a8e039c33c891d1e990e6e0418363889211aa197c44b08d50ba61e582a0857326148c942a987961254150c40512650a1e24a8c5c84f7181492d421d8ade0eca0e4c443249d054607681148227057426181512325044608b9146818f1b8c49940838106494a056c56f175d020e0638e5f1cc6035c06c923f211a470c7eb806700660154056925b0106091403191e707820aa413d8eaf0596493c44181c90ade0a1ca2592370ed60a84928843d2975020e056925b1fae03648e180d7211a48fc06386f70df21b8ca25821d0552044487882b907823f5c02a803300ce493c4418a27079a013c503885124b2492c91b808323ce20bc089840b02b205749ce93692325020e2ae856f08160d24137808285733f5c13d92550066146c9278883079a013c92c8df1081620bc04191e704de09cc2b78349246d0aa610b925504f70f2c927421da47e035c8468fd7015a496c37c944b043a397473086150b42366a10ec81d105e09bc139821d23cd044637c944b02c20444409898b23ce09bc10ec2b9246d085e0cb819524ae280492540ad9fae035c8468033018e02b44418063249e111410e9257247e0a9c7eb805501ae423403380d92386031c37b82170f4206448c9421d81b2470c0cb80d7211a3f5c223923f015a015439a86e3110624cc7eb42178df2512c37b80ad249a48fc1538fd700aa035c846803300ce03648e180c7042e281c3d0924b0326451c075821d081a494426c871b1d5205644c5825b862248da10ec083010209cc0ac9369246d085e222924e815b48fc1538fd700aa035c846803300ce03648e180c7249e111410b925507961f6c37b87a10326451c06c80ad0835085e9278445247e0a9c7eb805501ae423403380d92386031c1ed82172976512c1d981c980a200cc757856f0392087413780830816157210bc0d9238606440c9919304033c5c8a341c9874e3804205836321e10526334871282630cbc12841058d2e4aba079c21b2411021e33c8698810b128c82c40098c9e17ec0048573010a021a078c8170531021e0438c6880131ab402f840b04de00244af80f1042a15bc14489ab175a0ba43cb94330efe25343c987250812111401f8c0b16c503c635c86530c9e191c32885fb0b9e021414e4087882e055a042c42702ad002635c86eb0d7217ec14c856f0d56017c205826f010a055c9f29365014e1dfc4a6814105d61eaca42800906ee37949e9877d0f52176412d408580be09bc0ab93e5014e25340a087930e8e0baca42819101a6102400485d908820aa43be405f8cd20ca40498085138a017c73e831d119e174c05f826d1121017e448805f0d6602144dc8329138a039403880930cd206f4561839b1c2617444b883131c0a3c8202fc08513720ca44e280e500e2017c32489cb1122021c4618d690d0e0e6c017826103f2385c03088f705fa2bb2043c891010a26e419489c501ca01c40498ac30736384c2e880871c0a0d1a043c08513720ca44e280e500e22b0c2a486870126384c448805f0286021c36b4085812613c419485fb01e21e2413d8a9f073602140c581bd1586051c0a48e97112102162fd80f10f120e6c2788a9f020a0212078c1d901e6085c2ac821703b203cc078892281e713c40e440f1842e136c0e6805f012613c419485fb0cd204140c580eb028e03cc0a480f1053a288c45e8505014e15ac389865b04021a2409844db842e1624100c1d909e2072404983290bf6048c0c581bd1586136c0a48147117a0e746e980c3040222422c4c2170b12076427881c901260ca449181050316052407588bd02620e74260458983b213c40e482170ab306f426dc09309e20ca42b78ac315f2)) (q (ReplayFast.packedGroup 6 0x289c24c81330449037e0c284990e561e6c6ce40a1a4a6006422483db026902761ed92528033006492b83ed1fae05ac01dc0d1247d006601d908d0032025e20e92528033025c00c8ad4812f23fc926844f007e43c4050919301be00ec84692550106025c0ac8d530e3208b473484c3027a02742ce8fd681c7148423540a1a4a600ec84680830892107405081590d050286041803b211a10742248683007642340719257083a112492a816d2386100c287803f21e20dcc1bf924d249e120c1e184910141038e26c8d908077495401f90f1010601dc01d80e32386032c0b0819124a6495c072919309b206c42828919249a120c084914702061434169410989b21c6c0848ea90646379c65840e581c603948e140e3a4aa00fc8788fd70192493c1e5893302f2464c0af8deb021e494c071924c82f30fb40bc925709b24d94929419187da05e67eb80c902d749449298fd7010605ac4dd861482d7495401f90f1006a49341e880630dee4ffc415924e82bb00fc87880350892494492783cb092210140314135882e034c5fd91c2821f00fc878815f01be1bdc37c822d2896043c09e4113807e43c48c9815f1fae0324041924d1bd6494c92a8449022314ac235410f807e43c40af8083033a066c92b924b089e22dc0d241099bde079c75440d39fae034c927803f21e2033c08486f70dfa1d14087815902c242342008ca909b2220c92b84430401043e224808308d6143428d81c5032e495a084c0cf007e43c401a84490106018c1e0846881a700fc878919301be056c0c88fd7006a033c06987430e821b8ca058063027a038c44140d3a49e3f5c067803f21e200d48c9819102b6127c22483ed01060714286846707820f6c0318833249a1bdc371911127fe1c8406989851b3a451c0da8a2681cb00fc878815b24aa03947eb40d3a47e0644041891901a6496c927819100d2016c2228c0881a70afc91f80d32495039601f90f124a6033c6f5924d0a0a493c26183cb1065038e261850481a7034c418406f826a00fe927810f01ca423401f806f228d00fe01f804702224954071924d0786125462e845d07c9039601f811124aa038c92683c3008e494c22e8109007e011c929845d01c6044492a924d078605747eb9251019210f44bd857d06dd00fe088925501c649341e1810f0106370484680e524a2103401f91471fae200c49982e90dee12443c6811724ae334c8e181b5022500fe0729251087a020c0878dc1211a038c926840d007e0dd408892550786011c28684951b3a1e543cc87910f9a0e5c26284b681cb020c0878dc1211a494c0889255008e14340ae9147092a03945138521238605ac186919282d73bac4fe415d82224954071924d0786043c7eb89330dee4ffc41592570e360572072c10f02224954071924d0786011c28684951b3a1e649c787cd130a12dc8c983a501ca1062084c287228d038e927811124aa3f5c1e5811124a63f5c0878ca9211a493c027925512661bdc390810901c603948a39193092a2612088d2530222493c023810f0a56146c8e1925702d6493408d84bd228e126426d8ae082d7011c29591c30a36495c7eb80cf249e0f1c01c80630dee110c08d9146822312ec023410f82224934087908d02f2470c0b891930322011c0ac850d1fae00e406781c50e861b8c44180628223043c8468179238605c48c9819102b2011c9298fd70a1a033c0e287450b5621cc2138e5f1cc60a24148923f246e289c5a6410fa4a605ac8c981730222470c7eb810f249a011c72f8e6304e649541ed82af084a0e8c2b68571047909ce06481590a1a020c92783cb12661be437e944b0e8a07143eb819524ae492c2258921034b48dc4c5923e82d704448e18fd70066032403b804709de05642868083026e27f40c487430e821b043719423289624cc04083c10816494c0b583c90a6105ae023851b24ae046c8a3924f01c20612088c10f249a0564023816b232604440cc92530a4214ac92b92551e821c8ca058959098613242829250821f043c099c0c91fad043e023810f24aa04cc8a3838902b214347eb92530a56470c6c687430dc6220c49941338542043e087914702663f5c0aed193008e14341e889330dfa1d144fe8117238504ce100810f893e043c2499257008e042c92985210265043e023815902ba1e64087924e82bb0564023850d271e1d144c28d8d232605ac8e1410f86ea0f0c01f850d10560eec1db880924a6495c2be80a3088a4944290925b2386210c91f827304d248da023c15d0782494c087924d008e06940ac833108161074846803f1fae0cce49980c91b550cc6929839b008d0c06300886a834b011c9298083034a10746e041a59fae05748469253008e11240d2815d0782494c0238449010611ac205881d04de34f20d2c3c1211a24cc37c944b0106479c235840b105e48fa023c1a5008e0a8608d925480df038c49d4047834a3f5c087924d24a20ddc929815d0782493c21e8047211a24cc20682a10dee12443c6925707e6112c0da8dc8808f49440ae9253249e10f4087924d010606947eb803900aa01b41e0806f008e05640bc81712386464c06787db0df6064437b92570f42112c0da82b9853e0312023c0470e620696928810f249a494c0ae83c10106451c30a83e124aa493c7eb849500720ae41508809211a1e643cd8dc1271e) (q (ReplayFast.packedGroup 6 0xede53f80fd19950e9e3698b53045222b40068ad3064a0da21cdc36902050e5e00683699d020da21cac0b9045200341bfc525180d0df602e8b8886f303dc1bc82290172177c014823300190de65918ef303cf0c9c0f381d71ca50be658e80fd1479027e04f830b06f20e9410282f90b6a197c3f488210d020894595409f894a0fc41bc82f9013d0de64f283790bca1a9404f43798b6a0de465686a50bca37e45dd437998aa12c462e8e9300c10dde1058ae286e70914907436fa25240421b1c39319ad0cfe33c8b5486670b2454243318a763d2c10785a5127d0cbe32f81838d4a060a04bc5e50b52025a186c0fd01ab083c173856101aa1d82174c6e70fbe317216bc4ef1b950b4e35e829c85833c1c47642b98d561bd2159c52514610abe19185f4855b1ab47bb419983322562153cb3f08710a8615f8528852317a448642878be23932110c051044109ee36884bd139214c2029c2fb00a509ce2dd890a83cf0bec0f3425b88161194975424f86461ab4312814918d500163558005161d08b62f482258cbe2b5a10bc6651c6e082c6c542118bca4fca100c2fb1431038e3dc876d01c5079e36993e08393199439341c5858a082c12790f6838717b42d8820f1eb615920dacdfd0c5e3c620d6c5ef151506ae88586972245069e7fa8697200906963ad8f4a834317b41ca419d9b023c541e38f00810f16ec043419789da38f2012c2b5279a0a52009c0250026250410c419383a201820c8c0fd0c3506161c68c5c82fb2b142ba41798e1e31720b5d29b2432091480c41619b2a40220aec5810e2d056e1088b0304162e0a09acd3b1a96246c6bc4133836e142a089c6691b05044618f825f067e0c62087c5f90d5619a402f800f1b0e0182081c2290019039687690fb04763dba071c47505ad037e1de8bec81bb406411f929a81a72ddc80c40cf8ff627aa063c5fb098d02862f88818813f16d4387409d8bda083c7868633108d025e30182c90af5020e2f285f115ed01c6030885280df172c021cd81007f393c01dc2451d89006e87390ff048a3d8a00cc415178d003600d91c3001a493c7eb80190796047c92a4019807e43c4021801924a2493c404879b0dfe00ec45d40438036470c00681a7249e010c92a849124ae020c927804324aa124492b801b2386148492940438036470c08f800c806b0c444d5400da28e493c00c9251007e43c47eb8035008600340378808801b010c01f90f11fae00348a380dd003249449278379087a006c8e1806d0782494c1e583cd24aa4964504925b00e2495c0d081850e461cac744879b07ea0efc304803b044901c600d89c72385010e0218fd7001a451c927801b2386126424a925724aa01c41e089c724a501c6929924f0036470c00c925126ca01c4261842719a6423406387a4808700fc8788fd7228e037400c9251249e10f400d91c3249a220c06f804324ae12540d592550a3a020e6e3925280e3006c8e1851d01060cba006c03f21e2451c06e801924a2493c21e801b2386020c2059253001a493444180df24ae112c071404380863674037c7990f364e3c37f899313ed00368a392530816493c006908d1fae0064928806f05524952037c01b00de470a006d14724a6102c00c9251249e10f400d91c3007e43c4654816d2326066491f8fd7006a0344006925500df0f6c6e1400d87961254031800d0ded006e929806f249e220c038803f21e201bc92680430036065c00c9251012e2adc37180631fad01c67eb806f249a006c927809f053e0064928843f12f615f46ed827a80df006c0cb803f21e201bc0389147013a2dc4a118743019e027c05040cf803601c48a3809d007e43c406e801924a210fc0cb806d012e089204ec499249d01c604e83c100de0064928801b087e065c0368e5f1fae015406780d3232601c40d680e524b2043c92a8103249e130c1bc8def1d52044438f8ab70a1a13d4a1a83bf0afa17243488e7f08c904460388083053e0314226925b05660ab412d924a821f033c02a801924a2006c21f819700da020c287815d05721c7a081d24f01a6464c081801924a202747eb80cf00aa0f04037801b087e065c036871f297614347448cd308161192081c1ad00e2020c14f80c5089a496c153923e81cb0f3492740d39fae033c01f90f100aa01bc00c9251003610fc0cb806d09922014399822d0e9a1cfc050c1c3058248fa04ec06f013a464c03880a1035a3f5c00c9251003610fc0cb803f21e2020c02a8035019e018c37b86fd27fe1e345638745053e0714062844d24b6493c1bc8809128a13d430483f88143006c01f90f1228e3f5c01a80cf00c6072437b409d80360064928803f21e21324087406f807e43c40ac81611952423200dc01b037601ba00dd25324ae006c0418cb2812f033c7eb401b813a0f0400c9251249e10f402d806d007e43c4041924d24a6112c1f08fd724b2033c4bd94130036160437b82170f420a7c06281b1036a464c8a3815b0325006604b908d01ca470c01f90f102c2494c050924d00860064069840b1fae220c1994097812e040c929410f90663f5a084c4d908a9040e07291c301a60062072c0190106039484692530892107408840e58142220c01f80a121e203948c9815f1fae493402183330816044a072c067003200fc878811f228e037453392570342494c0be829f249e) (ReplayFast.packedGroup 6 0x19c20b8891062622f44b886790d0e1f743e2406580be0194036806700d617448518d050712097c0a18457141a260c4fd85e51d5a14f42d78ee8817705cc01ac16f06520194034806700d613ac01a814b017634140c4906b04c2097c12785c303aa041c1ff938a849f13ac194814b03120fec0ea4035806a017c036806b13f625dc5064035806a267a0eec715120105be049816f02e705cc4f4416f82de024c27581dd0652199c034806d00d646c48cf828d0c0e1f948d091b70c2e469c34991b483bb221c6ee8ae682e7267c034806d00ce276c4e88e6f1c5a2baa0b7c09300d201b4035899f02de276c50685ef0c4505be4cf814b006b283403680671cde1eb43fb945b0bde01a403585e1060e251a008c011006a0ca412740859c0a3a5c1a3403580da019c03586ad0d561c1c01a8d9904b6369201ac7070ba61aac35680931e6600d413680a7018639a2008c6d100da019c03580110e0e52346cc8e9129164f9470f88ca8023061436e8365010a0ec425c84ef0da217fc008816f0a6207740b981b11e2604b20eec4ef0da212e42988323076207740bf8edb002a201c09641dd940a01a4033806b20d634143a9826906f105be2ff86d10cce01a4033817b02de41b446482c712cd00462ff8323140a13bc368866700d2019c035890f0a5a3d940ee817b02de41ac008875306f341dc834858720e10d962098085920212f4042824e82ef021c55940858da2019c03583231192021449b89351272128c0bb8679010e1a6449e85a107222c4a042c82d09e61b44033806b0e2a1dc43b987c70e061c141b2895312b6252c4a78085010e28121b2c06700d60ae20bbc323126a24e40348067140a0ed48648177235d0a1e033806b050e17c49a542b98e2a1dcc3818286830b061450982ad897a011a12dce97057105560aa8706849f1b742ff418580d201b403382ad13d206144ea89b31c361f4c3ec93af0f761cf447d892b02ce221486888c5049e03dc78289cc849f0ab44f4818503ae01b403489d51366386c3ea87b300ce26e4737899c830b276c02386dd097e0bec24f86d30cce01a4036806706ca1f6439e877706f21c541be8501049e268c6ba8167030a25f443b424f936e13d423d82fb0da6011c25f83650fb21ddc38a837d0e7a1f4c3e387bb093e01a403680671aea059c1c4824f140a4f144c1424f8cce213c1ca8867049e096c4b543959fd6234c43f8e7f13290de61b287d30f8e1eec47488db11c611ec27a8feb010a0de4478437d86ca1f4c3e387bb126e24e449a847509ea3fac042893d06f32864502436580d201b470d933313450ab603480671426199c369804706f20df45bd84bf138225d466086dd055a0d94274887b131e059c9dc88d286fb0de4369866706fa1b741b2888886fb1b7415684e9120226dc023849f00d2019c07e81670e721eec2468f05097e06160c2898886f3251c3698667136e1b741b2890100d2019c03587150ee61dd43d9873b02ce38943f785f110da23cc42a43778d5a296a1b5d4c105390c6e01788d906350b0602883e484f721d45ae805f216108366238cf4808f0bec0234203893245e20f3c1d1062d078615a8294838b02bca6341c3841e0dda072ce81199902e614e83df0525011e0728b2301ca011c36993710b42070c2e08b830a7602e418f8325164a2a4c354820c8173011c11486d301720e5a0e1c0e5008e2dac1be8b4281cb011c0f386d326e202e40e280e50386078410181e1038609ec67184a3198109ee0f081c5008e02e425384ad074d080e62e8c670942314a0f0c1c5072a011a0e2c6d326e22f540f085c11756071402386d317aa4dc42e08bab076a4b720f0cbeb008e079c4b441c589462f1a0e1c37903c22722072c5c1059e08a4456800d06d20c943c080bd15fd011e36993710172011c07285c1095231ba072c0b917da080c1de81e70da64dc42d080b901ca083c489875f0fe2461c68983bd01ca1b4c9b885a1041e079c489875f0fe2461c3b087bf0172070c7828cca838702e467640e5877a080c0f380b9142e304a023c047077a079c36993710b4202e407285c104360e240e28afd153a0b3c0e141c58be20e2410581c510822f9a0e2c2cf1c6a44d2072c04704060ef436993710b4202e42e3856f038a2f7c63080e515e9071636993710172171c05c8047077a079c0e281cb157a2eac2f8878e838b1b4c9b8856f008e0ef42d080b9038a129c583820b242507165e78ae501cb0b3c10581c5241e0f2c9094047864a080c369869d0c8e02e4333836901ca09ec160893111e60c742808729125a14bc02342c18da620f40eb836a84f7039413d863f0bbd09ee10181e7017223cc13d40e58da64dc419280b906d2080c0f385c10ade0b041df88f30a021ca407243bfa73a177a160c2c10a021ca402342c18da60d5c4798ae0808f011c90a823b202909ee28087292219080e1de81e701721b4c9b8869d0cce080c2f185ef0be217b41df827b192e2ecc6428acb0b820c946218b5709460b0464543bf98ee30a456c4203877a079c36993710172080c2e0839399de2fb46658c6f08e6128c6f14203877a079c36993710b4202e46778ccb1a4211cc13d8ca1041e080a13dc1e109da09ea03ec2c500f9080e1c982030b290ef605c8b8486f3078436985310d9a0daa0f3c37901722e141bc80b903ce))))) (q (q (q (ReplayFast.packedGroup 6 0x34ec2818491100e35f21b1c6690a5e086c36386c3092a140c1dd8d3b0f3237d420c938f06d626140b88d42833b02ec678819c81a30344769834780a219a436386c3043612746f683ab084e0daa068c6690cce3a7c6ad83471dc617142be8ed701a208fc00640d19d3e03442658f371dc90d1e1258e9e866f16b402c4039807200dc71c419d833a0cdc44f8d6a866f0f141e68d648603018447b42a78cd2199c1808861041e389c67442978cd2199c3db4267854e0e92097c4c5025d05e63018d24822f1cb468e40cf89de045a05dc0cf18de02ec0bc84c718d6099c5a1427f8f0a1d720e5c57d0735033e5a18c710bca2eac0e580cf0759045e356829681772d0c05d811704ce31ac36586bd0d6a1b247198b97155a178c0e58818822f1b2436586b504ce31ac35e8e331582082c5d586c90d961ad41338c6b0d7a38cc56082c70bf231246388665039609fc2fb8f7917fe295c9d7811716da08060a5805c817702ec2fd834718d502ee05d86bd02f20cdc1a38c6b17522afc456820118d90d1e1338337971202ee05d82ff16860cdc2fd8c6b0b620b4205dc34706c616a45fe837906ca17ec05d43798bf202ea1b2cabd174e2cf4868875f0e0605e40238c4300fa294c25e800e86c70d1c0bc85a10c390d1e1a386cb0d7a1ad43648e330bc6072c5a18ac10cca0b14773434798d62d0c2088baa866f31c45a18bff0e1a2b020bccc73039616d41a381791bf22fba0bccc73066e26d40bc8c6b09f60d2613a8060866f31cc19b81798b6a072c7048178866f0cdc6358c73068e318c5d485b5039637e427d805f14aa0c4c62743478b6a072c2f28178866f26d4639433581fa06d2113c541044d0cc686a8a70862716d42578f5f0c5909a6258826885373bdc5c7829a86230e84357833084e317bc9de410d866e043413890aa860f15a40a24083810612bc1bd42f79dee179410585bc85c314bc1d242319dee3c7c5a0406d846201b2113c673044d0b4e5c282b9876e0e4a14bc3231c510a3632c8ab0851716ec33c8800834b183448181a4850f44d431c8dfa84fb15bc4d4427589da0024089426d95260a5c59241ef83be0c9c6c381870ba607ba112c2250c4e18cca2941458cd20512134c4b319810046008851084c30044604425b802213da127c01105ed08b600886d8841300443d041dd88a634d20ead2d10ade48420d3c2c505922ae20d2cf19041e3a320d0c52503c1045e16782c713da0f3c08b418585760cea0b9c5c5028e171a0b7c7cb071e225a03ec20b00f9059e1628a1e82cb286435e8904820b0414959415d801a1a5c9394143841e0d8a08bc2e1265d03ee04b8b8880bb2dcc0a18d0902ba2f6c167866500ba317c65c811719fe170407d83b11976340c66c8c9108e617bc2198d0681f732e45b98bdb19f633642508f9d01f603fc0b2801108e62f6c33b805d022e2dcc167866513ae1d643b093af0f7e35dc7108d070dca20542a185450bd208220b2cbdb0cee050c684805d18be057408b8cff0b822dcc1678f7921a20814578857718960e247108539066905760a18d0900ba12fc62f4147897e011a0a1cb7302862f6c65c81471e3d050e0a1820b15e1050e2da854d19fe32e40a1805f14da0e040a3c4a519b1050e2a68cff014a08146488e21045a341a02ecbdb02ba33fc02e8d090b72050c34281471041057602e8d090b72050c34288210eb62f6c0ae82051ef22dca0aecbdb00ba34242dc81430d0a20843ad80a516e643445788cb900be0e04536405d9972336402e85b702ba0bec29a8b73034233fa0aecc2d19720b242db8663154e341a0aac1a72001017666c8d0300ba341a0a3c1a516e5050e65c84a319b1045e5b98f19021f18bc319820f0fd5043619b8b3304ea47ea083c3870b3d02ee2d88c6a811f07ac0ae408590fa1b4c19283690c2901b67f2903b0b0e4152035c28b069101a60ef84ef0daa25542d1810c80cf024c58c40358cc61ac2008c011006a274c00886710cde245a01ac82100d6004426289ef006a20840358b8910421ebc39b806900da019c73780851102059c4db408580be2662035c6a50bca39dc008403580d2004426288210eda1dbc39b806d00ce00d445c889500d6029444788ab0e2a059c70d889b10aa043c459406b90421d6c1028f79111d00d62f888210ea2396a008c035030a235c48380111142019c1cf4035806a00444644035806a082c480403592021994163806700d609f43198286802300d4008806900da019c4ed8889136e386c3ec873d010900d6480818512ce02ec01a89e902ca1ce44db87bb01fa3c144e84035811e251c1908a130022055401a40bb80222222047c0110d52023c42d86650e2a1ddc35880110bca2202047c06900ce26dc0ee87750e7602160b3890080cb198447a403589ce1b747144011942606140088035001e00d4033806b12ce23244a382b9120100d6036806500ce05bc01a808f01764332032c06500ce05bc035808f214e00d405d406580ca00d4042808f006a05bc034806720ea02ee4e889e909ea276a047c0350a01019601a816f01760194083845f011d041e0a181cd139d023e0b780bb065213c40348067011e41d44e7818b20e2045c82e849913a1023e05d808f06222242047c7ff028e05bc01a80bb0652199c73f8d33020e33f404782d2820f1ab403286671cfe) (ReplayFast.packedGroup 6 0x64c8de824523990a9e277804b02020eac24e91bf048a474a14bc26f23be40c43f0871d218e00dc0c9921e84f3128c05d4269a0c20172133c6650ecd098696a92cf0992468a0f7c9f507ca02ea01dc6a50075007600e81ee849300741cc4243803a270a11bc01d070508b600e8d86840f007431241fd803a39fa0fcc01d1c7907a600e84b483bb00743e441d3803a26020e7c01d0e1106de00e831c82f700740bd41b3803a20d20d6c01d1b7d039e00e80e6833f0074446419d803a25f20cdc01d11b9065e00e81fc801700740054193803a35b209ac01d0d9d04b600e865a814f036c052812d00be16d405d80a7001e09a457490af10e1029e00e8061064e029427885f90b6a12d46c381df16ae1944323864f0ca601742e783890aa217cc09a841f0dc2029c6b8861911d63e342cf413589621bc459a412d81b602942fc85b50cfa02ec7688389025a04d435282d8826b2f1c06d80bb0cfa02942fc8ed107123904096cb89199e16d48508681103e1d94413879f10421ee4258838114820b3c6bb8485091a2b2423c847701fe0f64103823b049d038e274805c81b7018407180db0cfa0d4c262810b97d6056c5b440e381c6042c06d84c51d6d038e08580db098a02ec5f58d1109664d04410875b025a075c66389b9139e038c07b805d292a052c60a412d817634449a088290fce20843dc875b0b7212cc33883a5193a081428b8f3d122606ec60a80f720c2331c5fa805c80cf007427781df0daa0c942fe8067063a024c4e78b571dfe174c10f829c821703ac2da86d501b6131405d8beb0ce21a04410875b0216327401c8c5100cd042e2628beb0ce216d434088210f7213bc0ef8e730daa0c944d8832d0eaa3054085805d0296076c28c819282172fd466340eb81b613142da8beb059e19c44608dae81b713145c140d1835a02ea037c5530175016e2f680258b62009416488b0808b169c05d404385924a5201fc323039e381a01ec391017500ee2f28286807300740cb4025841e259200fc2f9177d007600e8eb3004a007400f823f1ce100963348667004a171459087dd1b023b140ce86690d8e1b0c0f8810a804b00746b9801d1e1200e400e80250b263c9a012c03b0afa007401288991e563cdc77c4025804a09147214039807200ee00e8eb28073092c00f402580a2258200fcd73003b007c012801d04960924718401f803a355c01282471a95007601e801d07c2074a00ec03d004a190431e86450cce190c00e84490896116c255801f013e16141538e4a803f009400f401d804a007400fc2371c91007600f802500720074122823b1cad00e6012803d0076007c021803f07ba00e402281f92829011615d83dd07821b1c3618295008a1bdc07583c10fb61b1433486670d86091470c81a91126099c02c404585760f741e093ff00b601147438e8b10560dd44a28e9507723a3c0db844500ea20ec0ee8e9a80b70f0471d8e3906ea251441583b91c7e392c222807505e203447284045a7fe01541e081e9048a3aac7538375085608b424a80db03663752021c03d00860f9c0128e4f0afa00ec153845d05e626346ac812c808715f4022401f804a352c6ab801f007a00946a586690d8e199c361804308ba0ad414a8336808700946a582a71af100f601286690cce01ba01dc03d007636041f08cf0807700f4021805b07c200ea02dc04319e200ea021c03d004a19a43338f1b1c9d00f6021857d004a00f41e0805b1c62352c7278e3b07ba00e471c837501d61bdc9ff83b9088a39442c9823f1c5503ae5078e3080b700f41e080430afa08dc1218d571b0235846b583dd00b635941ba82391aa2164c6c28445077250d40758d7d03460a9c28684f881d7355c07582611a8e148415340eb8896009436286c3032a067c0cd8d471a7e350c06c93650a4203ac26c846b026a255c21b4243852e00f412183dd0075090e021803d046e0f9c12182451d4d090e01b83c10afa0dd4122823b1d3e395c2c98ecb088a0ee43cd86ff0fb638640918dbb1236140c29084911d7d08de6bc82451d7100f601286690cce02ec121803d0b963cc201ec0bb0cd20afc6ab8d611ad60a9402d83c31aca0e8c20b8427081635bc69b843d007a033413c8237032a068c6a389c71af90afe05d83cb052f091475542439a9638ec1e58e488087009402180458cd2199c2e24039807235940228d4a83a70094021419d848a393a012c347004904b644e8948804b19a436386c3025a00940ce82430482355a0cece5704963542068c6c50d760afc0db8aa503b900961b180251d8a034433486c70d8604b60f882b502172ef410d40d1847e39e2012c19d0cd2199c1f085c5004a19a410d80d10d8e1b0c1b2810b03e20ad45de410b821604b4320863d0c8a1b1c33386c30c86167c22682fd11ca074c48a85090532231c44384ab052e3cbc4a18dc486cb19a4297821b281a1b14320863d0d8e1aec33386c317ae37d420c81230b3e0dac0f98891089a035c2358f0b10be3402012c66901a200945eb81191b9e08fc6ea40258cce19a4068821b0d8e1aec36183651b5a36ec17e811d06da08fc0128db486cb03440ce83e106ca37a46f0812d0a0623f422585210dbd0d96334852f023a1b1c35d866705fa06cc1b64363833a0f0406886690cce35ac6b28d8106ea0f8429785c51af215f41b18d3f0232)) (q (ReplayFast.packedGroup 6 0x3dc02c80030daa077c2778327163214cc06b8caf045a0dc4214809917a6005c05886970f0e184a058c0f71632000c03b809f01220e7c051405981ee016436a8c25016202bc0ef84ef064e04cc0c3405981ee077c2778327030e06bc58c89b1036212ec28d8137000605041168e1700b2108408440598006062c2f18e7310be0c9c0ef86d5014a066402c85f901324e9400b8787041a05e40f4800726250836315920b047e47c202cc3530b9601620ccc9af09e60664106828f19c2042a106c0a50d4a0cb40e88091025e358c6bf4199814a06640e8809f04a604ba0ccc0a50bae17644d784f3051e0664048820d0422028a0a0d48d1c3e35c40a082eb0bb202920d8c1af0a3639aa0c5c21b009217e404c41798316082c0bc405980b248ca0d7cb19035e13bc0ef8327030e06c4001832f08ba3b6c00a8a44865f2c640d780d70daa13bc0ef834d064e061c23488e508524f74116431d80c2083c0484313868225cc2364309808a09b45f34305822613d408b40638782018a05dc3d701750be61ec80ba85ef0f1c05d42f5879602ea179c3cd01750bc61e880ba85cb0f0c05d42e187aa02ea16cc3b501750b5625380ba85a312b405d42bf89861202153c4c31cd1054e261815280bb137c02e42a189c2017214dc4e300b90a5e1fe805c851f13f402e427f89fe017213dc47d00b909c623f805c84df13ac02e41e7863e079a112c323044909b62d780ba84bb2cbc61a8bf705a230e212ac3e3061202ea118c2f5017501fe1f3807e844b0b743854211859e1552030c0611a4d0836030820c83ef0184695405980c201620f4c06106b9071e0308f468383018476f419b80c2388a0ccc06110f1064e0308aee831f01845db418d80c229ca0c5c06116bd05e60308adc829701845f1413d80c2310209dc061194d04be0308c1a822f018467a411380c2346a085c06119a104060308a8281d701845ae408b80c2022c8798d2681cb134c3ad827e81b74eac3da8329026e062c6d88077037639bc2648270814f018413d40a580c234b2051c06117e1027e0308b0c812301845c540838a3e017203ec179022d01b61648ba080d70ad41198e8117b1019e55780fd051d0186035806100ce01f404186a50b6a01b477b8b7b104621c2036c06b00ce01f404185fb00da08142da85e50449020e2fd806d040a16d48508b890d0220843ad822516d20b9c5e182e501fa017c520406d9df6029a033c0610b6a019c574806d010634a4336408380da020c030806b0b6a197c02f80a308c220840c18a7d0626344a036c08300ce2ba4030806b0b6a01b402f80a308c220840488b89219e3462048c5e51ced01b682f809100da2c2a048cae920be16d416a408380ce01ac2da846110422ba432f875b013d019e82f806b0b6a019c041805f014a081406d82e516d23bda041c5b500c21184410875b0146197c0c18b89219e0cc2033c0610b6a1184410800f0b6a197c04887e901060bdc03340918eb60242036c06d16b5036e2da8db9044a2132051c5b508c220841978cce813f0294102829b0fd10186030807da15e197c03e88210eb61fa4048c6330d4a2c2c87b884c80fb16d40e0406180c20d2403540698306333a030c06b014a08142da806117722da45a840618122139c03586ab00c2044c05282050b6a028c034809f1d6219fc41087510eb63de4521807d154101a604884e700d61aac0308113014a08142da8069013e3ac479e8b691729028e04884e700d61aac0308113014a081432f884d15262c8c5c484d7179228b441080690ea209b2048c06b014a081471080910bde028c9f98b22814717bc41c409197720844652407f84ba02ea036c603144101ae0758061098a04bc0018d11098a2e0c03083270b6a2fac0858bc900d6024c663872f19d501ae262849680d313ac0a583231bae3532033c0830461014e2fe8435012210ba019d4671b1d00c62db80ba800f0e3405d400380a6000c00380670062036c0c74031800e000c03383a30daa014c0ef84ef0a1a09bc0ac834f06a6172c8ef81c70e82512c01890c7019601fc019903080633c0c0c99031243e0914955400780061b5473984ef0bf6044c02f835703d201a44d8808928ce11a40ab400383be13bc25d8caf000e014c00185b50b62349a001c4bb195e13bc0ef8003000f14dc0894003800612ec65784ef1d3a3a4c22d846303be014c73983270062001c26282e1074a12740c68ad5005e07dc0fa81f100d626fc6b88647054205e44ae85971a4101ae19384ef03be063473986d50336064c035890917f20d44096866b013e305479e8b82806308141d28d27041e1972003c8571a4d000e36a8e93097632bc2778e9d03be0f04286826f064e05641a782a7038e1d0c3a09435281601b400087e10e3a044c0188007000600dc0518101075600b424e878704a9028e1e0834f052e05cc2be80a32436064c86040a3928a0ee405180e5243a064c86140e582763d1426184d9093a04f48c6406d82b214341a782a7038e1d04a058743286a12ec65784ef1d3a3a4c0ef83c10daa01b43bf8297022605cc2be9027128a40a409d8ba3098613647c181991f3101b61e081df0daa13bc18281012076410c4a2857d01ca07ac03642a789de1b540ef82a71f5e04047dd42a78daa3a4c1e081df09de09bc193815900021f8408982a720f6) (q (ReplayFast.packedGroup 6 0x14ac06c8081002e14d44e3846d08ca030c22485f900662a3c04a9391029e185411084370122038a019c003008e14ac06c846d018614d40604017843604bc1d9800302260364023852b08da112406180810d460fdc01980b106ce005c508412f8006011c089821b0a56036423685c7018629e208bc1850469044e00182ad0d460cea088c03d071502060eb8080821700f47d84109841e01f2040c0030da6399a004c003028e00240408b61000e2d42040c00305f60204156800908ca3b8401892ed1dba011c24f81d502122d1c2f787e90f3a202c17c82451509042600182fb010214d4156800908ca4b6c5548ee11dba011c24f8d7705b21efc9d58b4a8103000c15682fb00120e8c040846525a10206004816f11bd00260018147000600240408b830bf2131a063c0c700050026001810916c20444004827504ee2dec0718b6b0006011c24f810b170904460408b82821713d433982d90f86126a084cb61000600c43318b6b05f62e1416c8a930be20b1476c8ee68103000c0a38003055a2dec5b085ed007a11bc0404107962a2e22080c003046a002c32a8d928123024413040ff81664b6a075c8a704d5035e01d8d0c8197000c33c85bb135102d611a8233017e0962058c00303720fdc0b2860a815332841148bb8814f029c054901d05e24bea054c2e505ee408a053d2f720360bd497a40a5a4da3f848a782a924e9028e544899b132d027e05992e081232a6417b80b480f719940b340618f1e2f72025cb23170a1fe45a8403f96f63c64537402785aa1da200ed01325a60bdc96e40038122064c00e80030cca02a43588763004e33040c684d30295009e33280a9032600fa00ec193004e007405480a2807f20dc3df80b10007012c054807b11160c7402f813b004e012c001803f038e01ec054888b0216199441b87bf040a1d9c089811700c212840038d7680f7012c01f812e80231bbc3f180108097009c054813300f6012c0c9801d04160b9c3b1803502150226161820b00b319943588763171e414c02c408185a201c601e80d6804f042c01380a9014a1a940534059832a206c3818a59269a0a1407f82ab0196020419e87790e01009e04f802700e20294352807b0122199402c80a9021604ec78880a30f9e076407b8088813f024407586650212027a075c13d060204bc048805901d60404128818e82030ca402c835481d70ca409883550275031607e814080c334e42508d7700c20e2406240d784da18d2062c5eb014a089c0fb40c1846a0eca05cc5bb0b7e055c3b58376816f2ef40f88ebc816b4b7c8d284c925b102ce97682f32021017614d8ad500b902c608b810b01623c12054c5e50149029e048810101fa028e3c780a281374b1417b92c681333dac89282f32239022e85d91a702be442a044c323014a035c0c3405989e203ac045826f0d4e26bc3b387cf01120164085408b89e204ea041c00701050226277830504dd01d60188620804f009c353804b014e028c40c809080e31af401f808a809700fc04f402784021ab4137804b00ea02a405980b5016e009c09b822d0a0d012e01f83230096195432b8649033d012e03d832304de00fc02581370536196418b9395104a2f1401f83030d5a08b401f8179033601c4691920a809701ec04486ad045a0c8c1378135007e026c02e84d10a4606246ec80b9272a012c46c80af052e026205cc3230e224eb414b88a31199026e03d808904de00fc191865904f64e54412907d0806098c1ac93ad10ca01840c48cb70af10226356822d064609bc060828f051a017203dc00f007f0294048803f00f60182041c2d11fc501ee3528f18807f029c2fd805f014a02443528665007e04ec085826707de156c3fb8389000e177443481f680970c8c1418318807f00fc01383230d5a080413780831c661b5c13f828f0a4637640c48089018a097c112939506320c6c32c864d178a0aec14d810703360bf40e0929a807f0c8c35680030096080413780831c66345c01f844f0536196413d8271062e2b0c18d8361011a02e201fc083000609bc100811103b6345c19180c503ce074436f803f0cb2195c16e82db06323764144829b11de35a2025c00300be029402581df00be000c03d85fb10d219ea03dc0a5036204ec003810a8097017c0f4892900be000c0f48465035e07dc0c580a50bf6029c19186ad03ae0abc0cc8389009623bc03d915302760fbc04d9227048a40fa0ccc465014a04ec08583ef000e4c2c0cc8df3054d01ee0d6856f00f507a60d781f70006017c05285fb03d1062e0c581af814a017c09d87f90145062e35f832303ee062c001805f014a17ec0d781e990d2077e1c481b182760fbc089810b10c6045a0d7c2150006029402f846503ae1e1c13e810b0276001c0ccc3ef080e4c2c1538451020d062e0fb805f0bf60c8c35685571df6075c14a829d06da023418781ac8137168414887b510221882041c26f04020c8c09b808300ba01d432a83850bf60c6c561809b0af105e619182010cb24e5418b82b7001e0c0c1478611124904de100826f0541035e09b80d6828311cc2454133813e04bc38680a48213071c09e83010045035e88a82008163024407e810080b33844052401d803a0ab408082ad021603f4048401d81ee1b542778b1903be0c9c001818700b214cc05886b5291a4f9400e82228163) (ReplayFast.packedGroup 6 0x2f5c7e58fff048e41242df8117142a000c004802f0b7e1f741498233005a3fcc7ff8123127604647358c3d02b206f40b88b3b00d60d1411a8f891f3e412c81080bf0186015c20180e10f4e14247c54037a0923f841208ffe8027000c2e0810e8003000c08780130132012c01781190246490c00185bf0b8200bc346800100aa2f5c59d81b31d0208d49029161164e4af414f80371f0e018c37b82091c2a111c95a84d52571012e009804b000608ec2df85c10b42039c2f6862110161fb48c38b8881cf16cc58e404b8476004c26785a10f06000c2d0861f0b7e04ba009c23f0132004c084804f009600a44968003005a0e24000802f04960914722922d23d61a3434985c10b7e065c59d83ab26be48bc03e89a70425012e001801304960914916804b23d5004e009809880bb01740014013800600bc000824b0212004c93d805d8d1a1a4c8ab85c103a607d402e80e88027000c0f88bd728e217ec2b585250cf20514073832900262172084c003005e044c08483ea8227000c017869703dd0266001802f0132044c34b85c1024a04c4160821e82633dac09281f11ec104960929104825f170403e4125a1d209147b5411780120b2454340998006026489281ab223a0bd47b540998b420262089c0030132043e01783e902131a3c34a85da8207000c0048176804b00240128c2681d7011c52e40c9808e297a059c0471469022e0048c2a80bb15bc11b935f043501260238a28808700f42f688ae805f000c05980430b8216fc017921100924bbc084800300924bbc05980430b7e27845c2404b8b7e08ca024c0030166010c2df802f24224a5411c88e1001900be00180b3005e16fc021d2ed2022092c94a402f805e3c5c00180b30a4a00348b684bf25d24b6c24a81eb19de4bbc11480de805f000c0598e2f005e4bb40218525001a090494a4043805e4bb49088247252900be00180090166170401792110092010c5434049805e01241b7800c8093000c004802f016612fc9748e2f009207841908e81016a4b248b68f670dcd0126001802f242202cc2e084bf1c5e1af436485fd0d3a07ac32592ef046601f4016820f00ba012c5c4402f800602cc2e0940d093a14bc024802f03e2418c94a4049800602cc25f92e9234e0144024804d20224b4485d808b221603246f540b381d6040c96d806f0ade02ca081c0eb175e01ba075d211252a091480840d5816201ba060c42d02f50046004849f08ca021401880c1184e30ac59889631846001c2f78d7703221ef43dc80108183000c01882c900861a5c95d40bb800602ec17a82f3258215bc34681970dd902ee00192af05c24acc2b7868d032e0bb2055c009034e47ea04ac0090436056c0d392048113002410d815b034e481a042c009010202546608c3316f619940448c95010a006a044c085001230cc02f8afb058e102c05581590cca1ac4011878b011102ae2f885ef15f6017c64a409599822dec688803d04da28da040cb7b14ea011c07e80811af6344401e861a810303f4034861b012a0e241028080812b3d0c042c6a51a310206001866504e6346468a86a50c061794022940e80d3179468c40678592009a023c00916c2309c0198cc1037e002461389df0cca01a2019cb61000600245e38c270066331c1458ccb012e333a019c00900b6309a00dc031002f17bc4d2400980060bec00182ad002e00245e580810ebe1bbc04240098006005c03382ad0012011c24f8033198200ec5f040178006006c03382ad002e0024023849f020633bc0198f931981006e0018067002e011c2928117024a006a042c003028e005c67780450afe2f42040c03300ce02045dd80030012011c24f803b17a1020647680088067000c0338147002e02040048047093e00c40428761012a3c143de879f05720b6417380330175025600488ed178d02160018017008e127c3df87e71e0a145c0dd8019022e0032033c0030102005c0a380090572000c0428067064a1b4c04081cb148502160018067064a005c00486d301fa0252033c003002e0024369808501fa019c18f809586d200640064085810200240428a25115a290a033c003180a051c018800900f62b7a019c003040a019c0a3801704760914006811700664a52042c003028e005c04082b90011019e00182ad028e005c0408009018203540428067012a01141848cef14ee330c0558d0a81ab005c0b9406780060024156820b151a070c55780671f3a2a6a033c067001103060018147002e0024136820f02e6025600180850436485a048c03d01a9005e0488003018239b404a8017000621f429a8081008e127c908877b035503060018e6d012a005c060800310fa14d47368081008e127c0d5883d1c0201ba060c0030012083c29a80811181025600185350102002404a820f1182002404a820f000614d40048047093e331c01d8d24812b002404881b50006025473680910a6a002417387610f7e331c0018009008e127c3698f05284e12342438bcd000e18c40508c8315c6038c0fc4095800614d40408009008e127c04a82ad19822f7466d85e714dd025604880091f4e000c0488009008e127c07582ad19810246001853501020024460810f000614d404080091e32230200bc0170baa000c02381130a56036404089c708da1194544844904ee108c07181530121005e00180470226)))) (q (q (ReplayFast.packedGroup 6 0xb240258ff48123032c017801d08ca17541d980910435026ea418598811f05940dc80ca8087062c006801f00fa02640218031005e0714047404382a60074070808b08e600bc2328a89038a07f40bb801d01c2127c2ea81b70436077c906804303d1023e80b8615253209140dc9216801b00740e0807d001a0116232802e801b007c03e801d001a07f4035808e801b007c278807d0baa00740bc800d0fba08d42928891015e030c3a7846d03ce07840378045021a10b404f80e1018204d40bf812a801b175400e800d012306dc047c0e10c2900360068179003a127c0b084590c2a0ecc0f085c70ade0b140aa804ba5260bdc948401f80fa007c04c8031011e02440258213005e11942fc809b038a08d204dc01d0c2a0ecc0cd830681230664108854702a61af43598145221d023e07b804b805e01f404c808e803f01f40258099003e026c031801d093e02ac16780911f3a042c06b409199de01140488cea81572dec5c28b6b170608a433a82d91e0a153c2c6409b803a127c059830901362c7c0888b1c81370244069401f8132012c07b809b001a171c05580b3003e0c2401e92d7175e08f2055c22905a5026e03e8235041204aa04cc1c10039012e00e81c1003a01f402580e101322dec024809b007a09b496b9017175e485c1229298813301f404c826d0155026600e849f01922304069404b833201f400e849f026e16840a58099009602ac06480d381a6019e06b80dd179a019c0a040dd9f3a039404540d394c628f47ce8a6e815717b4012820f007a335a025c14b003a127c5bd8049013600f424687bd0f761fc40a5803d0b42012a052c03d0bda186a04cc199026e052c04c409b945605bc0338b66813303dc03e802f011f0894095407d836a0072036d2d7259a0bcc805404d81364022016cb23013a2faa00ec01d0332070c0a581310356013200ec02d01d20074164929725260bd47fa401d803a16840168b8501d204f469082c90bda3a842af401d805a071c68a801d19de1284665402d805a06cc09986bd0c9201b42ba8525011d01b601681b30d821af403681a10c2900b605280ab05760af4016929b00fa171c04c929280fb4a3c94b823303f61f7409e806d062a02d47b4820c805b02ac15d80c3046600b44df81fb0a4a1f740d38009062a3af415980d3027a02d429280ab05760af4603816b0e9e24bc03e820d009e123c18840d38b8e01342a582d7195200ba055c235014b07ac00680dd01a6161c4c8406d8436056c055404d80da00740268cef03d6144c30192e305ea4062036c19902621b0435e8215003a01b45d7802f1512371c2328427053a029480683732525029617a90151fea1244115401d814a08540e1814b003a0b2c2e68c06820b2e1478c8d20814b0dfc1654099827a0b643018cf280db01b480682f1259901b617282f52015018e0238a6080bb408497c82f525fd013e1958166809b09e416a8cc08027004c026815505ee0412026c2e505e23fea009cff925460bd49534001805e02640008123024e004c0d589e304022b840f74013805e026409381ef009a00bc04c81270025013601780010132049c118856d074617f404a404b8bda2ca201bc1db007a07a200cc03d000e3272009c02f000202640098231033e055c00c8e010746182c2c181dd05be067441e40198026021c04c804f071200040178157023208c42d0819f0ace051401b8135029206040ba826f21c206b47668233059a012c00c9277014a4252025cb110f821d8c02582d1264646cc264835e80970b8c5bd403786520c8c01b804b04f20b44671404b82f24c6411b92fe806f16441bd8562802700040178063035e08c2000c06d009602640008fe10d5a0bfc009802f006e3ffc11c8fcb009a37d424e852f281a086c02e8419063607940f9902b02b205c47f981ff1ea501b60258099000200bc7f081191f1205e481082ef00123ffa025c0990002012a004c00900d9028e00480a2847f002431d423b80120c4a05cc00904b9000e00480b9000508de0048bc0819f033c001422d8516000a0aac155000505960b280028457002451d415d82ba000a082c1050005021e0438002844f0cfc00142258012266a0d3c009034d088e400800284430024174421595b6000a109c0091471084650c8002829b00240a6420d80121b9a0f1c00903c50826004896e840339ac00141f79692000a03cc079000507d60048a4883e3131c00141e9801226f20f3c00913b9078600489ac83bf002454341db80121ba20ebcda100050756427800283a7002411541d19d82000a0e5d46f0005071e35080028387292c00141c1897e000a0dac4bd000506ce9b8800283631a6400141af8d26000a0d5c6d10005067e346800283371a2c00141998cf2000a0cbc009145d06560048a4c832700245cf418f8012293a0c6c0091731062e0048c268313002460f4185801230820bdc009143505e6004834482ef00241a1417380120d2a0b7c0091659059e0048b3082bf002461741538b76000a0a5c5bf0005051e0048a94828300245ce413d8b82000a09dc697000504de34d800282671a7c00141318d3a000a097c009157104960048ab4822f00245cd411380122e82087c009186d04260048c3e81d3002461d40e7801230ca070c6910005018e34a800280af0024551405580122fda025c0030026) (q (ReplayFast.packedGroup 6 0x1a4272401380120044114927f094200dc534401199de0edc7ce400b8012000c332800b003200940cc8547010e1af4359802122a607540968205071211c47bc87610ec61efc358837b159a12140098010804b009485788188033002c116802504160062012c5a9160d00660048003001600c40098acd0031007e2d48ca0803300247bc8763006a00ca005c1a70012000c76480190356088c3258649003e17e40098b8103a205f410c800b2009007e0d38acd11a900660d3800900064b04332801100262b3440d88190dde04bc1998ad080230024008808480270e7403f401185a2028456f40038382000c0da8085002217e40f880310026069c8b392bb04760714950823505de491a009c1c10bf207c400c8013003e276416982330452057487e91c905b205340df8a688013044c004802517ca383478c802d17d607045ea8031004e01ec0088a4300be2a82016c02d0bca2fba016c113004a3c645f58be50cca00b42a38bed01be0a02016c8370f7e2f1c01680310b522fb45ea8227094214546bb402d934a044a012c1b5044606643248bed1c1a00b45f685a917aa2f1c0128bb90bde044c33289a4804b003413c8024808b06ec1344043812e3492020c15b01e500fe14386310c66508201bc0fd01b900ae07e8066804b0b64990400b8176002a00fc6b7001500760e5800a803304a40054015835e002a009c1270015003e09d800a80070484005400180160004009800f0296054c09d83a303dd000600780030016007c0008013001e052c09d801502f2013c02e40158016003c0a9801f00020064019813b0026052c2d08179002a01741c481f5061a07a200cc01f0002004c00781530376078c1048019004a011c00e86a9148d0096005814b02a604ec0cc802505a207bc30583f71d3100962fe8b7b18221aa401f8b6f01fa04e43b080e30e7601140b4824900ee10c45d7860b1d9d00060058013001e052c0a981af03760ac4012801903f2038c353801d0d4e00ac0008b7b01fa35ec052806080031a9c168800110920a8a015c03f11520b441514029808e2872012c00b001e004c0a981af0072025200fc00b001e06bc0db80198026003c0a980948027003c0a5802b08ca0764005800f02a60ac42d0813b029600ac1d180130db610ec232852712f2271c0d781630246007c05383af004a00640144025809200940644029854a0ebc618850d008232241858ef1114a1d9c3d980cd0f9e103c01b8029205e0bd49834029811614340d184dd04b644540148a64806f45e498a91171fc62a5a015c00b001e052c4e38153027616840dd811d005602b401b89a70086013401782c904f2077c91192310932450a026cabb14a228fc4d04043811608ac09f4037801600ac211800f035e052c0018425026a054c305813b0b0603644dd8389023a271c2d08199065207e411281cf029e0b7c1508179057e04b429c803707a603ac045802914d100de0fa804f03b6280c0f4402b8016048c08e800f0296271c0a981af027600ac11284ed008607e40bc80a7044200dc0fa804f03b603f440740438016003c0a589c7035e04ec2d08013020600bc115803d008309e49828203262900ae005800f0296000c0d7813b0b4206dc0d380128007002c0a5813b0f46000c3bf82e50f2d007e0d48172801f002c0948199036206ac007802b03c608243088041033206c40d5800f003e00ac10481e313fd01060cc89d90a8e095a015c1990362003c35e802b03e2007a015c00b0246003c0cc81b10d821af4039811d005605b404680f50b3500ae0cc81b10d82003c35e8299056a166c2a3819903621b0400786bd05320ad414e836b039a01cc0d5821f00a209541f38599038a23e2007c02b001e0fa2017c2c90315003e0158199036206ac0178209196237dc10d800f02f2069c0ad920923fa16c40f4402f813606640d886b329060402015c199036206ac359802b1ba6071422681010b3100ae0d392b725760b847ff40298d4e11d4014802b007a198c03283a90062010c2f686f30f764e2413c897f091618a431b81ed0a7e010407c8b17049e08e4773402b970600a6014802b000e03f4353802f0f1e134c2f88c9d1606012e3ad8785035613b40fc8037293100be0148bea805703f423a81ab0c3612244f385ef17622e442f88039153500a607e80a4803b012478c80c8802b06d40f7400d827a2bca005c01d0382002c014802b0b8e003410e8014801b00740e080290056171c0cd800d0426002c0da8a89124e0454076812d0ad20eca015c00b0c2900a6005801d036a07040148599195600ba014c01d001a06d40e08029022a2a2400a801d0382002c05683b28053002c065852f0765005600e81c100dd002e006800b0576074a005c01d036a0704006804b033200542c785d50016249c05f8a8901a9002e005812d017e054200ac04b03320074006811f023606d40e08f17026e1afc3608187002a028c07f4015801a00740258199026e1b0435981c10052005401580ed01de216409685470b0601b401b804c809702d40064045885e073c02940438bda01c2006c01d0382003200fc6c10d7a0242006c043001a007c03e8045011e032c15e81d6808b012c02284f1003a0ca42fe85d5026a038430a8091856a02da025c21b151a08fc8fd404380fa026400f800d0086024401781c50162) (ReplayFast.packedGroup 5 0x2400c81408013002c012801903160044016818b01fa0022013c007032100960cb80198016199401380030b4200640148019004e025c5404019802a002c01080250bf615f4194805f03420064114877d00f238cc13786a7002208a4001800f0cca006c232808518fa0b4493b40198016199416480030b4200645f74029859200645204027802a002c01080250022000c2d081590cca0b24013878510161d74068801917de36a465280810072306200cc5e50031009e00a804701fa19943ad87b90306134c1719495117e18e40038487176a0b445c9803917c1009600f804317d5008601280210052002c013817b01fa051c3c08124805b09e404540279542025c5854021802a007c2be800b0cca069c0108011004a2a8409782291b522aac879806b15a2396400d40258016069c00185a10cca22b42f8801917dd008658188ad17d5005600a8002803f027400540178b8e000a005c00300162e0c0b38153170a03ec591400b8006005c0a58b850bda002c2d086611712006635286031019005e00b803d16c1005e00185a1020d004e0a58002802304f4001400b8592059a004c03b0325000e0048b2316c2059c33182c9171221342f28097170a06641118b7b00062e0c2d8801100161ec426681bf16a206f4516400b80122e240018b830b620ce2001c00902ce2e245918097170a000c04386bd03e1002600b80090026000c00582c90d4a3aec76385a919ca333c679822d0942346200bc00b0d4a0422009c00b001b1a9431781a51a49002e005800d1e32331a006cf19002600340058009014234440878b030592414c1ad83af002e29ea009c00d0016004c0828001001219940ad820f1a22043c164835b14f6005c1d78c9d0ece36cc3c7801b0f9e07a407b81c1044e09a435f8d2501b6445200bc00b0012239c0e4401380160024009820f0086043a009c2290b520b3c1178749049a0b2405e810e8023069c020400d8446002c00481991e32043c0218d2080170024001800b0bf600440d58223045a07443238649040a01e4488803307123de43af87610e961efc006801304520934164808b018a063a009ccef018a29fa006c031001a007c2d483b714d500460058009018e006400980170042004200bc5a901d1004600b85a90021008600580c70026005c00c800900be007c33285a90bde0b24677878f18ea1ec4250858b01ee011460b40178b52332a009c00b0032276406382330012000c332801300be005c01784cd18f9005e00486650042128493f82290152005c07440218116005c6444019818e00240738d15012e3462009c00b13b2031c119800900060b3c031801314ea))) (q (ReplayFast.packedGroup 4 0x199400d821716060ca464e8021002a17f404980bf01e100a678c800a804b002c00c805b198d001e0038062802b00541214021802a06da00ec01521e5001e00e80c90042002c53d8c9d000e17bc0c84021803e29ec00f80c9004209e46754021803e032400c800b01fa00fc001800f17d2022407e82cf1f62134c025802a803f002c02d8019802a000c2d0810f0032062c004801f007a052c010820701710086001810f0316007c01e814b0012002c19a8194803f0054005810f041e000c2d085ed0032062c00482650aca1fd43b1801f029601541038d970329007e005810f003217b400185a1041e15943fa8763002e000400f820f03163d2c17380f701fa26e40cb401f802a005c000810f0bda000c2d0800b041e15943fa87630eae099400c840b0316086c17380fd003e015c103817a803f000c0c582c5050a07dc8dd82d113f1007601e800b041e000c2d08cd68033043c00185a10316006401e8a370015006600185a103160024005814b02860612004c019003e043c00a80210012017c00880251b96001600e8004804b004400c80210012017c012818d031617bc277826f0106045a012c0150006003c02f85fb00220ca40c5857d045206843be80791b961194137927705a206243fc815e8013002400c800b029a1e040844009803e) (q (ReplayFast.packedGroup 3 0x32840138a7e802b005c00780010006054c0048acb002a2c1a00bc0010006054c0048bec802b002c16490d10ebe1bbc03a400f80020b24003800302a600242fc8015019e079c0bc800e802b0004001815300120b4a007c003001e4a7c94e82f51fed0036000800302a6002466540078002000c0a9800f0016199400480e919962fb404282c905a20d6c53f8007003a32842328f230035001e000800302a600240428ccb05a203a4164800f03ce05e494f40018016003400a8029002e0094000800702b2002c00c86650592006c010821b02b62c0c8dd85f100b2008a010c0f71372327200ac029002e0004003800b0032) (ReplayFast.packedGroup 1 0x80130012000c690801f00070044000c0010006054c00480e90002000c0a98009001e327c004800f0002000c0a98005000e005403c800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35312 : (runProg 6 (evenMask 217) (s35312,get4 s35312 0) p35312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h56 h63 h64 h68 h76 h84 h88 h90 h91 h99 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35312 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R (R Z6835 u68 68) u88 88),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z4704,(R (R Z7515 u88 88) u99 99),(R u65 Z856 65)⟩,⟨Z1919,(R Z5538 u117 117),Z1919,Z1919⟩,⟨Z2825,Z6260,Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4107 u117 117),(R Z6948 u88 88),Z269⟩,⟨(R Z1100 u30 30),(R (R (R Z5053 u63 63) u117 117) u127 127),Z7629,(R Z1100 u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5718 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6452 u88 88),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7120 u88 88),(R Z461 u12 12)⟩,⟨Z1461,Z5301,Z7791,Z1461⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5828 u117 117),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3372,Z6622,Z3372,Z3372⟩⟩,⟨⟨Z696,(R (R Z4510 u63 63) u127 127),(R Z7284 u40 40),Z696⟩,⟨(R u65 Z1694 65),(R Z5406 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z6022 u68 68),Z2619,Z2619⟩,⟨Z3613,(R Z6755 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R (R Z6851 u40 40) u68 68),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),Z4931,(R (R Z7547 u40 40) u99 99),(R Z915 u90 90)⟩,⟨Z1960,Z5603,Z1960,Z1960⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6324 u99 99),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4203,Z6974,(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z7703 u88 88),(R u7 Z1132 7)⟩,⟨Z2243,(R (R Z5746 u63 63) u127 127),Z2243,Z2243⟩,⟨Z3123,(R (R Z6495 u28 28) u88 88),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z582 76),(R Z4346 u91 91),(R Z7155 u99 99),(R u76 Z582 76)⟩,⟨(R u126 Z1535 126),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z7828 u99 99),(R u126 Z1535 126)⟩,⟨Z2489,(R (R Z5856 u63 63) u127 127),Z2489,Z2489⟩,⟨Z3422,Z6672,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4554 u106 106) u107 107),(R (R Z7348 u40 40) u88 88),(R u7 Z723 7)⟩,⟨Z1757,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1757,Z1757⟩,⟨Z2666,(R Z6074 u99 99),Z2666,Z2666⟩,⟨Z3661,(R Z6775 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3907,(R Z6870 u68 68),(R u1 Z43 1)⟩,⟨(R u20 Z977 20),(R (R Z4962 u91 91) u117 117),(R (R Z7581 u88 88) u99 99),(R u20 Z977 20)⟩,⟨(R u7 Z1993 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6380,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4240 u117 117),(R Z7009 u99 99),(R u71 Z331 71)⟩,⟨(R u20 Z1187 20),(R (R Z5257 u63 63) u127 127),(R Z7728 u88 88),(R u20 Z1187 20)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3203 126),(R Z6524 u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z625,(R Z4408 u117 117),(R Z7205 u28 28),Z625⟩,⟨Z1582,(R Z5361 u90 90),Z1582,Z1582⟩,⟨(R u57 Z2518 57),(R Z5964 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3470,(R Z6717 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z778,(R Z4595 u107 107),(R Z7412 u88 88),Z778⟩,⟨Z1818,(R (R Z5468 u91 91) u106 106),Z1818,Z1818⟩,⟨Z2706,(R Z6142 u99 99),Z2706,Z2706⟩,⟨Z3715,(R (R Z6795 u68 68) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4064 u91 91),Z6905,(R u20 Z157 20)⟩,⟨Z1054,(R (R (R Z5020 u63 63) u106 106) u127 127),Z7602,Z1054⟩,⟨Z2071,Z5688,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6411 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4274 u90 90) u106 106),(R Z7075 u99 99),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5278 u107 107),(R (R Z7752 u28 28) u99 99),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2345,(R Z5800 u107 107),Z2345,Z2345⟩,⟨Z3321,(R (R Z6551 u28 28) u40 40),Z3321,Z3321⟩⟩,⟨⟨Z663,Z4464,(R (R Z7243 u40 40) u88 88),Z663⟩,⟨Z1642,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1642,Z1642⟩,⟨Z2584,(R Z5994 u68 68),Z2584,Z2584⟩,⟨Z3569,(R (R Z6737 u68 68) u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z803 76),Z4656,(R Z7470 u99 99),(R u76 Z803 76)⟩,⟨Z1861,(R (R Z5490 u91 91) u117 117),Z1861,Z1861⟩,⟨Z2744,(R Z6206 u99 99),Z2744,Z2744⟩,⟨Z3758,(R (R Z6813 u40 40) u68 68),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R (R Z6839 u28 28) u68 68),(R u1 Z11 1)⟩,⟨Z869,(R Z4716 u117 117),(R Z7520 u88 88),Z869⟩,⟨(R Z1923 u117 117),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2838,Z6272,Z2838,Z2838⟩⟩,⟨⟨Z287,(R (R Z4119 u63 63) u127 127),Z6959,Z287⟩,⟨Z1108,(R Z5197 u90 90),(R (R Z7645 u28 28) u99 99),Z1108⟩,⟨Z2160,(R (R (R Z5724 u63 63) u107 107) u127 127),Z2160,Z2160⟩,⟨Z3103,Z6464,Z3103,Z3103⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4322 u91 91),(R (R Z7130 u28 28) u99 99),(R (R Z491 u90 90) u106 106)⟩,⟨Z1475,(R Z5308 u117 117),(R Z7801 u99 99),Z1475⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5837 u63 63) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3378,(R (R Z6634 u40 40) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z702,(R Z4519 u107 107),Z7308,Z702⟩,⟨Z1712,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1712,Z1712⟩,⟨Z2634,Z6032,Z2634,Z2634⟩,⟨Z3618,(R (R Z6759 u40 40) u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R Z6857 u68 68),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R (R Z4942 u90 90) u106 106),(R Z7557 u40 40),(R u20 Z926 20)⟩,⟨Z1966,(R Z5623 u107 107),Z1966,Z1966⟩,⟨(R u57 Z2939 57),Z6348,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4214 u106 106),Z6980,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5231 u117 117),(R Z7709 u88 88),(R u7 Z1141 7)⟩,⟨Z2248,(R (R Z5754 u106 106) u107 107),Z2248,Z2248⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6504 u88 88),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4362 u91 91),Z7170,(R u76 Z591 76)⟩,⟨(R u126 Z1546 126),(R (R Z5343 u90 90) u107 107),(R Z7844 u40 40),(R u126 Z1546 126)⟩,⟨Z2497,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2497,Z2497⟩,⟨Z3428,(R Z6684 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),(R Z4564 u106 106),(R Z7359 u28 28),(R u71 Z739 71)⟩,⟨(R Z1762 u106 106),(R (R Z5450 u91 91) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6092,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3668,(R (R Z6782 u68 68) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3923,(R (R Z6876 u40 40) u68 68),(R u65 Z67 65)⟩,⟨(R u20 Z986 20),(R (R Z4978 u63 63) u127 127),(R Z7587 u88 88),(R u20 Z986 20)⟩,⟨(R u71 Z2007 71),(R (R Z5662 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6386,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4251 u63 63) u127 127),(R Z7018 u99 99),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5262,(R (R Z7736 u28 28) u40 40),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2310,(R (R Z5779 u106 106) u117 117),Z2310,Z2310⟩,⟨(R u126 Z3207 126),(R Z6528 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,(R (R Z4420 u63 63) u127 127),Z7218,Z632⟩,⟨(R Z1603 u127 127),(R Z5367 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2541 121),(R Z5972 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3509,(R (R Z6721 u28 28) u68 68),Z3509,Z3509⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4608 u107 107) u117 117),Z7421,(R Z783 u12 12)⟩,⟨Z1826,(R (R Z5473 u91 91) u107 107),Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u120 120),Z6172,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3725,(R Z6800 u68 68),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4076,Z6919,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R (R (R Z5028 u63 63) u107 107) u127 127),Z7609,(R Z1073 u117 117)⟩,⟨(R Z2079 u120 120),Z5696,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6420,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4279 u90 90) u107 107),(R Z7090 u40 40),(R u65 Z422 65)⟩,⟨Z1352,(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z7759 u28 28) u40 40),Z1352⟩,⟨(R u126 Z2382 126),(R Z5805 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3328,(R Z6576 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4470,(R Z7249 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1654 u88 88),(R (R Z5388 u90 90) u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2590,(R (R Z6001 u68 68) u99 99),Z2590,Z2590⟩,⟨Z3575,(R Z6742 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4671 u63 63) u127 127),(R Z7494 u99 99),(R u1 Z817 1)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z5495 u91 91) u117 117),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u62 Z2780 62),Z6218,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3763,(R (R Z6818 u68 68) u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R (R (R Z6843 u28 28) u40 40) u68 68),(R u65 Z19 65)⟩,⟨Z881,(R (R Z4730 u63 63) u127 127),(R (R Z7526 u28 28) u40 40),Z881⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5571 u63 63) u127 127),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6292,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,(R Z4192 u90 90),(R Z6964 u99 99),Z292⟩,⟨Z1121,(R Z5206 u90 90),(R (R Z7689 u28 28) u88 88),Z1121⟩,⟨Z2194,(R (R Z5731 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3114,Z6472,Z3114,Z3114⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4330 u91 91) u106 106),(R Z7138 u99 99),(R Z518 u12 12)⟩,⟨Z1487,(R (R Z5315 u90 90) u91 91),(R Z7810 u40 40),Z1487⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5842 u63 63) u127 127),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3385,(R Z6642 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4528,Z7320,(R u7 Z707 7)⟩,⟨Z1726,(R Z5425 u91 91),Z1726,Z1726⟩,⟨Z2644,Z6048,Z2644,Z2644⟩,⟨Z3633,(R Z6764 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3873,(R Z6861 u68 68),Z35⟩,⟨(R Z966 u84 84),(R Z4954 u91 91),Z7561,(R Z966 u84 84)⟩,⟨Z1972,Z5636,Z1972,Z1972⟩,⟨(R u57 Z2943 57),(R Z6358 u88 88),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4220 u107 107),(R (R Z6985 u88 88) u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5240,(R (R Z7715 u88 88) u99 99),(R u7 Z1148 7)⟩,⟨Z2256,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z2256,Z2256⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6513 u40 40) u88 88),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z4368 u63 63) u91 91) u127 127),Z7185,(R u76 (R Z596 u68 68) 76)⟩,⟨Z1555,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1555,Z1555⟩,⟨Z2503,(R Z5910 u88 88),Z2503,Z2503⟩,⟨Z3445,Z6694,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),(R Z4582 u106 106),(R Z7383 u40 40),(R u71 Z746 71)⟩,⟨Z1770,(R Z5458 u91 91),Z1770,Z1770⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6108,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3674,(R (R Z6786 u68 68) u99 99),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3966,(R Z6880 u68 68),(R u65 Z71 65)⟩,⟨Z1023,Z4994,(R Z7591 u28 28),Z1023⟩,⟨(R u71 Z2019 71),(R Z5670 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6398,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4258 u90 90),(R Z7042 u88 88),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R Z5267 u63 63) u127 127),(R (R Z7743 u28 28) u40 40),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),(R (R (R Z5788 u63 63) u106 106) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3302 126),(R Z6537 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z647,(R Z4434 u107 107),Z7223,Z647⟩,⟨Z1614,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1614,Z1614⟩,⟨Z2560,(R Z5978 u68 68),Z2560,Z2560⟩,⟨Z3528,(R Z6725 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z788,(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7439 u40 40) u88 88),Z788⟩,⟨Z1833,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1833,Z1833⟩,⟨Z2725,Z6184,Z2725,Z2725⟩,⟨Z3735,(R Z6805 u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4082 u106 106),(R Z6925 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5038 u117 117),(R Z7615 u99 99),Z1077⟩,⟨Z2083,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z6430 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u90 90),(R Z7097 u28 28),(R u65 Z430 65)⟩,⟨Z1359,(R (R Z5291 u63 63) u127 127),(R Z7763 u28 28),Z1359⟩,⟨(R u126 Z2394 126),(R (R Z5812 u107 107) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,Z6596,Z3337,Z3337⟩⟩,⟨⟨Z683,(R Z4480 u107 107),(R Z7255 u28 28),Z683⟩,⟨(R Z1658 u88 88),(R Z5395 u90 90),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2605,(R Z6008 u68 68),Z2605,Z2605⟩,⟨Z3593,(R Z6746 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R Z4680 u117 117),Z7500,(R u65 Z840 65)⟩,⟨Z1885,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1885,Z1885⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6232,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3780,(R Z6823 u68 68),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R (R Z6847 u28 28) u68 68),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4922 u91 91),(R Z7530 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1952,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1952,Z1952⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6306 u88 88),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨Z296,Z4198,Z6968,Z296⟩,⟨(R Z1126 u88 88),(R Z5211 u91 91),(R (R Z7695 u28 28) u88 88),(R Z1126 u88 88)⟩,⟨Z2207,(R Z5739 u117 117),Z2207,Z2207⟩,⟨Z3118,Z6488,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4336 u91 91) u107 107),Z7149,(R u76 Z575 76)⟩,⟨Z1497,(R (R Z5319 u90 90) u91 91),(R (R Z7823 u40 40) u99 99),Z1497⟩,⟨Z2482,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2482,Z2482⟩,⟨Z3412,(R Z6650 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R Z4539 u117 117),Z7326,(R u7 Z716 7)⟩,⟨Z1741,(R Z5432 u91 91),Z1741,Z1741⟩,⟨(R Z2662 u99 99),Z6056,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3647,(R Z6771 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R (R Z6866 u68 68) u99 99),(R u1 Z39 1)⟩,⟨(R u20 Z971 20),(R Z4958 u91 91),Z7569,(R u20 Z971 20)⟩,⟨Z1976,(R Z5643 u117 117),Z1976,Z1976⟩,⟨(R u57 Z2947 57),Z6370,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4231,(R (R Z6994 u28 28) u99 99),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R Z5246 u63 63) u127 127),(R (R Z7724 u40 40) u88 88),(R u71 Z1171 71)⟩,⟨Z2285,(R (R (R Z5767 u63 63) u106 106) u127 127),Z2285,Z2285⟩,⟨(R u126 Z3199 126),(R Z6518 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z609,(R Z4387 u107 107),Z7194,Z609⟩,⟨Z1574,(R Z5356 u90 90),Z1574,Z1574⟩,⟨Z2507,(R Z5956 u68 68),Z2507,Z2507⟩,⟨Z3454,(R Z6713 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z754,(R (R (R Z4588 u63 63) u106 106) u127 127),Z7398,Z754⟩,⟨Z1788,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1788,Z1788⟩,⟨(R u20 Z2686 20),Z6124,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3708,(R Z6790 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4058 u90 90),(R Z6891 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5008 u117 117),(R Z7595 u28 28),Z1044⟩,⟨Z2058,(R (R Z5676 u107 107) u117 117),Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z6407 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4266 u90 90),(R Z7058 u28 28),(R u71 Z369 71)⟩,⟨(R u57 Z1251 57),(R Z5272 u106 106),(R (R Z7748 u28 28) u99 99),(R u57 Z1251 57)⟩,⟨Z2336,(R (R (R Z5795 u63 63) u107 107) u127 127),Z2336,Z2336⟩,⟨Z3317,(R (R Z6543 u28 28) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z652,Z4446,Z7235,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5376 u90 90) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,(R (R Z5988 u68 68) u88 88),Z2576,Z2576⟩,⟨Z3563,(R Z6729 u68 68),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4646 u63 63) u127 127),(R Z7450 u28 28),(R u76 Z797 76)⟩,⟨(R Z1844 u40 40),(R Z5486 u91 91),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2735,(R Z6196 u28 28),Z2735,Z2735⟩,⟨Z3741,(R Z6809 u68 68),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z261,(R Z4088 u107 107),Z6934,Z261⟩,⟨Z1088,(R Z5043 u117 117),(R Z7624 u40 40),Z1088⟩,⟨(R u57 Z2093 57),(R (R Z5713 u106 106) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z6442,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z447,(R Z4306 u90 90),Z7103,Z447⟩,⟨(R Z1365 u28 28),Z5296,(R (R Z7777 u40 40) u99 99),(R Z1365 u28 28)⟩,⟨(R Z2426 u63 63),(R Z5819 u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3352,(R Z6610 u40 40),Z3352,Z3352⟩⟩,⟨⟨Z689,Z4490,Z7268,Z689⟩,⟨(R u1 Z1672 1),(R Z5401 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z6014 u68 68),Z2611,Z2611⟩,⟨Z3606,(R Z6750 u68 68),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4690 u63 63) u127 127),Z7510,(R u65 Z849 65)⟩,⟨Z1897,(R Z5517 u117 117),Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z6245,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3786,(R (R Z6831 u68 68) u88 88),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R (R Z6836 u68 68) u88 88),(R u1 Z5 1)⟩,⟨Z859,(R (R Z4706 u63 63) u127 127),(R Z7516 u88 88),Z859⟩,⟨(R Z1920 u117 117),(R (R Z5547 u106 106) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2826 56),Z6264,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z270,(R Z4108 u117 117),(R Z6949 u28 28),Z270⟩,⟨(R Z1101 u30 30),(R (R Z5056 u63 63) u127 127),Z7630,(R Z1101 u30 30)⟩,⟨Z2151,(R Z5719 u107 107),Z2151,Z2151⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6456 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4316 u91 91),(R (R Z7121 u88 88) u99 99),(R Z462 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5302 u63 63) u127 127),(R (R Z7798 u40 40) u99 99),(R Z1469 u30 30)⟩,⟨(R Z2449 u107 107),(R (R Z5831 u63 63) u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3373,Z6624,Z3373,Z3373⟩⟩,⟨⟨Z699,(R (R Z4511 u63 63) u127 127),Z7295,Z699⟩,⟨(R u65 Z1695 65),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z6024 u68 68),Z2620,Z2620⟩,⟨Z3614,(R Z6756 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R Z6852 u68 68),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4933 u117 117),(R Z7548 u99 99),(R (R Z916 u84 84) u90 90)⟩,⟨Z1961,(R (R Z5607 u63 63) u127 127),Z1961,Z1961⟩,⟨(R u57 Z2935 57),Z6328,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4206,Z6976,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5222,(R (R Z7705 u88 88) u99 99),(R u7 Z1135 7)⟩,⟨Z2244,(R Z5748 u117 117),Z2244,Z2244⟩,⟨Z3124,(R (R Z6496 u28 28) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z584 76),(R Z4350 u91 91),(R Z7163 u40 40),(R u76 Z584 76)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),(R Z7833 u40 40),(R u126 Z1536 126)⟩,⟨Z2490,(R Z5858 u117 117),Z2490,Z2490⟩,⟨Z3424,(R Z6675 u40 40),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4555 u106 106) u107 107),(R Z7354 u28 28),(R u7 Z725 7)⟩,⟨(R Z1759 u106 106),(R (R Z5444 u91 91) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2667 56),(R Z6076 u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3663,(R Z6779 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3911 u90 90),(R Z6872 u68 68),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),(R (R (R Z4965 u63 63) u91 91) u127 127),(R (R Z7583 u40 40) u88 88),(R u20 Z980 20)⟩,⟨(R u7 Z1995 7),Z5658,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R Z6382 u40 40),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4246,Z7010,(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),(R Z5258 u106 106),(R Z7729 u88 88),(R u20 Z1193 20)⟩,⟨Z2295,(R Z5774 u106 106),Z2295,Z2295⟩,⟨(R u126 Z3204 126),(R Z6525 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z628,Z4416,Z7211,Z628⟩,⟨(R Z1600 u91 91),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2524 57),(R Z5966 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3471,(R Z6718 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R Z779 u12 12),(R Z4596 u107 107),(R Z7413 u28 28),(R Z779 u12 12)⟩,⟨Z1820,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1820,Z1820⟩,⟨(R Z2713 u120 120),(R Z6152 u40 40),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3716,(R (R Z6796 u28 28) u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4070,(R Z6906 u88 88),(R Z163 u12 12)⟩,⟨Z1060,(R Z5023 u107 107),(R Z7605 u99 99),Z1060⟩,⟨Z2074,(R Z5689 u117 117),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4275 u90 90) u106 106),Z7082,(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5279 u107 107),(R (R Z7753 u28 28) u99 99),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2346,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2346,Z2346⟩,⟨Z3322,(R Z6562 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4465 u63 63) u127 127),(R Z7244 u88 88),(R (R Z675 u30 30) u46 46)⟩,⟨Z1644,(R (R Z5382 u90 90) u107 107),Z1644,Z1644⟩,⟨Z2585,(R Z5996 u68 68),Z2585,Z2585⟩,⟨Z3570,(R (R Z6738 u28 28) u68 68),Z3570,Z3570⟩⟩,⟨⟨Z808,(R Z4660 u117 117),Z7489,Z808⟩,⟨(R Z1865 u99 99),(R Z5492 u91 91),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2772,(R Z6208 u99 99),Z2772,Z2772⟩,⟨Z3759,(R Z6814 u68 68),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R (R Z6840 u28 28) u68 68),(R u1 Z15 1)⟩,⟨(R u20 Z875 20),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7521 u88 88),(R u20 Z875 20)⟩,⟨Z1924,Z5561,Z1924,Z1924⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6276 u40 40),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z288,(R (R Z4120 u63 63) u127 127),(R Z6960 u88 88),Z288⟩,⟨Z1109,(R Z5200 u90 90),(R Z7646 u28 28),Z1109⟩,⟨(R Z2161 u46 46),Z5727,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3105,(R Z6466 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z493,(R Z4325 u91 91),(R (R Z7132 u28 28) u40 40),Z493⟩,⟨Z1476,(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z7803 u40 40),Z1476⟩,⟨(R (R Z2453 u107 107) u127 127),Z5838,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3380,(R (R Z6636 u40 40) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z703,(R Z4520 u107 107),(R Z7309 u88 88),Z703⟩,⟨Z1720,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1720,Z1720⟩,⟨Z2635,Z6036,Z2635,Z2635⟩,⟨Z3619,(R Z6760 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R (R Z6858 u40 40) u68 68),(R u65 Z32 65)⟩,⟨Z928,(R Z4946 u90 90),(R Z7558 u40 40),Z928⟩,⟨Z1968,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z6350,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4215 u106 106),(R (R Z6982 u28 28) u88 88),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z5234 u63 63) u127 127),(R Z7710 u88 88),(R u7 Z1143 7)⟩,⟨Z2250,(R (R Z5755 u106 106) u107 107),Z2250,Z2250⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6506 u88 88) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4363 u91 91),Z7173,(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1547 u90 90),(R Z5344 u90 90),(R Z7846 u40 40),(R Z1547 u90 90)⟩,⟨Z2498,(R (R Z5868 u63 63) u127 127),Z2498,Z2498⟩,⟨Z3430,(R Z6686 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),(R Z4566 u106 106),Z7367,(R u71 Z740 71)⟩,⟨(R Z1763 u106 106),(R (R (R Z5453 u63 63) u91 91) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u20 Z2676 20),Z6100,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3670,(R (R Z6783 u28 28) u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3931,(R (R Z6877 u40 40) u68 68),(R u65 Z68 65)⟩,⟨(R u20 Z989 20),Z4979,(R Z7588 u28 28),(R u20 Z989 20)⟩,⟨(R u71 Z2012 71),(R (R Z5663 u106 106) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z6390,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4252 u63 63) u127 127),(R Z7020 u99 99),(R u7 Z336 7)⟩,⟨(R u56 Z1202 56),Z5263,(R Z7738 u28 28),(R u56 Z1202 56)⟩,⟨Z2313,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2313,Z2313⟩,⟨(R u126 Z3208 126),(R Z6530 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z635,Z4423,Z7219,Z635⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5368 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),(R Z5974 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3512,(R Z6722 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R Z784 u12 12),(R Z4614 u107 107),(R Z7424 u28 28),(R Z784 u12 12)⟩,⟨Z1827,(R (R Z5474 u91 91) u107 107),Z1827,Z1827⟩,⟨(R (R Z2718 u84 84) u120 120),Z6176,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3727,(R (R Z6801 u40 40) u68 68),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4078,Z6920,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5032 u117 117),Z7610,(R Z1074 u117 117)⟩,⟨(R Z2080 u120 120),(R (R Z5697 u63 63) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3018,(R Z6422 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4282 u90 90),Z7091,(R u65 Z424 65)⟩,⟨Z1353,Z5287,(R (R Z7760 u28 28) u40 40),Z1353⟩,⟨(R u126 Z2384 126),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3331,Z6580,Z3331,Z3331⟩⟩,⟨⟨Z679,Z4471,(R (R Z7250 u28 28) u99 99),Z679⟩,⟨Z1655,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1655,Z1655⟩,⟨Z2596,(R (R Z6002 u68 68) u99 99),Z2596,Z2596⟩,⟨Z3579,(R (R Z6743 u40 40) u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4672 u63 63) u127 127),(R Z7496 u40 40),(R u1 Z819 1)⟩,⟨(R Z1870 u68 68),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u62 Z2781 62),Z6222,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3764,(R (R Z6819 u28 28) u68 68),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R (R Z6844 u28 28) u68 68),(R u65 Z20 65)⟩,⟨Z882,(R (R Z4731 u63 63) u127 127),(R Z7527 u28 28),Z882⟩,⟨(R Z1949 u46 46),(R Z5573 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6296,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z293,(R Z4194 u91 91),Z6965,Z293⟩,⟨(R Z1123 u88 88),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R (R Z7690 u28 28) u88 88) u99 99),(R Z1123 u88 88)⟩,⟨Z2196,(R Z5734 u117 117),Z2196,Z2196⟩,⟨Z3115,(R Z6476 u40 40),Z3115,Z3115⟩⟩,⟨⟨Z519,(R (R Z4332 u91 91) u106 106),(R Z7145 u99 99),Z519⟩,⟨Z1490,(R (R Z5316 u90 90) u91 91),(R Z7811 u40 40),Z1490⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5843 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3386,(R Z6644 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4530,(R Z7322 u28 28),(R u7 Z710 7)⟩,⟨Z1729,(R (R Z5427 u91 91) u117 117),Z1729,Z1729⟩,⟨Z2646,Z6049,Z2646,Z2646⟩,⟨Z3642,(R (R Z6768 u68 68) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R (R Z6863 u68 68) u99 99),(R u1 Z36 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4955 u91 91),Z7566,(R (R Z967 u84 84) u91 91)⟩,⟨Z1973,(R (R Z5637 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u57 Z2944 57),(R Z6360 u88 88),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4223,(R Z6988 u88 88),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5241,(R (R Z7716 u88 88) u99 99),(R u7 Z1149 7)⟩,⟨Z2259,(R Z5761 u106 106),Z2259,Z2259⟩,⟨(R u126 Z3195 126),(R (R Z6514 u40 40) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4370,Z7189,(R u76 (R Z597 u68 68) 76)⟩,⟨Z1558,(R Z5352 u90 90),Z1558,Z1558⟩,⟨Z2504,(R Z5915 u28 28),Z2504,Z2504⟩,⟨Z3446,Z6704,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),(R Z4583 u106 106),(R Z7388 u40 40),(R u71 Z748 71)⟩,⟨Z1771,(R Z5459 u91 91),Z1771,Z1771⟩,⟨(R u20 Z2681 20),Z6112,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3675,(R Z6787 u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z3967,(R Z6881 u68 68),Z88⟩,⟨Z1032,Z4997,(R (R Z7592 u28 28) u40 40),Z1032⟩,⟨(R u71 Z2023 71),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6400,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4260 u90 90),Z7045,(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R (R Z5268 u106 106) u107 107),(R Z7744 u28 28),(R u57 Z1244 57)⟩,⟨Z2330,(R Z5789 u107 107),Z2330,Z2330⟩,⟨(R u126 Z3303 126),(R Z6538 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z649,(R Z4435 u107 107),Z7224,Z649⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2563,(R Z5980 u68 68),Z2563,Z2563⟩,⟨Z3530,(R (R Z6726 u40 40) u68 68),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z790 76),(R Z4636 u117 117),(R Z7442 u88 88),(R u76 Z790 76)⟩,⟨Z1834,(R (R Z5479 u91 91) u107 107),Z1834,Z1834⟩,⟨Z2726,Z6188,Z2726,Z2726⟩,⟨Z3737,(R Z6806 u68 68),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4084 u106 106),Z6926,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5040,(R Z7616 u99 99),Z1079⟩,⟨(R u57 Z2086 57),(R (R Z5707 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6432 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4292 u90 90),Z7099,(R u65 Z431 65)⟩,⟨Z1360,Z5292,(R Z7768 u28 28),Z1360⟩,⟨Z2401,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2401,Z2401⟩,⟨Z3339,Z6600,Z3339,Z3339⟩⟩,⟨⟨Z684,Z4486,(R Z7258 u99 99),Z684⟩,⟨Z1659,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1659,Z1659⟩,⟨Z2607,(R (R Z6010 u40 40) u68 68),Z2607,Z2607⟩,⟨Z3594,(R Z6747 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),Z4686,(R Z7501 u88 88),(R u65 Z843 65)⟩,⟨Z1893,Z5509,Z1893,Z1893⟩,⟨(R u62 Z2789 62),Z6236,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3782,(R (R Z6824 u40 40) u68 68),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R Z6848 u68 68),(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4924,(R Z7539 u99 99),(R (R Z912 u84 84) u90 90)⟩,⟨Z1953,(R (R Z5586 u63 63) u127 127),Z1953,Z1953⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6308 u88 88),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z298,Z4199,Z6969,Z298⟩,⟨Z1127,(R Z5216 u91 91),(R (R Z7696 u28 28) u88 88),Z1127⟩,⟨Z2210,Z5741,Z2210,Z2210⟩,⟨Z3119,Z6490,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z576 76),(R Z4340 u91 91),(R Z7152 u99 99),(R u76 Z576 76)⟩,⟨Z1498,(R (R Z5320 u90 90) u91 91),(R (R Z7824 u40 40) u99 99),Z1498⟩,⟨Z2485,(R (R Z5852 u63 63) u127 127),Z2485,Z2485⟩,⟨Z3413,(R Z6652 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),(R Z4540 u117 117),Z7329,(R u7 Z719 7)⟩,⟨Z1744,(R Z5436 u91 91),Z1744,Z1744⟩,⟨(R Z2663 u99 99),(R Z6060 u88 88),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3651,(R (R Z6772 u68 68) u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R (R Z6867 u68 68) u99 99),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R Z4959 u91 91),Z7572,(R u20 Z973 20)⟩,⟨Z1977,(R (R Z5646 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2948 57),(R Z6374 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4234,(R (R Z6996 u28 28) u40 40),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5249 u107 107),(R (R Z7725 u40 40) u88 88),(R u71 Z1172 71)⟩,⟨(R u76 Z2286 76),(R Z5768 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3200 126),(R Z6519 u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z620,Z4392,Z7199,Z620⟩,⟨(R Z1577 u63 63),(R Z5357 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2509 57),(R Z5958 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,(R Z6714 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4590 u107 107),(R Z7400 u88 88),Z758⟩,⟨Z1789,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1789,Z1789⟩,⟨Z2694,(R Z6126 u88 88),Z2694,Z2694⟩,⟨Z3710,(R Z6791 u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u90 90),(R Z6894 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R (R Z5011 u63 63) u127 127),(R Z7596 u28 28),Z1046⟩,⟨Z2061,(R Z5678 u107 107),Z2061,Z2061⟩,⟨(R u121 Z2964 121),(R Z6408 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R Z4267 u90 90),(R Z7061 u99 99),Z387⟩,⟨(R u121 Z1279 121),(R (R Z5273 u106 106) u117 117),(R (R (R Z7749 u28 28) u40 40) u99 99),(R u121 Z1279 121)⟩,⟨Z2339,(R Z5796 u107 107),Z2339,Z2339⟩,⟨Z3318,(R Z6548 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z653,Z4447,(R (R Z7238 u28 28) u88 88),Z653⟩,⟨Z1633,(R (R Z5377 u90 90) u106 106),Z1633,Z1633⟩,⟨Z2579,(R (R Z5990 u28 28) u68 68),Z2579,Z2579⟩,⟨Z3564,(R Z6731 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z798,(R (R Z4647 u63 63) u127 127),(R Z7456 u40 40),Z798⟩,⟨Z1855,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1855,Z1855⟩,⟨Z2738,Z6200,Z2738,Z2738⟩,⟨Z3754,(R Z6810 u68 68),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z265,Z4095,Z6938,Z265⟩,⟨Z1095,(R (R Z5046 u63 63) u127 127),(R Z7625 u40 40),Z1095⟩,⟨(R u57 Z2095 57),(R Z5715 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6444,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z450,(R Z4307 u90 90),Z7104,Z450⟩,⟨(R u76 Z1439 76),(R (R Z5297 u63 63) u127 127),(R Z7778 u99 99),(R u76 Z1439 76)⟩,⟨(R Z2427 u63 63),(R (R Z5822 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3353,(R Z6611 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z692,Z4494,Z7269,Z692⟩,⟨(R u1 Z1674 1),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2612,(R Z6016 u68 68),Z2612,Z2612⟩,⟨Z3609,(R Z6751 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4691 u63 63) u127 127),(R (R Z7512 u28 28) u88 88),(R u65 Z851 65)⟩,⟨Z1899,(R (R Z5520 u63 63) u127 127),Z1899,Z1899⟩,⟨(R u126 Z2816 126),Z6248,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3789,(R (R (R Z6832 u68 68) u88 88) u99 99),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R (R Z6837 u68 68) u88 88),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4707 u63 63) u127 127),(R (R Z7517 u40 40) u88 88),Z864⟩,⟨(R Z1921 u117 117),(R (R (R Z5550 u63 63) u106 106) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2832 56),(R Z6266 u99 99),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z271,Z4115,Z6950,Z271⟩,⟨(R Z1102 u30 30),(R (R Z5193 u90 90) u91 91),(R (R Z7633 u28 28) u88 88),(R Z1102 u30 30)⟩,⟨(R Z2157 u46 46),(R Z5720 u107 107),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6460,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4318 u91 91),(R (R Z7123 u40 40) u88 88),(R u76 Z467 76)⟩,⟨(R Z1470 u30 30),(R Z5303 u117 117),(R Z7799 u99 99),(R Z1470 u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5833 u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3375,Z6628,Z3375,Z3375⟩⟩,⟨⟨Z700,(R Z4514 u106 106),(R Z7297 u28 28),Z700⟩,⟨(R u65 Z1703 65),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z6026 u68 68),Z2623,Z2623⟩,⟨Z3615,(R (R Z6757 u68 68) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R Z6853 u68 68),(R u65 Z29 65)⟩,⟨(R u20 Z919 20),(R (R Z4936 u63 63) u127 127),(R Z7550 u99 99),(R u20 Z919 20)⟩,⟨Z1962,(R Z5615 u106 106),Z1962,Z1962⟩,⟨(R u57 Z2936 57),(R Z6332 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4208,(R Z6977 u40 40),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5223,(R (R Z7707 u40 40) u88 88),(R u7 Z1137 7)⟩,⟨Z2245,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6500 u88 88),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4354 u91 91) u117 117),(R Z7165 u40 40),(R u76 Z585 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z7834 u40 40),(R u126 Z1541 126)⟩,⟨Z2491,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2491,Z2491⟩,⟨Z3425,(R Z6680 u40 40),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4556 u106 106) u107 107),(R (R Z7355 u28 28) u99 99),(R u71 Z733 71)⟩,⟨(R Z1760 u106 106),(R Z5446 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u20 Z2670 20),Z6080,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3665,(R Z6780 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3915 u91 91),(R (R Z6874 u40 40) u68 68),(R u1 Z45 1)⟩,⟨(R u20 Z982 20),Z4967,(R Z7584 u88 88),(R u20 Z982 20)⟩,⟨(R u7 Z1996 7),(R Z5659 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z6383 u40 40),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4247,(R Z7011 u40 40),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5260,(R Z7733 u28 28),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2306,(R Z5777 u106 106),Z2306,Z2306⟩,⟨(R u126 Z3205 126),(R Z6526 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z629,(R (R Z4418 u63 63) u127 127),(R Z7216 u88 88),Z629⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5363 u90 90) u106 106),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2525 57),(R Z5968 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3472,(R Z6719 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u12 12),(R Z4602 u107 107),Z7415,(R Z780 u12 12)⟩,⟨Z1821,(R (R Z5471 u91 91) u106 106),Z1821,Z1821⟩,⟨(R (R Z2714 u84 84) u120 120),Z6158,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3718,(R Z6798 u68 68),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,Z4074,Z6909,Z194⟩,⟨Z1070,(R (R Z5025 u107 107) u117 117),(R Z7607 u40 40),Z1070⟩,⟨(R Z2077 u120 120),Z5691,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6416,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4276 u90 90) u106 106),(R Z7084 u88 88),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5280 u107 107),(R Z7756 u28 28),(R Z1312 u28 28)⟩,⟨Z2347,(R Z5802 u107 107),Z2347,Z2347⟩,⟨Z3323,(R Z6566 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4466 u63 63) u127 127),(R Z7245 u88 88),(R (R Z676 u30 30) u46 46)⟩,⟨Z1651,(R (R Z5383 u90 90) u107 107),Z1651,Z1651⟩,⟨Z2586,(R Z5998 u68 68),Z2586,Z2586⟩,⟨Z3572,(R Z6740 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z811,Z4666,(R Z7490 u88 88),Z811⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R (R Z5493 u63 63) u91 91) u127 127),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6212,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3760,(R Z6816 u68 68),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R (R (R Z6841 u28 28) u68 68) u99 99),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7522 u28 28),(R u20 Z877 20)⟩,⟨Z1931,(R (R Z5565 u63 63) u127 127),Z1931,Z1931⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6281,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z290,(R Z4190 u90 90),(R Z6961 u28 28),Z290⟩,⟨Z1112,(R Z5201 u90 90),(R Z7650 u28 28),Z1112⟩,⟨(R Z2162 u46 46),(R Z5728 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3106,(R Z6468 u99 99),Z3106,Z3106⟩⟩,⟨⟨(R Z514 u12 12),(R Z4327 u91 91),(R Z7134 u28 28),(R Z514 u12 12)⟩,⟨Z1481,(R (R Z5312 u63 63) u127 127),(R Z7808 u40 40),Z1481⟩,⟨Z2454,(R Z5839 u117 117),Z2454,Z2454⟩,⟨Z3382,(R Z6638 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z704,Z4524,Z7312,Z704⟩,⟨Z1723,(R Z5419 u91 91),Z1723,Z1723⟩,⟨Z2637,Z6040,Z2637,Z2637⟩,⟨Z3620,(R Z6761 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R Z6859 u68 68),(R u65 Z33 65)⟩,⟨Z943,(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7559 u40 40),Z943⟩,⟨Z1969,(R (R Z5631 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2941 57),Z6352,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4216 u106 106),(R Z6983 u88 88),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5235,(R (R (R Z7713 u40 40) u88 88) u99 99),(R u7 Z1145 7)⟩,⟨Z2253,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6508 u88 88) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4364 u91 91),Z7175,(R u76 (R Z594 u68 68) 76)⟩,⟨Z1553,(R Z5346 u90 90),Z7849,Z1553⟩,⟨Z2501,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2501,Z2501⟩,⟨Z3441,(R Z6688 u40 40),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),(R Z4570 u106 106),(R Z7370 u99 99),(R u71 Z742 71)⟩,⟨(R Z1764 u106 106),(R Z5456 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2677 56),Z6102,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3671,(R Z6784 u68 68),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3935 u106 106),(R Z6878 u68 68),(R u65 Z69 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z4986,(R Z7589 u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2013 71),(R Z5665 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z6392,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4254 u90 90) u91 91),Z7024,(R u7 Z337 7)⟩,⟨Z1235,(R Z5264 u117 117),(R (R Z7741 u28 28) u99 99),Z1235⟩,⟨(R Z2316 u46 46),(R (R Z5784 u106 106) u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3209 126),(R Z6532 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z644,(R Z4430 u106 106),(R Z7220 u99 99),Z644⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5369 u90 90) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R Z5976 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z6723 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z785 76),(R Z4615 u107 107),(R Z7436 u88 88),(R u76 Z785 76)⟩,⟨Z1828,(R (R Z5475 u91 91) u107 107),Z1828,Z1828⟩,⟨Z2722,Z6180,Z2722,Z2722⟩,⟨Z3729,(R Z6802 u68 68),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R Z6921 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5035 u63 63) u127 127),(R (R Z7613 u40 40) u99 99),(R Z1075 u117 117)⟩,⟨(R Z2081 u120 120),(R Z5698 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6424 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4284 u90 90),Z7092,(R u65 Z427 65)⟩,⟨Z1355,(R Z5288 u117 117),(R (R Z7761 u28 28) u40 40),Z1355⟩,⟨(R u126 Z2388 126),(R (R Z5807 u107 107) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3333,(R Z6584 u40 40),Z3333,Z3333⟩⟩,⟨⟨Z680,(R Z4474 u106 106),(R (R Z7252 u28 28) u40 40),Z680⟩,⟨(R Z1656 u88 88),(R Z5392 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2598,(R (R Z6004 u68 68) u99 99),Z2598,Z2598⟩,⟨Z3589,(R Z6744 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z821 1),Z4674,Z7497,(R u1 Z821 1)⟩,⟨Z1871,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1871,Z1871⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6224,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3776,(R Z6820 u68 68),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R (R Z6845 u28 28) u68 68),(R u65 Z21 65)⟩,⟨Z897,(R (R Z4732 u63 63) u127 127),(R Z7528 u28 28),Z897⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5576 u63 63) u127 127),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6300,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R Z4195 u91 91),(R Z6966 u40 40),Z294⟩,⟨(R Z1124 u88 88),(R Z5209 u91 91),(R (R (R Z7692 u28 28) u40 40) u88 88),(R Z1124 u88 88)⟩,⟨Z2198,(R (R Z5737 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3116,Z6482,Z3116,Z3116⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4334 u91 91) u107 107),(R Z7147 u40 40),(R (R Z545 u91 91) u107 107)⟩,⟨Z1495,(R (R (R Z5317 u90 90) u91 91) u106 106),Z7812,Z1495⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z5846 u63 63) u127 127),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3388,(R Z6646 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4531,Z7323,(R u7 Z713 7)⟩,⟨Z1732,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1732,Z1732⟩,⟨(R Z2660 u99 99),Z6051,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3644,(R (R Z6769 u28 28) u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R (R (R Z6864 u40 40) u68 68) u99 99),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4956 u91 91) u106 106),(R Z7567 u88 88),(R (R Z968 u84 84) u91 91)⟩,⟨Z1974,Z5638,Z1974,Z1974⟩,⟨(R u57 Z2945 57),(R Z6363 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,(R Z6990 u88 88),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5243 u117 117),(R (R Z7718 u40 40) u88 88),(R u71 Z1167 71)⟩,⟨(R Z2264 u12 12),(R (R Z5764 u106 106) u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3197 126),(R (R Z6515 u40 40) u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4375,(R Z7191 u88 88),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1564,(R (R Z5353 u90 90) u106 106),Z1564,Z1564⟩,⟨Z2505,Z5930,Z2505,Z2505⟩,⟨Z3447,Z6708,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z7390 u40 40),(R u71 Z749 71)⟩,⟨Z1773,(R (R Z5460 u91 91) u117 117),Z1773,Z1773⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6118,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3677,(R (R Z6788 u40 40) u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R Z6883 u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z4998 u117 117),(R Z7593 u28 28),Z1038⟩,⟨(R Z2024 u99 99),(R Z5673 u107 107),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2961 121),Z6404,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4262 u90 90),(R Z7046 u99 99),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5269 u106 106),(R Z7745 u28 28),(R u57 Z1248 57)⟩,⟨Z2332,(R (R Z5792 u107 107) u117 117),Z2332,Z2332⟩,⟨(R u126 Z3306 126),(R Z6539 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z650,Z4438,Z7225,Z650⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5374 u90 90) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2566,(R Z5984 u68 68),Z2566,Z2566⟩,⟨Z3531,(R Z6727 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z795 76),Z4643,(R Z7445 u28 28),(R u76 Z795 76)⟩,⟨Z1838,(R (R (R (R Z5480 u63 63) u91 91) u107 107) u127 127),Z1838,Z1838⟩,⟨Z2731,(R Z6190 u88 88),Z2731,Z2731⟩,⟨Z3738,(R (R Z6807 u68 68) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4086 u107 107),Z6929,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5041 u63 63) u127 127),(R Z7618 u40 40),Z1082⟩,⟨(R u57 Z2089 57),(R Z5710 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6436,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4294 u90 90),(R Z7100 u99 99),Z436⟩,⟨Z1361,Z5293,(R Z7769 u99 99),Z1361⟩,⟨Z2402,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2402,Z2402⟩,⟨Z3341,(R Z6602 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z685,Z4487,Z7261,Z685⟩,⟨(R u1 Z1663 1),(R Z5397 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R (R Z6011 u40 40) u68 68),Z2608,Z2608⟩,⟨Z3595,(R Z6748 u68 68),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R Z7502 u28 28),(R u65 Z845 65)⟩,⟨Z1894,Z5513,Z1894,Z1894⟩,⟨(R u62 Z2790 62),Z6240,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,(R (R (R Z6829 u28 28) u68 68) u88 88),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R (R Z6849 u68 68) u99 99),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z4927 u106 106),Z7540,(R Z913 u84 84)⟩,⟨Z1954,(R (R Z5597 u63 63) u127 127),Z1954,Z1954⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6316,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4200,(R Z6972 u28 28),(R u7 Z304 7)⟩,⟨(R Z1128 u88 88),(R Z5217 u91 91),(R (R Z7698 u88 88) u99 99),(R Z1128 u88 88)⟩,⟨Z2212,(R (R Z5742 u63 63) u127 127),Z2212,Z2212⟩,⟨Z3120,Z6492,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z578 76),(R Z4342 u91 91),(R (R Z7153 u40 40) u99 99),(R u76 Z578 76)⟩,⟨Z1499,(R (R Z5321 u90 90) u91 91),(R (R Z7825 u40 40) u99 99),Z1499⟩,⟨Z2487,(R Z5853 u117 117),Z2487,Z2487⟩,⟨Z3415,(R Z6656 u40 40),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),Z4547,(R Z7333 u28 28),(R u7 Z720 7)⟩,⟨Z1750,(R Z5437 u91 91),Z1750,Z1750⟩,⟨(R Z2664 u99 99),Z6068,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3653,(R Z6773 u68 68),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R (R Z6868 u68 68) u99 99),(R u1 Z41 1)⟩,⟨(R u20 Z974 20),(R Z4960 u91 91),Z7575,(R u20 Z974 20)⟩,⟨(R u7 Z1990 7),(R Z5648 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z6376 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4238 u117 117),(R Z6998 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5253,(R (R Z7726 u40 40) u88 88),(R u71 Z1174 71)⟩,⟨(R u76 Z2287 76),(R (R Z5770 u106 106) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3201 126),(R Z6520 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z621,Z4399,Z7203,Z621⟩,⟨(R Z1579 u63 63),(R Z5358 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2512 57),(R Z5960 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3458,(R Z6715 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z768,(R Z4592 u107 107),Z7403,Z768⟩,⟨Z1790,(R (R Z5465 u91 91) u106 106),Z1790,Z1790⟩,⟨Z2695,(R Z6128 u88 88),Z2695,Z2695⟩,⟨Z3712,(R Z6793 u68 68),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4060 u90 90),Z6901,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5012 u106 106) u107 107),(R Z7598 u99 99),Z1049⟩,⟨Z2067,(R (R (R Z5679 u63 63) u107 107) u127 127),Z2067,Z2067⟩,⟨Z2965,(R Z6409 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z389 1),(R Z4268 u90 90),Z7070,(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5275 u106 106),(R (R Z7750 u28 28) u99 99),(R u121 Z1280 121)⟩,⟨Z2342,(R Z5797 u107 107),Z2342,Z2342⟩,⟨Z3319,(R (R Z6549 u28 28) u40 40),Z3319,Z3319⟩⟩,⟨⟨Z654,Z4450,(R Z7240 u88 88),Z654⟩,⟨Z1638,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1638,Z1638⟩,⟨Z2581,(R (R Z5991 u28 28) u68 68),Z2581,Z2581⟩,⟨Z3566,(R Z6733 u68 68),Z3566,Z3566⟩⟩,⟨⟨Z799,(R (R Z4648 u63 63) u127 127),Z7464,Z799⟩,⟨Z1856,(R Z5488 u91 91),Z1856,Z1856⟩,⟨Z2740,Z6202,Z2740,Z2740⟩,⟨Z3756,(R (R Z6811 u68 68) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z267,Z4096,(R Z6939 u99 99),Z267⟩,⟨(R Z1097 u30 30),(R Z5047 u117 117),Z7627,(R Z1097 u30 30)⟩,⟨(R u121 Z2126 121),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6446,Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4308 u90 90),Z7105,Z459⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5298,(R Z7779 u99 99),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2429,(R Z5824 u117 117),Z2429,Z2429⟩,⟨Z3355,Z6616,Z3355,Z3355⟩⟩,⟨⟨Z693,Z4496,(R (R Z7273 u40 40) u99 99),Z693⟩,⟨(R u1 Z1675 1),(R Z5403 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z6018 u68 68),Z2613,Z2613⟩,⟨Z3610,(R (R Z6753 u68 68) u88 88),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4692 u63 63) u127 127),(R Z7513 u88 88),(R u65 Z853 65)⟩,⟨Z1902,Z5527,Z1902,Z1902⟩,⟨(R u126 Z2818 126),(R Z6252 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3801,(R (R Z6833 u68 68) u88 88),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R (R Z6838 u68 68) u88 88),(R u1 Z7 1)⟩,⟨(R u20 Z866 20),(R (R Z4708 u63 63) u127 127),(R Z7518 u88 88),(R u20 Z866 20)⟩,⟨(R Z1922 u117 117),(R (R Z5555 u107 107) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,(R Z6268 u99 99),Z2837,Z2837⟩⟩,⟨⟨Z272,(R (R Z4118 u63 63) u127 127),Z6957,Z272⟩,⟨Z1107,(R Z5195 u90 90),(R Z7641 u88 88),Z1107⟩,⟨(R Z2159 u46 46),(R (R Z5721 u107 107) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3102,Z6462,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z477 76),(R Z4319 u91 91),(R Z7126 u88 88),(R u76 Z477 76)⟩,⟨(R Z1472 u30 30),(R (R Z5306 u63 63) u127 127),(R Z7800 u99 99),(R Z1472 u30 30)⟩,⟨(R Z2451 u127 127),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3376,(R Z6632 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z701,(R Z4516 u106 106),(R Z7300 u99 99),Z701⟩,⟨(R u65 Z1704 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6028 u68 68),Z2632,Z2632⟩,⟨Z3616,(R Z6758 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R (R Z6856 u68 68) u99 99),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),(R (R Z4937 u90 90) u91 91),(R Z7552 u40 40),(R u20 Z922 20)⟩,⟨Z1963,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1963,Z1963⟩,⟨(R u57 Z2938 57),Z6340,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4212,Z6979,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5227,(R Z7708 u88 88),(R u7 Z1139 7)⟩,⟨Z2247,(R (R Z5752 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6502 u88 88),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4356 u91 91) u117 117),Z7168,(R u76 Z588 76)⟩,⟨(R u126 Z1542 126),(R Z5341 u90 90),(R Z7843 u40 40),(R u126 Z1542 126)⟩,⟨Z2495,(R (R Z5862 u63 63) u127 127),Z2495,Z2495⟩,⟨Z3427,(R Z6682 u40 40),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),(R Z4562 u106 106),(R (R Z7357 u28 28) u40 40),(R u71 Z736 71)⟩,⟨Z1761,(R Z5449 u91 91),Z1761,Z1761⟩,⟨(R u56 Z2672 56),(R Z6084 u40 40),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3666,(R Z6781 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3919,(R (R Z6875 u40 40) u68 68),(R u65 Z66 65)⟩,⟨(R u20 Z983 20),(R Z4969 u106 106),(R Z7586 u88 88),(R u20 Z983 20)⟩,⟨(R u7 Z1997 7),Z5661,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z6384 u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,Z4248,Z7014,Z334⟩,⟨(R u56 Z1197 56),Z5261,(R (R Z7734 u28 28) u99 99),(R u56 Z1197 56)⟩,⟨Z2308,(R (R (R Z5778 u63 63) u106 106) u127 127),Z2308,Z2308⟩,⟨(R u126 Z3206 126),(R Z6527 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z631,(R (R Z4419 u63 63) u127 127),(R Z7217 u28 28),Z631⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5364 u90 90) u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),(R Z5970 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,(R (R Z6720 u68 68) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R Z781 u12 12),(R Z4603 u107 107),(R Z7416 u99 99),(R Z781 u12 12)⟩,⟨Z1822,(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),Z1822,Z1822⟩,⟨(R (R Z2715 u84 84) u120 120),Z6168,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3719,(R (R Z6799 u68 68) u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4075,Z6918,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5027 u107 107),Z7608,(R Z1072 u117 117)⟩,⟨Z2078,(R (R Z5692 u63 63) u127 127),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6418,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4278 u90 90) u107 107),(R Z7085 u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5283 u107 107),(R Z7757 u28 28),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z5803 u107 107) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3324,Z6572,Z3324,Z3324⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4467 u63 63) u127 127),(R Z7246 u88 88),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1653 u88 88),(R (R Z5384 u90 90) u107 107),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2589,(R Z6000 u68 68),Z2589,Z2589⟩,⟨Z3574,(R (R Z6741 u68 68) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4670 u63 63) u127 127),(R Z7491 u28 28),(R u1 Z814 1)⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z5494 u91 91),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u62 Z2777 62),(R Z6216 u40 40),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3762,(R Z6817 u68 68),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R (R Z6842 u28 28) u68 68),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z7524 u28 28) u99 99),(R u20 Z879 20)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5568 u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6284,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z291,(R Z4191 u90 90),Z6963,Z291⟩,⟨Z1119,(R (R Z5204 u90 90) u117 117),(R (R Z7688 u28 28) u88 88),Z1119⟩,⟨Z2193,Z5730,Z2193,Z2193⟩,⟨Z3107,Z6470,Z3107,Z3107⟩⟩,⟨⟨(R Z515 u12 12),(R Z4328 u91 91),(R Z7135 u28 28),(R Z515 u12 12)⟩,⟨Z1484,(R (R Z5314 u90 90) u91 91),(R Z7809 u40 40),Z1484⟩,⟨Z2461,Z5841,Z2461,Z2461⟩,⟨Z3384,(R Z6640 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4527,(R Z7313 u99 99),Z705⟩,⟨Z1724,(R Z5423 u91 91),Z1724,Z1724⟩,⟨Z2643,Z6044,Z2643,Z2643⟩,⟨Z3632,(R Z6762 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z6860 u68 68),(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4953 u91 91),(R Z7560 u40 40),(R (R Z964 u84 84) u91 91)⟩,⟨Z1971,(R Z5634 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2942 57),Z6356,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4218 u107 107),(R Z6984 u88 88),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5238 u107 107),(R (R Z7714 u88 88) u99 99),(R u7 Z1146 7)⟩,⟨Z2254,(R (R Z5759 u106 106) u107 107),Z2254,Z2254⟩,⟨(R u62 Z3181 62),(R Z6512 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4366 u63 63) u91 91) u127 127),Z7179,(R u76 Z595 76)⟩,⟨Z1554,(R Z5347 u90 90),Z1554,Z1554⟩,⟨Z2502,Z5902,Z2502,Z2502⟩,⟨Z3443,Z6690,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4576 u106 106) u117 117),(R Z7379 u99 99),(R u71 Z745 71)⟩,⟨Z1767,(R Z5457 u91 91),Z1767,Z1767⟩,⟨(R u56 Z2678 56),Z6104,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3672,(R Z6785 u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3939 u107 107),(R Z6879 u68 68),(R u65 Z70 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4990 u63 63) u127 127),(R (R Z7590 u28 28) u99 99),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2018 71),(R (R Z5668 u106 106) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6394,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4256 u90 90) u91 91),Z7040,(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5266,(R Z7742 u28 28),(R u57 Z1239 57)⟩,⟨(R Z2318 u46 46),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3210 126),(R Z6536 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z646,(R Z4431 u106 106),(R Z7222 u40 40),Z646⟩,⟨Z1606,(R Z5371 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z5977 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R (R Z6724 u68 68) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z787,(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z7437 u88 88) u99 99),Z787⟩,⟨Z1832,(R (R Z5476 u91 91) u107 107),Z1832,Z1832⟩,⟨Z2723,Z6182,Z2723,Z2723⟩,⟨Z3733,(R Z6804 u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4080,(R Z6922 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5036,(R Z7614 u99 99),Z1076⟩,⟨(R Z2082 u120 120),(R (R Z5701 u63 63) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3021 57),Z6428,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4288 u90 90),(R Z7096 u88 88),(R u65 Z428 65)⟩,⟨Z1358,Z5290,(R (R Z7762 u28 28) u40 40),Z1358⟩,⟨(R u126 Z2390 126),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3335,Z6592,Z3335,Z3335⟩⟩,⟨⟨Z681,(R Z4478 u107 107),(R Z7254 u28 28),Z681⟩,⟨(R Z1657 u88 88),(R (R Z5393 u90 90) u117 117),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2602,(R Z6006 u68 68),Z2602,Z2602⟩,⟨Z3591,(R Z6745 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R Z4679 u117 117),Z7499,(R u1 Z823 1)⟩,⟨Z1879,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6228,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3778,(R (R Z6822 u68 68) u99 99),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R (R Z6846 u28 28) u68 68),(R u65 Z22 65)⟩,⟨Z909,(R Z4921 u90 90),(R Z7529 u28 28),Z909⟩,⟨Z1951,(R (R Z5580 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u56 Z2885 56),Z6304,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z295,(R Z4196 u91 91),Z6967,Z295⟩,⟨(R Z1125 u88 88),(R Z5210 u91 91),(R (R Z7693 u28 28) u88 88),(R Z1125 u88 88)⟩,⟨Z2202,Z5738,Z2202,Z2202⟩,⟨Z3117,Z6484,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4335 u91 91) u107 107),Z7148,(R u76 Z573 76)⟩,⟨Z1496,(R (R (R Z5318 u90 90) u91 91) u107 107),Z7813,Z1496⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5848 u117 117),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3390,(R Z6648 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R Z4537 u117 117),(R Z7325 u99 99),(R u7 Z714 7)⟩,⟨Z1735,(R Z5431 u91 91),Z1735,Z1735⟩,⟨Z2661,Z6052,Z2661,Z2661⟩,⟨Z3645,(R Z6770 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R (R Z6865 u68 68) u99 99),(R u1 Z38 1)⟩,⟨(R Z969 u91 91),(R (R Z4957 u91 91) u107 107),(R Z7568 u28 28),(R Z969 u91 91)⟩,⟨Z1975,(R (R Z5642 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z6368,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4228,(R Z6993 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5245,(R (R Z7723 u40 40) u88 88),(R u71 Z1169 71)⟩,⟨(R Z2267 u12 12),(R Z5766 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3198 126),(R (R Z6516 u40 40) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,(R Z4383 u106 106),Z7193,Z599⟩,⟨Z1565,(R (R Z5354 u90 90) u107 107),Z1565,Z1565⟩,⟨Z2506,(R Z5954 u68 68),Z2506,Z2506⟩,⟨Z3452,Z6710,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7391 u40 40),(R u71 Z751 71)⟩,⟨Z1787,(R Z5462 u91 91),Z1787,Z1787⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6120,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3707,(R Z6789 u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,Z6889,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R (R Z5001 u63 63) u127 127),(R Z7594 u28 28),Z1041⟩,⟨Z2057,(R Z5674 u107 107),Z2057,Z2057⟩,⟨(R u121 Z2962 121),(R Z6406 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4263 u90 90),Z7056,(R u71 Z364 71)⟩,⟨(R u57 Z1250 57),(R Z5271 u106 106),(R Z7746 u28 28),(R u57 Z1250 57)⟩,⟨Z2334,(R Z5794 u107 107),Z2334,Z2334⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6542 u28 28) u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z651,Z4440,(R Z7228 u28 28),Z651⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5375 u90 90) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2570,(R (R Z5986 u68 68) u88 88),Z2570,Z2570⟩,⟨Z3534,(R Z6728 u68 68),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4645 u63 63) u127 127),(R (R Z7446 u28 28) u99 99),(R u76 Z796 76)⟩,⟨(R Z1843 u40 40),(R (R Z5484 u91 91) u117 117),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2732,(R Z6192 u88 88),Z2732,Z2732⟩,⟨Z3739,(R (R Z6808 u28 28) u68 68),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z247,(R Z4087 u107 107),Z6931,Z247⟩,⟨Z1083,Z5042,(R Z7623 u40 40),Z1083⟩,⟨(R u57 Z2091 57),(R Z5712 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),Z6440,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R (R Z4300 u90 90) u117 117),(R Z7102 u40 40),Z440⟩,⟨(R Z1363 u28 28),(R Z5294 u117 117),Z7772,(R Z1363 u28 28)⟩,⟨Z2423,Z5818,Z2423,Z2423⟩,⟨Z3351,(R Z6604 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z686,Z4488,Z7262,Z686⟩,⟨(R u1 Z1666 1),(R (R Z5399 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,(R (R Z6012 u40 40) u68 68),Z2610,Z2610⟩,⟨Z3596,(R Z6749 u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4689 u63 63) u127 127),Z7503,(R u65 Z847 65)⟩,⟨Z1895,Z5516,Z1895,Z1895⟩,⟨(R u62 Z2792 62),Z6244,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3784,(R (R Z6830 u68 68) u88 88),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R Z6850 u68 68),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4929,Z7544,(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,Z5601,Z1957,Z1957⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6320,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4202,Z6973,(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5218 u91 91) u117 117),(R Z7701 u88 88),Z1129⟩,⟨Z2242,(R Z5743 u117 117),Z2242,Z2242⟩,⟨Z3121,(R (R Z6494 u28 28) u88 88),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z579 76),(R Z4344 u91 91),(R Z7154 u99 99),(R u76 Z579 76)⟩,⟨(R u126 Z1530 126),(R (R Z5322 u90 90) u91 91),(R Z7827 u99 99),(R u126 Z1530 126)⟩,⟨Z2488,Z5855,Z2488,Z2488⟩,⟨Z3417,Z6664,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4551 u63 63) u127 127),(R Z7338 u40 40),(R u7 Z722 7)⟩,⟨Z1754,(R (R Z5439 u91 91) u117 117),Z1754,Z1754⟩,⟨(R Z2665 u99 99),Z6072,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3656,(R (R Z6774 u40 40) u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R (R Z6869 u40 40) u68 68),(R u1 Z42 1)⟩,⟨(R u20 Z976 20),(R Z4961 u91 91),(R (R Z7578 u28 28) u88 88),(R u20 Z976 20)⟩,⟨(R u7 Z1992 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6378,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4239 u117 117),(R Z7002 u99 99),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5254 u117 117),(R Z7727 u88 88),(R u71 Z1175 71)⟩,⟨(R u76 Z2288 76),(R Z5772 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3202 126),(R Z6522 u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z623,Z4400,(R Z7204 u88 88),Z623⟩,⟨Z1581,(R (R Z5359 u90 90) u117 117),Z1581,Z1581⟩,⟨(R u57 Z2515 57),(R Z5962 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3469,(R Z6716 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z774,(R Z4594 u107 107),Z7409,Z774⟩,⟨Z1791,(R (R Z5467 u91 91) u106 106),Z1791,Z1791⟩,⟨Z2700,Z6136,Z2700,Z2700⟩,⟨Z3713,(R Z6794 u68 68),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4062 u91 91),Z6904,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5015 u106 106),Z7599,Z1051⟩,⟨Z2069,(R (R Z5686 u63 63) u127 127),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4272 u90 90),(R Z7072 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5276 u63 63) u106 106) u127 127),(R (R Z7751 u28 28) u99 99),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2344,(R (R Z5798 u107 107) u117 117),Z2344,Z2344⟩,⟨Z3320,(R (R Z6550 u28 28) u40 40),Z3320,Z3320⟩⟩,⟨⟨Z657,Z4462,(R (R Z7241 u88 88) u99 99),Z657⟩,⟨Z1639,(R (R Z5380 u90 90) u106 106),Z1639,Z1639⟩,⟨Z2582,(R (R Z5992 u28 28) u68 68),Z2582,Z2582⟩,⟨Z3568,(R Z6735 u68 68),Z3568,Z3568⟩⟩,⟨⟨Z800,Z4654,Z7466,Z800⟩,⟨Z1858,(R Z5489 u91 91),Z1858,Z1858⟩,⟨Z2741,Z6204,Z2741,Z2741⟩,⟨Z3757,(R Z6812 u68 68),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z268,Z4099,Z6946,Z268⟩,⟨(R Z1098 u30 30),(R (R Z5050 u63 63) u127 127),Z7628,(R Z1098 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5717 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3092 u64 64),Z6448,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z460,(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7118 u28 28) u88 88),Z460⟩,⟨Z1447,(R Z5299 u117 117),(R Z7787 u40 40),Z1447⟩,⟨Z2431,(R (R Z5827 u63 63) u127 127),Z2431,Z2431⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩,⟨⟨Z695,Z4506,(R Z7275 u99 99),Z695⟩,⟨(R u65 Z1692 65),(R (R Z5404 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2614,(R Z6020 u68 68),Z2614,Z2614⟩,⟨Z3611,(R (R Z6754 u28 28) u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),(R Z4696 u117 117),(R Z7514 u88 88),(R u65 Z854 65)⟩,⟨Z1908,(R (R Z5531 u63 63) u127 127),Z1908,Z1908⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6256 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3803,(R (R (R Z6834 u40 40) u68 68) u88 88),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35312 ok35312)
