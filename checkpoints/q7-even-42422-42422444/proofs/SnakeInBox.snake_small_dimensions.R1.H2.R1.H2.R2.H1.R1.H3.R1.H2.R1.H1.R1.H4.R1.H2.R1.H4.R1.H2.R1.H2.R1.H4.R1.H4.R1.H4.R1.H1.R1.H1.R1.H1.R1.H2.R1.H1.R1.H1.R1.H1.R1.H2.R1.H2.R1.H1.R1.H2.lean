import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 909811793030365210) (lf 90117)) (node (lf 95668720124038) (lf 1008889885857579032) (lf 95668720124038) (lf 95668720124038)) (node (lf 7047028805) (lf 8265060173910305767468) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 9150593983432754987092) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1207006482449645572) (lf 83571944226840) (lf 855777393594843178) (lf 1207006482449645572)) (node (lf 3154468903) (lf 109961632350260) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 112158642372660) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 134702523777060) (lf 958549) (lf 958549))) (node (node (lf 117108525670547) (lf 102258474123275) (lf 8560226107782356140102) (lf 117108525670547)) (node (lf 34638576050203) (lf 123155772325984) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716375) (lf 15033172022) (lf 16577716375) (lf 16577716375)) (node (lf 3211529) (lf 6493920523659648335884) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 981896874993221643) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 981896874993221672) (lf 5033746499) (lf 5033746499)) (node (lf 6510321753) (lf 1008911878103760960) (lf 6510321753) (lf 6510321753)) (node (lf 3391797) (lf 6125057704176870785044) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3457383) (lf 7305703376888051138596) (lf 1138823)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 123156845821996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15235375275) (lf 126458467762266) (lf 15235375275) (lf 15235375275))) (node (node (lf 385035) (lf 105563586388032) (lf 8191246178216592326704) (lf 385035)) (node (lf 8781505959783715651750) (lf 10469802038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 819252) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 1103492970520854566) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1252030385236410391) (lf 102263641554998) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 846779546229620890) (lf 981879282806915112) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769369) (lf 8265006138411358617658) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326223) (lf 7453178237092054122508) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 14630871130) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 15033172008) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 116561655005256) (lf 1859747) (lf 1859747)) (node (lf 3309887) (lf 891813891221798932) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1044925280483475492) (lf 1409392645)) (node (lf 26941055131661) (lf 981868288362102808) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 6711328820) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740300070958) (lf 136354877866086) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1433759) (lf 3624206347) (lf 999907981276201030) (lf 1433759)) (node (lf 105564995944592) (lf 918839887569453120) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 900825483422728246) (lf 1745107) (lf 1745107)) (node (lf 958573) (lf 134702926594110) (lf 958573) (lf 958573))) (node (node (lf 101715094462613) (lf 1138742) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216705591) (lf 102258474139688) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 119859250413626) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 7305676342096147333132) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 126452897923174) (lf 11476967587) (lf 11476967587)) (node (lf 954875284611965060) (lf 11543150636) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 61029808136231) (lf 1117002667207360584) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 7305658333195195957270) (lf 3457353) (lf 3457353)))) (node (node (node (lf 145138219417604) (lf 3383707) (lf 1044936279760633894) (lf 145138219417604)) (node (lf 130304007577765) (lf 105563585773608) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 105559827677236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 1103478675661520916) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 94567328546860) (lf 8191291221909447508030) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 1117004868243882060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 1035940071326974006) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 1103503967784779846) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 102263037575179) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 12482723880) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 7822338327135587500096) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 7305793435686459179020) (lf 3195179) (lf 3195179))) (node (node (lf 94569074278532) (lf 83566373699608) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 9150422824656682041388) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 123158993305676) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 999881586957287446) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 828753601907441700) (lf 155659)) (node (lf 1035923583015338118) (lf 864774695634255896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485877828) (lf 8043735273822407524396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 116556689080404) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479126669) (lf 1116976279532273688) (lf 909820589123387434) (lf 112710479126669)) (node (lf 7449468967) (lf 123155772080180) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1035944469373550644) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 1103490771363348516) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 116557292929076) (lf 1044946171204403274) (lf 117108525670533)) (node (lf 11585104749883086422042) (lf 15436316774) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135254830104726) (lf 819254) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326217) (lf 7305577262904345001996) (lf 3326217) (lf 3326217))) (node (node (lf 778271) (lf 13690830859) (lf 778271) (lf 778271)) (node (lf 15235326147) (lf 112158642372648) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490641) (lf 126456722931776) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522869) (lf 7305649324896429572116) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3244399) (lf 855785095276511268) (lf 1204363)) (node (lf 10994520702001000833034) (lf 900803495069286424) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410416455883) (lf 11543543852) (lf 120410416455883) (lf 120410416455883)) (node (lf 129757540335786) (lf 15033204832) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1216014783430770698) (lf 123155772432480) (lf 1044931877553242160) (lf 1216014783430770698)) (node (lf 35737416605737) (lf 864793393506025530) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 126452293746740) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956299961) (lf 1103478677137915946) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 711652314142883974) (lf 109960223064118) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685107357) (lf 11543085096) (lf 12685107357) (lf 12685107357)) (node (lf 12691900403601361141784) (lf 109963645616186) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162391) (lf 8781343810401557757964) (lf 3162391) (lf 3162391))) (node (node (lf 6510092313) (lf 15033171979) (lf 6510092313) (lf 6510092313)) (node (lf 112713432342723) (lf 8456536104) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930430971941) (lf 119860189937736) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 882786896731209748) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 7305703377987562766374) (lf 4630814725)) (node (lf 59926672416805) (lf 8486511163792654336024) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 864793387331960884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538181550126) (lf 1103463281961631756) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 116557292929064) (lf 999913478834339920) (lf 11879456909)) (node (lf 3557187619) (lf 12886179904) (lf 3557187619) (lf 3557187619)) (node (lf 1794259) (lf 105559827677238) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 12349038680) (lf 2105581) (lf 2105581))) (node (node (lf 12349284502) (lf 9329164342) (lf 12349284502) (lf 12349284502)) (node (lf 96111964126363120197550110) (lf 116553870131240) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489179290) (lf 9150593969139103825978) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326241) (lf 828759097855049740) (lf 3326241) (lf 3326241))) (node (node (lf 12013854883) (lf 1106046) (lf 12013854883) (lf 12013854883)) (node (lf 1468216364308684866) (lf 864785690750533676) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 128108608643271) (lf 8486457149184428113996) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 891813891356016662) (lf 3293515) (lf 3293515)))) (node (node (node (lf 145140367032344) (lf 3539327) (lf 7674737338654227218470) (lf 145140367032344)) (node (lf 130303739076749) (lf 10469802024) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 981894675969933364) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 1103473178237517846) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 7674737355146901635140) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1035944472997576788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726246480931749908) (lf 1008922871206674486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 1103512764146368586) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 12886007872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744825) (lf 954868679756480552) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195727) (lf 8486421113790339317824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326251) (lf 8781559983183671934988) (lf 3326251) (lf 3326251))) (node (node (lf 94569074278532) (lf 774702702281457688) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 864785693166534700) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 126457528238156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227993) (lf 6493992588950267789338) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 8560036937906308562980) (lf 548883)) (node (lf 3288670247) (lf 10200989720) (lf 3288670247) (lf 3288670247)) (node (lf 128107132035269) (lf 116559775957036) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 14228111444) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552835717) (lf 94568470077484) (lf 101166881636400) (lf 112711552835717)) (node (lf 12819243183) (lf 136349911810100) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1008926169741606964) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 134701180977188) (lf 8523800679) (lf 8523800679))) (node (node (lf 954848892909928580) (lf 6711312395) (lf 8560289163674697580624) (lf 954848892909928580)) (node (lf 103916399583387) (lf 136349911859320) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332425) (lf 1117019159478976566) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260685) (lf 8191020978444014092300) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 116554944118795) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1035944469373550632) (lf 15235375299) (lf 15235375299)) (node (lf 17181712592) (lf 7822338331533634011208) (lf 17181712592) (lf 17181712592)) (node (lf 3473719) (lf 6272640663966070390804) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3342703) (lf 1044936279626416164) (lf 1597587)) (node (lf 11611234467) (lf 918817893578801176) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 136350985551916) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 1035951068054077536) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433745) (lf 1277963) (lf 1044939579503476798) (lf 1433745)) (node (lf 1369129474381430824) (lf 981886983817871418) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 941365585509941392) (lf 900822184887795766) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284664) (lf 134702523875376) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48929945346069) (lf 116553870131211) (lf 48929945346069) (lf 48929945346069)) (node (lf 864795044787617948) (lf 105557411659816) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 52233044189211) (lf 112162668904506) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293463) (lf 738667310608580620) (lf 3293463) (lf 3293463))) (node (node (lf 158336117375000) (lf 126453166162020) (lf 158336117375000) (lf 158336117375000)) (node (lf 112713432342661) (lf 1032232) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304280612) (lf 1008916276150272072) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195205) (lf 7674755343157132083220) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 8781442903887011250214) (lf 11074183301)) (node (lf 97318390292621) (lf 1116976278525476888) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1008908577555300404) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007735) (lf 1103478675124649996) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 6711214091) (lf 1044957171689521246) (lf 1204243)) (node (lf 3691405331) (lf 13423050824) (lf 3691405331) (lf 3691405331)) (node (lf 14698569875) (lf 1008916274136809526) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 1103509464806129726) (lf 1941693) (lf 1941693))) (node (node (lf 10404224882845061103626) (lf 954865381221548043) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864796144299262110) (lf 126450682740776) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241869901) (lf 136351925076026) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 882806691430170636) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 136348771008632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229558850871362) (lf 11543167020) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 131407277777063) (lf 8265123241897275113548) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 7305766419586253045782) (lf 3490125) (lf 3490125)))) (node (node (node (lf 352267) (lf 83571943735320) (lf 1044926379995103270) (lf 352267)) (node (lf 8707709976289488486540) (lf 10470015016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 1117002666804314164) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1103490770423824406) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 11543830572) (lf 8560199085085080240196) (lf 1220629)) (node (lf 136902151184537) (lf 119857237229658) (lf 136902151184537) (lf 136902151184537)) (node (lf 134154714497172) (lf 1117009263874179126) (lf 134154714497172) (lf 134154714497172)) (node (lf 3260675) (lf 134706147213400) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 1116998270033264704) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118384) (lf 12885426216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967070927) (lf 8265096213702441074752) (lf 14967070927) (lf 14967070927)) (node (lf 3506477) (lf 6124994653782087483412) (lf 3506477) (lf 3506477))) (node (node (lf 56628003282983) (lf 8043555118842196099096) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874311) (lf 7822320301741961707564) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 8265123246295321624660) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 7453250302382673575962) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 765702102512386084) (lf 1138821)) (node (lf 57727649128485) (lf 8264979098121896673304) (lf 57727649128485) (lf 57727649128485)) (node (lf 127556839325892) (lf 981879283478380588) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906463915) (lf 9150593986731289870426) (lf 15906463915) (lf 15906463915))) (node (node (lf 7527046280383705464964) (lf 10470088758) (lf 7305793455477668479024) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 112160655638582) (lf 16040452267) (lf 16040452267)) (node (lf 1513254010252525640) (lf 15033172020) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2040055) (lf 1103478676869480486) (lf 2040055) (lf 2040055))) (node (node (lf 30238650327059) (lf 425995) (lf 30238650327059) (lf 30238650327059)) (node (lf 102816351084699) (lf 864785690750451752) (lf 102816351084699) (lf 102816351084699)) (node (lf 48933972287513) (lf 136347898544182) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 116556688949259) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 1008926169741606952) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 112163608428616) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 747678907909849108) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 3424627) (lf 891802892078989348) (lf 106501)) (node (lf 12550758563) (lf 954846690597830680) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 109955995058228) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 15435874404) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 10470088830) (lf 107764488273988) (lf 1695883)) (node (lf 105564995961004) (lf 12483526714) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 102261292744758) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 1103496269726875696) (lf 1007707) (lf 1007707))) (node (node (lf 204821) (lf 6711328779) (lf 204821) (lf 204821)) (node (lf 35738356211759) (lf 123151745187880) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357961242) (lf 116560715481146) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 7453232280287582666764) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 136348502524004) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 954857684640104492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 109959619313736) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 828752501456273430) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3473789) (lf 909828290939273254) (lf 1237127)) (node (lf 130303739125925) (lf 136349643374616) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 102263037575220) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007715) (lf 134699570364428) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 327691) (lf 7674737351848366751806) (lf 1812127763)) (node (lf 102266595197074) (lf 1008918477186793548) (lf 102266595197074) (lf 102266595197074)) (node (lf 51132995624981) (lf 109959619084342) (lf 51132995624981) (lf 51132995624981)) (node (lf 14093884496544902529086) (lf 1103509465208782916) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102815008792731) (lf 12482723851) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935485086) (lf 864793387331960872) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 8265042170506912530496) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 101164465717260) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 85772108333080) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893181639) (lf 7822257251347178405932) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526599) (lf 9150566957436944203852) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 7674737329858134196246) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1400971) (lf 900803497418096664) (lf 855785095679164458) (lf 1400971)) (node (lf 3288719403) (lf 94568470003756) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1008918473160097844) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 747687706351681572) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 94566456066059) (lf 999906875724726340) (lf 10182836929063844724740)) (node (lf 16644513944) (lf 123155772112992) (lf 16644513944) (lf 16644513944)) (node (lf 14967005335) (lf 14630469686) (lf 14967005335) (lf 14967005335)) (node (lf 3514795) (lf 5682263784414951669772) (lf 3514795) (lf 3514795))) (node (node (lf 103364630364308) (lf 1008916274136809483) (lf 103364630364308) (lf 103364630364308)) (node (lf 1153027620096901296) (lf 1008916274136809512) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510338141) (lf 8265123235300205346880) (lf 6510338141) (lf 6510338141)) (node (lf 3244337) (lf 6051225691885624573972) (lf 3244337) (lf 3244337))) (node (node (lf 10847144907794660253730) (lf 94568200896536) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48933703852101) (lf 9150485875051465343020) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498665) (lf 981901275455766612) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539291) (lf 855768597501820954) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8560226083593100328986) (lf 155653)) (node (lf 1035923583015338118) (lf 83569595023384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 918828888695078956) (lf 5973352521) (lf 5973352521)) (node (lf 57731139051561) (lf 1008922873220038740) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9887797121270128132100) (lf 1035911486239457304) (lf 7305793452179133595690) (lf 9887797121270128132100)) (node (lf 4228243499) (lf 112160655638580) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 981901273039798324) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 101166076616740) (lf 958517) (lf 958517))) (node (node (lf 86321931657349) (lf 109960223064116) (lf 1044943972181147718) (lf 86321931657349)) (node (lf 11585104751532957909034) (lf 1278052) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16577519767) (lf 1117015860944044086) (lf 16577519767) (lf 16577519767)) (node (lf 3227913) (lf 828743704692031500) (lf 3227913) (lf 3227913))) (node (node (lf 253979) (lf 112159246549068) (lf 253979) (lf 253979)) (node (lf 13356277955) (lf 1008918473160097832) (lf 13356277955) (lf 13356277955)) (node (lf 6510321745) (lf 1035933474257403968) (lf 6510321745) (lf 6510321745)) (node (lf 3424565) (lf 6272631656766815633428) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3539303) (lf 7674638258362913259556) (lf 1204359)) (node (lf 32438747504683) (lf 864774699795087384) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500821782538) (lf 9150593961442522431532) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723248842) (lf 136354072559706) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 385055) (lf 112160655638539) (lf 909823887658270768) (lf 385055)) (node (lf 1450033) (lf 1278006) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 136347495727156) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583256) (lf 1103496269055787046) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1252030385236402194) (lf 102258474139659) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 855786745484361882) (lf 1008900880973791272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426767385) (lf 864793389747929146) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178773) (lf 693631314334793740) (lf 3178773) (lf 3178773))) (node (node (lf 999903581552459926) (lf 119855223881739) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042021381) (lf 126450683117608) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930430972003) (lf 9150539933640156676168) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 828755801064947750) (lf 2483134469)) (node (lf 59926672416811) (lf 8486484142194890063896) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 442420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 15436071014) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695903) (lf 102258474024971) (lf 1044943977549987910) (lf 1695903)) (node (lf 1466419) (lf 954868684588482624) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 918839882200645686) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 134703329247300) (lf 893021) (lf 893021))) (node (node (lf 10268885140) (lf 136348502523958) (lf 10268885140) (lf 10268885140)) (node (lf 69823216705567) (lf 105557411676200) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410684874907) (lf 981886981804605498) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 7453250294686092181516) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1116987273641361452) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 8043735291414593568844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 747680007421476886) (lf 3162443) (lf 3162443)))) (node (node (node (lf 145140366901252) (lf 3408255) (lf 1071957877524906022) (lf 145140366901252)) (node (lf 103915728511117) (lf 112160655638568) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027648652) (lf 12885426228) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 134702523645972) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 94561624227851) (lf 999903577189843006) (lf 14161191059)) (node (lf 1387172460461588500) (lf 112160656048204) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762974726248130400632900) (lf 13690830902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249018049) (lf 1103509465343000646) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073901723) (lf 954868683179196480) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421881) (lf 1116994970222805032) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913288357932668928030) (lf 8043699256020504772672) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244331) (lf 7453376395475658784780) (lf 3244331) (lf 3244331))) (node (node (lf 11544076450) (lf 1008889885857480728) (lf 11544076450) (lf 11544076450)) (node (lf 15503843527) (lf 837764097147093036) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 1008918475173527628) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 1044917583902081046) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 7305658340891777351716) (lf 286731)) (node (lf 26940786663461) (lf 954846689523843096) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 8265096202707324796972) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093896) (lf 126458065109076) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552868493) (lf 83571944439832) (lf 855785096081817648) (lf 112711552868493)) (node (lf 7449600047) (lf 10469802036) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 14227767348) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 1103492970386636836) (lf 8523817079) (lf 8523817079))) (node (node (lf 702645114753925252) (lf 116553870114827) (lf 999913472794493008) (lf 702645114753925252)) (node (lf 105016045559979) (lf 1117019161895043174) (lf 105016045559979) (lf 105016045559979)) (node (lf 135254024700054) (lf 136347495727158) (lf 135254024700054) (lf 135254024700054)) (node (lf 3178765) (lf 7453151215494289850380) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 1117004866834595916) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 981901273039798312) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668560) (lf 136352327729216) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359031) (lf 7453223277486374420500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3260783) (lf 891813892295540772) (lf 1335435)) (node (lf 10994520702000933650442) (lf 109961363914776) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 1116987273641754668) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 1117015860944076896) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187979) (lf 10469801995) (lf 891817192172601406) (lf 1187979)) (node (lf 11215908654132681343016) (lf 900822190525055034) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085524113) (lf 16643981364) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775456441) (lf 1103489672254357546) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 112159246352438) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 1116987273641295912) (lf 12953559213) (lf 12953559213)) (node (lf 12691900407449987383320) (lf 900822188511789114) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211543) (lf 6272631652368769122316) (lf 3211543) (lf 3211543))) (node (node (lf 158333969612824) (lf 123154363039840) (lf 158333969612824) (lf 158333969612824)) (node (lf 117111478853827) (lf 15435874344) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 1008916274405441608) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 7674737328758622568468) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 7453277330577507614758) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 123155503644696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 918836583665713204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 1103472078054785036) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 119852807553035) (lf 1044949475108126800) (lf 14026940557)) (node (lf 3557187603) (lf 1116998271174115392) (lf 3557187603) (lf 3557187603)) (node (lf 1728707) (lf 12885426230) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 134705745166440) (lf 2105533) (lf 2105533))) (node (node (lf 12349284500) (lf 864793387331960843) (lf 12349284500) (lf 12349284500)) (node (lf 96114251527134608588390430) (lf 119852807667752) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 120410617757850) (lf 1008908579568877626) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359011) (lf 7305703363693911605260) (lf 3359011) (lf 3359011))) (node (node (lf 15235080355) (lf 1032203) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347394) (lf 918828887084285996) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 128108608643239) (lf 116561923440716) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 101165136805910) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 83571943604235) (lf 891803991590617126) (lf 1138699)) (node (lf 6936768500368374268044) (lf 126454307012648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 1008916274136809524) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 1103478675795738646) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 891820484265033796) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 14228357204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400518164) (lf 116554944118838) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3187075) (lf 1103503968455868496) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 12885426187) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744817) (lf 981890277923356712) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025195679) (lf 112163071557696) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375405) (lf 999876089399148556) (lf 3375405) (lf 3375405))) (node (node (lf 11544076420) (lf 7379472332187444281368) (lf 11544076420) (lf 11544076420)) (node (lf 48933166964805) (lf 8486367059599694495788) (lf 48933166964805) (lf 48933166964805)) (node (lf 8781695141208057757862) (lf 1035940072937799756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277145) (lf 738675007189975066) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 828755800930730020) (lf 548899)) (node (lf 57727649128487) (lf 83571339870232) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044949476249747652) (lf 9150539918246993887276) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16644907208) (lf 1117009264277127252) (lf 16644907208) (lf 16644907208))) (node (node (lf 112711552966797) (lf 94568470110252) (lf 1044936280431722544) (lf 112711552966797)) (node (lf 16040468655) (lf 10470015028) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 14630469684) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 1103503965503078436) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848893111279748) (lf 9328951348) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015911276715) (lf 94561490010152) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 126452293746742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 8559955859918876213260) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1035944471588290644) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 14227767336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 8043699260418551283784) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 6494001592850987663380) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3482023) (lf 855774095059959844) (lf 1597603)) (node (lf 12550774955) (lf 112160387203096) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 11543756844) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 136354475212896) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695889) (lf 1278091) (lf 891820490707484740) (lf 1695889)) (node (lf 106114751783085) (lf 1008908581582143546) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 918836583665713206) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521933496) (lf 1103489672657010736) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 204823) (lf 119852807667723) (lf 204823) (lf 204823)) (node (lf 1564735) (lf 112155286732840) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 8043735281518988918842) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326231) (lf 6272640659568023879692) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 1106020) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 94561624293420) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678058756990325784612) (lf 1035937872303915080) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342661) (lf 8560226080294565445652) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 855785095410728998) (lf 13221666949)) (node (lf 130304007577771) (lf 83571340247064) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 102261292744756) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 1103490769752735756) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 9328951336) (lf 7305793463174249873470) (lf 1543675923)) (node (lf 3959840803) (lf 1117002669220626504) (lf 3959840803) (lf 3959840803)) (node (lf 1744981) (lf 109957874253878) (lf 1744981) (lf 1744981)) (node (lf 140753864851644) (lf 1103490773510832196) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10404368998033136959498) (lf 981886979388424203) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105565935583406) (lf 442408) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510321749) (lf 12483280954) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 891813890684928012) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 85772107841560) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 1116987273641377836) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805324288199) (lf 981896875664425036) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 855766398478565398) (lf 3178833) (lf 3178833)))) (node (node (node (lf 614411) (lf 83571943833624) (lf 828759099868315690) (lf 614411)) (node (lf 8707709974640019669132) (lf 94568469397548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 109959619084340) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1103509462121775126) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 11543085067) (lf 936856480538820676) (lf 46732801122323)) (node (lf 12886417560) (lf 14631010394) (lf 12886417560) (lf 12886417560)) (node (lf 1098995421161226388) (lf 116556688949302) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 1103509466953613406) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 105562176995392) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 105561572507688) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967070879) (lf 116561118134336) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 7305586274501646270484) (lf 3522861) (lf 3522861))) (node (node (lf 56628540153895) (lf 8264916047727113371672) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416071) (lf 8043681230626878980140) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 981901273710936148) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 7305703371390492999706) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 8191120070829955956772) (lf 1204357)) (node (lf 7046766629) (lf 102264782405656) (lf 7046766629) (lf 7046766629)) (node (lf 127557309112518) (lf 119858310889516) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040878283) (lf 1008926171754922074) (lf 16040878283) (lf 16040878283))) (node (node (lf 7527046286980976582794) (lf 10469425163) (lf 882802289893998640) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 116558702215222) (lf 12819226791) (lf 12819226791)) (node (lf 1513262256791076940) (lf 1117015860944044084) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2023655) (lf 134702523793446) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856673923090) (lf 136348502523956) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 855787295844221098) (lf 900814488306286632) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865689) (lf 7379562422871689527354) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 6272586616372495335436) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 1008926169741606923) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 14630469672) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 8043735289215570313288) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 7453250299084138692628) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3539315) (lf 936838888352776228) (lf 172037)) (node (lf 6862972516324592599178) (lf 116558433779736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 112155286749236) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 126452293746788) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 10470121598) (lf 1071964475802632260) (lf 1302663)) (node (lf 97318457409680) (lf 1116994972639232058) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 12482723894) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 134701986283568) (lf 1007675) (lf 1007675))) (node (node (lf 5972893717) (lf 126452897726518) (lf 5972893717) (lf 5972893717)) (node (lf 69823350956087) (lf 426024) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357895706) (lf 9150539925943575281722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 747674509863337996) (lf 3277083) (lf 3277083))) (node (node (lf 3422871587) (lf 9060728932) (lf 3422871587) (lf 3422871587)) (node (lf 918844288368394372) (lf 981879282806980652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616135) (lf 126457259802696) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 738672808166719510) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3506557) (lf 936849888703545382) (lf 1368199)) (node (lf 103915460059277) (lf 94568469332008) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 918839882200645684) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007699) (lf 1103509461450686476) (lf 1007699) (lf 1007699))) (node (node (lf 5570224147) (lf 1138728) (lf 891817185730150462) (lf 5570224147)) (node (lf 29140480991253) (lf 112160655835212) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 954875276826345526) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902398014) (lf 1103512763743715396) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120407194837147) (lf 12483387450) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 954865381221548072) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825498701915) (lf 109964048269376) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 1044936278015803404) (lf 3457321) (lf 3457321))) (node (node (lf 55528894308389) (lf 10470227992) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486189767) (lf 8043618180232095678508) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 981896877409255500) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 891795195497594902) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1663115) (lf 918817895927611416) (lf 936849888971980842) (lf 1663115)) (node (lf 3288719399) (lf 10469425204) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 112156897542196) (lf 14027448523) (lf 14027448523)) (node (lf 1108019663920054450) (lf 1103475378200330276) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182981044251920580612) (lf 9060139060) (lf 1044942872669519940) (lf 10182981044251920580612)) (node (lf 136352328261784) (lf 1035951070067343456) (lf 136352328261784) (lf 136352328261784)) (node (lf 14161600663) (lf 1117012562409111606) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 103364630364300) (lf 1035937874518523976) (lf 103364630364300) (lf 103364630364300)) (node (lf 1597507) (lf 109957874253864) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 119859653066816) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260721) (lf 6125012668180596998164) (lf 3260721) (lf 3260721))) (node (node (lf 10847144912193109426215) (lf 9150359763266782461976) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 57729796874309) (lf 900814491930394668) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 1008922871475208276) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162463) (lf 7674728324857902694426) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 1044919782925336602) (lf 286725)) (node (lf 126455045701766) (lf 10200973336) (lf 126455045701766) (lf 126455045701766)) (node (lf 7047094345) (lf 112161729380396) (lf 7047094345) (lf 7047094345)) (node (lf 66527500509225) (lf 14227898452) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787525) (lf 10201653272) (lf 7453367404769078444074) (lf 112709673787525)) (node (lf 7449468971) (lf 116558702215220) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1008922871206674484) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1103486373316771876) (lf 2040053) (lf 2040053))) (node (node (lf 117108525703317) (lf 112159246352436) (lf 8560226109981379395658) (lf 117108525703317)) (node (lf 11585104751532957909018) (lf 136349911810148) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135254830104774) (lf 123153758814262) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260681) (lf 7010429357724455305228) (lf 3260681) (lf 3260681))) (node (node (lf 253975) (lf 1035940073541779532) (lf 253975) (lf 253975)) (node (lf 13624713411) (lf 112156897542184) (lf 13624713411) (lf 13624713411)) (node (lf 6510288977) (lf 12885721152) (lf 6510288977) (lf 6510288977)) (node (lf 3473717) (lf 6493992585651732906004) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3342697) (lf 792723700276658212) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 7822320290746845429784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 1008900882987483180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723248810) (lf 14630764634) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 647199) (lf 116558702665812) (lf 936845485422542896) (lf 647199)) (node (lf 35737416622125) (lf 136349911810102) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 8456536116) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988130267224) (lf 134701315194918) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10268893331) (lf 105557411676171) (lf 10268893331) (lf 10268893331)) (node (lf 12953559227) (lf 94564711235624) (lf 12953559227) (lf 12953559227)) (node (lf 12691792317210304249880) (lf 105565599039546) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195157) (lf 8191048000041778364428) (lf 3195157) (lf 3195157))) (node (node (lf 4362330137) (lf 123152013983755) (lf 4362330137) (lf 4362330137)) (node (lf 97926090784102505085681668) (lf 819240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162520133) (lf 954873080621727816) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375425) (lf 855765298966937620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 828759099599880230) (lf 4630618117)) (node (lf 24741897609229) (lf 119856968712216) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 136347495350324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648386740299874350) (lf 16644030584) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695919) (lf 109960223064104) (lf 936859785516154954) (lf 1695919)) (node (lf 3691421747) (lf 981890282352754752) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 954868679756480566) (lf 14295916739) (lf 14295916739)) (node (lf 1711434936395595868) (lf 134703463465030) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101165338640532) (lf 136348770959414) (lf 101165338640532) (lf 101165338640532)) (node (lf 69823216672815) (lf 109955995058216) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489244874) (lf 1008908577824047162) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244321) (lf 765688908372852748) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 16643981323) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 94566456131628) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214755541699262988326) (lf 8265096220299510841420) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195211) (lf 7305703369191469744150) (lf 3195211) (lf 3195211)))) (node (node (node (lf 145140367032324) (lf 3441023) (lf 8560145025396877279270) (lf 145140367032324)) (node (lf 130304007577741) (lf 116558702215208) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 918844280247222324) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 1103490770289606676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 837764092583575563) (lf 1044939574134636606) (lf 10403111059)) (node (lf 34638307581975) (lf 1008922875233304660) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 112158642372662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248821441) (lf 134703731114058) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073868947) (lf 1008911876090232843) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421873) (lf 102263037575208) (lf 106115691421873) (lf 106115691421873)) (node (lf 12913288357382577569822) (lf 8265060184905422045248) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260715) (lf 7674737324360576057356) (lf 3260715) (lf 3260715))) (node (node (lf 94569074278532) (lf 83569594925080) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 7527136367765052981292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 13691027532) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 6125057707475405668378) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 7674593222366639472676) (lf 548875)) (node (lf 2751782949) (lf 1008889885857595416) (lf 2751782949) (lf 2751782949)) (node (lf 128106595147973) (lf 954857685714108460) (lf 128106595147973) (lf 128106595147973)) (node (lf 16644907238) (lf 1035944470984310868) (lf 16644907238) (lf 16644907238))) (node (node (lf 95118293049477) (lf 10470088744) (lf 891813893100847152) (lf 95118293049477)) (node (lf 11879702699) (lf 126454307012660) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1117009263874179124) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 909817292937314340) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848893111279762) (lf 119852807651339) (lf 1044949469739286608) (lf 954848893111279762)) (node (lf 105016045559963) (lf 16644276344) (lf 105016045559963) (lf 105016045559963)) (node (lf 135254830006422) (lf 8456536118) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195149) (lf 7674512144379207122956) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 1008922871206674443) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1008922871206674472) (lf 15235342531) (lf 15235342531)) (node (lf 15101313232) (lf 12885934144) (lf 15101313232) (lf 15101313232)) (node (lf 3408183) (lf 7674584206371291693076) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3285391) (lf 936849888569327652) (lf 1597579)) (node (lf 11745468587) (lf 9150485864056349065240) (lf 11745468587) (lf 11745468587)) (node (lf 120410282221763) (lf 94566456524844) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941613) (lf 123153758847072) (lf 1941613) (lf 1941613))) (node (node (lf 1187975) (lf 10470121572) (lf 936853188446388286) (lf 1187975)) (node (lf 1369121227842879528) (lf 918836589034569786) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1008921229322191048) (lf 1032244) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 1103490771766001706) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910037) (lf 112155286749195) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 94566456066088) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 7822338323837052616762) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 828752500785184780) (lf 3227927) (lf 3227927))) (node (node (lf 158336117096472) (lf 123153758814219) (lf 158336117096472) (lf 158336117096472)) (node (lf 117111747289283) (lf 126452293746728) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162274341) (lf 123158724870216) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 891794095985967124) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 792724799788285990) (lf 11074117765)) (node (lf 97318390292645) (lf 9150593950447406153752) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 954865381221548084) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 1103473177566429196) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 123151745089547) (lf 1071971072872398928) (lf 14027202705)) (node (lf 3959873587) (lf 105563586281536) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1116998268757737526) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 134706147819630) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 918836583665713163) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 123151745204264) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321755) (lf 12483067962) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 792710506137124876) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 1138814) (lf 12013887651) (lf 12013887651)) (node (lf 1468229558448218178) (lf 954857684640120876) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 135805726957799) (lf 9150539935839179931724) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391821) (lf 1044936278686892054) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106507) (lf 9060024331) (lf 936839987864404006) (lf 106507)) (node (lf 8707709976289488486564) (lf 1277992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 109957874253876) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 134702523662358) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 8560181070686570725444) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1117009266290393172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 1035944469373550646) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 1103509466014089296) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 12886040640) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171377) (lf 1008911876090232872) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321423) (lf 918839885556187200) (lf 15101321423) (lf 15101321423)) (node (lf 3391789) (lf 1044912086343942156) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 7527046284777389129752) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 105564659515436) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 136353133035596) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342681) (lf 828753601236353050) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 9518817198302440800260) (lf 3457381) (lf 7305676355290286866468) (lf 9518817198302440800260)) (node (lf 7046766631) (lf 7084387477402337886232) (lf 7046766631) (lf 7046766631)) (node (lf 114362699792580) (lf 954857687458938924) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040960227) (lf 1008926170010091610) (lf 16040960227) (lf 16040960227))) (node (node (lf 6346382602072256233604) (lf 10469408779) (lf 1071957878195994672) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 102265050841142) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 123152013983796) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 1103509463061299236) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 126452897726516) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 94561624227880) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 16643981366) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326221) (lf 8781316788803793485836) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1117009263874179112) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 8265060189303468556360) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 828753600833699860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 8560145024297365651492) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 8043735262827291246616) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 1116987274044571692) (lf 14698504387) (lf 14698504387)) (node (lf 1941709) (lf 15033417824) (lf 1941709) (lf 1941709))) (node (node (lf 1302667) (lf 136349911933048) (lf 909834889216999492) (lf 1302667)) (node (lf 106114751766673) (lf 102265051185210) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 954865381221548086) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410180968632) (lf 1103490772168654896) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5972893719) (lf 123151745204235) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244535) (lf 116553870114856) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 8265096210403906191418) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 828753600296828940) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 819211) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 864785690750517292) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 13422592072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 7305604289999667413014) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 882806693175001126) (lf 13221798021)) (node (lf 103915460059301) (lf 126454038577176) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 1035930175722176564) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 1103492968776024076) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 126453166161960) (lf 7674728344649111994430) (lf 1812111379)) (node (lf 12550824099) (lf 109961632792648) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 13422362678) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438225983) (lf 134703328460868) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 102261292744715) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583390) (lf 136347495350312) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321741) (lf 1116994970625966138) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863))) (node (node (lf 29139809902627) (lf 837755302798901272) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490512067) (lf 94566456148012) (lf 13490512067) (lf 13490512067)) (node (lf 135805324288167) (lf 8486484170782192386124) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211601) (lf 7305793441184017317910) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155211) (lf 83571943850008) (lf 7305703380186586021930) (lf 1155211)) (node (lf 8707709976289488437388) (lf 94568469790764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 954875276826345524) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1103509462390210586) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 1116987274916986924) (lf 8191291225207982391364) (lf 46732801155093)) (node (lf 16644571321) (lf 1117012564825276506) (lf 16644571321) (lf 16644571321)) (node (lf 134154714382484) (lf 1008926169741606966) (lf 134154714382484) (lf 134154714382484)) (node (lf 3350935) (lf 1103512766159634536) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 105562445430848) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151792) (lf 918844280247222312) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1008928926708908190) (lf 9150539929242110165056) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 675621313871790100) (lf 3178801) (lf 3178801))) (node (node (lf 56628540203047) (lf 774702705502683160) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 8265042159511796252716) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 119860995244116) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 792718202718519322) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 828759099465662500) (lf 1335429)) (node (lf 7046832169) (lf 837753102030815256) (lf 7046832169) (lf 7046832169)) (node (lf 127557309112516) (lf 1008900881242652716) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040878251) (lf 14630551642) (lf 16040878251) (lf 16040878251))) (node (node (lf 7527046286980775231620) (lf 10470121526) (lf 7674737344151785357360) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 119857237147702) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076936) (lf 123153758814260) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2039929) (lf 1103489671985922086) (lf 2039929) (lf 2039929))) (node (node (lf 1252017190694215698) (lf 9060728884) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 855787295844221082) (lf 918828887084204072) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769417) (lf 7527136375461634375738) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 119853479051275) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 123152013983784) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 8265096218100487585864) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 765693306419363860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 303109) (lf 3252619) (lf 8560226089090658467876) (lf 303109)) (node (lf 1417261) (lf 9150539907251877609496) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 116553870131252) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438291535) (lf 16643981412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 94567060045864) (lf 936857586492899398) (lf 1433735)) (node (lf 864788446912544912) (lf 102265051398202) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933443) (lf 1116994970222805046) (lf 5704933443) (lf 5704933443)) (node (lf 1007725) (lf 1103509463866605616) (lf 1007725) (lf 1007725))) (node (node (lf 5972893717) (lf 1105974) (lf 5972893717) (lf 5972893717)) (node (lf 69823350956079) (lf 136347495333928) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584816600607743361050) (lf 954865384040333370) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293467) (lf 828755799320117260) (lf 3293467) (lf 3293467))) (node (node (lf 87650737709102135901454371) (lf 15436144742) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 954873085387358340) (lf 1008900880973856812) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616103) (lf 136352864600136) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 6494001593950499291158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 3539325) (lf 101166210547750) (lf 1630343)) (node (lf 103915728511141) (lf 10469408808) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697860) (lf 954868679756480564) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007667) (lf 1103472078591655956) (lf 1007667) (lf 1007667))) (node (node (lf 10134659219) (lf 8456044555) (lf 909831584239665214) (lf 10134659219)) (node (lf 1387172460461703204) (lf 1035940074951065676) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133264076869) (lf 981896874993221686) (lf 51133264076869) (lf 51133264076869)) (node (lf 14093884496544365527102) (lf 1103492972668338246) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102814874558611) (lf 1116994971229945914) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1008908577555300392) (lf 1581121) (lf 1581121)) (node (lf 69825498701903) (lf 9150485886046581620800) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522857) (lf 7453340366678639755276) (lf 3522857) (lf 3522857))) (node (node (lf 55528088969221) (lf 85772108546072) (lf 55528088969221) (lf 55528088969221)) (node (lf 15503794375) (lf 8264979109117012951084) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 1008918473428697164) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 8191246163922941165590) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155085) (lf 954846692946640920) (lf 101166478983210) (lf 1155085)) (node (lf 4228259887) (lf 102265050841140) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 1035940071326974004) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 1103478676735262756) (lf 991349) (lf 991349))) (node (node (lf 86321931657363) (lf 3624304651) (lf 8560289157077627813956) (lf 86321931657363)) (node (lf 136352328261784) (lf 15033663584) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577716423) (lf 123152013983798) (lf 16577716423) (lf 16577716423)) (node (lf 3383707) (lf 6124985642184786214924) (lf 3383707) (lf 3383707))) (node (node (lf 846763051944411276) (lf 13422878792) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 13422362664) (lf 4765294659) (lf 4765294659)) (node (lf 6510338137) (lf 123158187999296) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 7453178241490100633620) (lf 3309873) (lf 3309873))) (node (node (lf 10847144912193109418018) (lf 900803493190074392) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436416069) (lf 7822338316140471222316) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 8486511196778003169364) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211615) (lf 8560172040397571784730) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 6494001601647080685604) (lf 548869)) (node (lf 126455515504774) (lf 837753097467379736) (lf 126455515504774) (lf 126455515504774)) (node (lf 7047159881) (lf 918828890439909420) (lf 7047159881) (lf 7047159881)) (node (lf 13282196222757367775272) (lf 1117009263874310228) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 95118293082253) (lf 10200743947) (lf 7674737340853250474026) (lf 95118293082253)) (node (lf 4228243495) (lf 119857237147700) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 116554944118836) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1103489671851704356) (lf 2007253) (lf 2007253))) (node (node (lf 117108257235077) (lf 112155286732811) (lf 999910174259609674) (lf 117108257235077)) (node (lf 11585104751532957843482) (lf 10470015076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122059885166742) (lf 126450683117622) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293449) (lf 7231790286609372577804) (lf 3293449) (lf 3293449))) (node (node (lf 516127) (lf 13691314252) (lf 516127) (lf 516127)) (node (lf 14161584323) (lf 13690830888) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 105561572802624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 7010501419716539875348) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3162479) (lf 8560081973902582349860) (lf 1597575)) (node (lf 10994466657705893576714) (lf 8265042148516679974936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113813212455107) (lf 1035922479141126188) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857723052202) (lf 1117012562812010586) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 647215) (lf 119857237549146) (lf 999895880608448560) (lf 647215)) (node (lf 35737416622121) (lf 10470015030) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724066449) (lf 15435874356) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956300009) (lf 1103509463195516966) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671562903) (lf 105562444922934) (lf 10671562903) (lf 10671562903)) (node (lf 12685107373) (lf 1035922479140667432) (lf 12685107373) (lf 12685107373)) (node (lf 12691900407449987481624) (lf 9150449853951027707962) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3227925) (lf 8559982881516640485388) (lf 3227925) (lf 3227925))) (node (node (lf 6510092319) (lf 15033491552) (lf 6510092319) (lf 6510092319)) (node (lf 97926681079912863791333380) (lf 136347495727144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162520101) (lf 981894676641169480) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408193) (lf 7305793440084505690132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 7010555472807673069606) (lf 4630683653)) (node (lf 26941055082509) (lf 1008889886126374936) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 8456159284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538181550126) (lf 134705744666728) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7600842271574581133446) (lf 109960491499560) (lf 114361558040656) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1008911880117026880) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 1008911876090232886) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 16443179096) (lf 2105589) (lf 2105589))) (node (node (lf 101165338640532) (lf 9060728886) (lf 101165338640532) (lf 101165338640532)) (node (lf 69823216672799) (lf 112155286749224) (lf 69823216672799) (lf 69823216672799)) (node (lf 122060489244826) (lf 123157785346106) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277089) (lf 8781415867995595816972) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 16644137080) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 837764092583657516) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777123) (lf 954875277900152908) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 792716003695263766) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989886728962052) (lf 3506559) (lf 7305793449980110340134) (lf 1188989886728962052)) (node (lf 103915460010125) (lf 123155772080168) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 954873077803057204) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 1103509461987557396) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 864785690750451723) (lf 8560289153779092930622) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 116558702346324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974708232082422267924) (lf 981901273039798326) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303889002688) (lf 1103509465611436106) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6862900449933387776138) (lf 1035933476472012864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 918839882200645672) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 918839883811356736) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 909804096448970764) (lf 3309867) (lf 3309867))) (node (node (lf 11074289796) (lf 10200875032) (lf 11074289796) (lf 11074289796)) (node (lf 1646665) (lf 8043645201829859950636) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 112158642569292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178841) (lf 6272631660065350516762) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 747687704002871332) (lf 286739)) (node (lf 57727112241189) (lf 83569595039768) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 8486457131592242069548) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638249672) (lf 136353669906516) (lf 15638249672) (lf 15638249672))) (node (node (lf 112710479093893) (lf 10470121512) (lf 936849889374634032) (lf 112710479093893)) (node (lf 11879702695) (lf 1278004) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 116556688949300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 1103496268921569316) (lf 8121147447) (lf 8121147447))) (node (node (lf 954846693886673028) (lf 9060515892) (lf 1071971067906162768) (lf 954846693886673028)) (node (lf 103916399648923) (lf 1278078) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108007568218308758) (lf 15435874358) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244301) (lf 666609716570521612) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 1008922874092453972) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 116554944118824) (lf 14161633475) (lf 14161633475)) (node (lf 17181712606) (lf 1116998269160849472) (lf 17181712606) (lf 17181712606)) (node (lf 3424567) (lf 738671708655091732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3309935) (lf 101166076330020) (lf 1335443)) (node (lf 102815948431523) (lf 7822338305145354944536) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980291) (lf 1035922480751755308) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 126458870415456) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302673) (lf 1278087) (lf 104465953390654) (lf 1302673)) (node (lf 1369129474381430828) (lf 954865386053599290) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8265082710607389065360) (lf 136347898544180) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284712) (lf 1103509463463952426) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910037) (lf 116557292929078) (lf 1677910037) (lf 1677910037)) (node (lf 12684992669) (lf 3624304680) (lf 12684992669) (lf 12684992669)) (node (lf 52233044189267) (lf 8265060181606887161914) (lf 52233044189267) (lf 52233044189267)) (node (lf 3277079) (lf 7305649320498383061004) (lf 3277079) (lf 3277079))) (node (node (lf 1297089473536049176) (lf 126452897726564) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 117111747322053) (lf 16643981352) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 9150593976835685220424) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 8191246162823429537812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 8560081975002093977638) (lf 13221601413)) (node (lf 103915728511147) (lf 10201366552) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323595) (lf 981886979388424244) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 765688910721662988) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 114361021636748) (lf 9060515880) (lf 127555697705048) (lf 114361021636748)) (node (lf 3691405347) (lf 1008916278163537992) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 954873077803057206) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 1103490773108179006) (lf 2007229) (lf 2007229))) (node (node (lf 50031738740763) (lf 954865384644313146) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405471) (lf 6711328808) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869909) (lf 102263037919290) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 855785093665898508) (lf 3211559) (lf 3211559))) (node (node (lf 15235113123) (lf 136348502573176) (lf 15235113123) (lf 15235113123)) (node (lf 1468229558850879559) (lf 94564711317548) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 131407277777095) (lf 954875279644983372) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 1071957876451164182) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 85772108619800) (lf 999890383050309670) (lf 221195)) (node (lf 8707655931444491223180) (lf 136349911810088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 13422362676) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 1103486372377247766) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 94564711235595) (lf 7674755369545411149892) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 116558702559316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134154714497220) (lf 14227767350) (lf 134154714497220) (lf 134154714497220)) (node (lf 3252619) (lf 134705744511064) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 1116998269764829248) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 105559827677224) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321375) (lf 8043735284817523802176) (lf 15101321375) (lf 15101321375)) (node (lf 3440941) (lf 6051207677487115059220) (lf 3440941) (lf 3440941))) (node (node (lf 30239724216359) (lf 7822194189957278826520) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 864785694911365164) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 13691240524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359067) (lf 747682206444732442) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 7453250307880231714852) (lf 1106053)) (node (lf 3288670245) (lf 7822257240352062128152) (lf 3288670245) (lf 3288670245)) (node (lf 1044949476249747652) (lf 8265123224305089069100) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960203) (lf 123159932829786) (lf 16040960203) (lf 16040960203))) (node (node (lf 7526974222789667537028) (lf 10470121524) (lf 7305766433879904206896) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 105563585773622) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292552) (lf 1035951066443415604) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16712130791) (lf 1044925281758674980) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 1105972) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 837764092583575592) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 1032246) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 675616915825278988) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 116557293273172) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 116556688949288) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913024035) (lf 918844281857867848) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 7010510426915794632724) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3391859) (lf 7674737337554715590692) (lf 1089541)) (node (lf 12550791339) (lf 8265096191712208519192) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 105557411676212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941677) (lf 1117015861346893920) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 136349911965816) (lf 936856486981271620) (lf 1433739)) (node (lf 864788446912544912) (lf 1035930179346415674) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 1008908577555300406) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1040507) (lf 1103492971191943216) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 9060515894) (lf 5972893719) (lf 5972893719)) (node (lf 69823350956091) (lf 119852807651368) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961290) (lf 954865382295502906) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 7305658327697637818380) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 1138788) (lf 2885984291) (lf 2885984291)) (node (lf 954875284611965122) (lf 918828887084269612) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 107598678076773038304034852) (lf 1117002666804543560) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 693636811892932630) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882795696851353733) (lf 3441021) (lf 891813892429758502) (lf 882795696851353733)) (node (lf 95119232770189) (lf 1035911485635477528) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 12482723892) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 909804098797781004) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 1105960) (lf 882809986475393086) (lf 5570207763)) (node (lf 12550824083) (lf 954875281658249292) (lf 12550824083) (lf 12550824083)) (node (lf 51132995625029) (lf 1117002666804314166) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902529118) (lf 1103503967650562116) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87421711769747) (lf 1035930177937129530) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299262110) (lf 8456159272) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241820749) (lf 7822320312737077985344) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 936849886958714892) (lf 3326247) (lf 3326247))) (node (node (lf 29140078370853) (lf 981870490875019288) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520195) (lf 7084387488397454164012) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 119860458373196) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 882787996242837526) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1269899) (lf 864774700399067160) (lf 792726998811541546) (lf 1269899)) (node (lf 1433647) (lf 1116987276057837612) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 981896874993221684) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 1103473179177041956) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 94567060717612) (lf 8560226106682844512324) (lf 46732801122309)) (node (lf 136352328261784) (lf 119857237442650) (lf 136352328261784) (lf 136352328261784)) (node (lf 14967005383) (lf 119853479051318) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251))) (node (node (lf 86321998758028) (lf 954873077803057163) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620231119024) (lf 954873077803057192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843297) (lf 954868682575216704) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 8559964871516177481748) (lf 3211569) (lf 3211569))) (node (node (lf 10846928735012546469922) (lf 8486276976612030644248) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7047028807) (lf 109962706092076) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 9150566961834990714964) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 936849887898239002) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 7231916400593078714404) (lf 1597573)) (node (lf 10920940892388331929636) (lf 864774698050256920) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1663051) (lf 8486511174787770613804) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 119855223963738) (lf 16040681643) (lf 16040681643))) (node (node (lf 253963) (lf 102265050841099) (lf 891809489148756016) (lf 253963)) (node (lf 16040583343) (lf 123155772080182) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 126450683117620) (lf 114912858317001) (lf 114912858317001)) (node (lf 13872496543863466164312) (lf 1103490771497566246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1252030384833749010) (lf 8456142859) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 855787295844155546) (lf 954857684640038952) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287234073) (lf 7822284280641524072506) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 14630469643) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715013) (lf 1035951066443415592) (lf 55530236715013) (lf 55530236715013)) (node (lf 1859779) (lf 954873078876897352) (lf 1859779) (lf 1859779)) (node (lf 3244351) (lf 792714904183635988) (lf 3244351) (lf 3244351)))) (node (node (node (lf 565253) (lf 3375481) (lf 999889283538681892) (lf 565253)) (node (lf 26941055131685) (lf 8265123213309972791320) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 123151745204276) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 1032292) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695879) (lf 9328558120) (lf 108863999901766) (lf 1695879)) (node (lf 105564995960976) (lf 900825489059938368) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704933395) (lf 102263037575222) (lf 5704933395) (lf 5704933395)) (node (lf 1007709) (lf 1103512762401538096) (lf 1007709) (lf 1007709))) (node (node (lf 729113) (lf 442379) (lf 729113) (lf 729113)) (node (lf 69823350956063) (lf 8456142888) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066907) (lf 8265123232001670463546) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 7010528436916257636364) (lf 3326235) (lf 3326235))) (node (node (lf 11208532131) (lf 15435874315) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 1035922479140732972) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273252903) (lf 13422805064) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 828753600967917590) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899282969) (lf 3359103) (lf 999900283486847014) (lf 4899282969)) (node (lf 97318390243469) (lf 102265050841128) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 981890277923356724) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811091) (lf 1103473178103300116) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 94561490010123) (lf 936853182003937342) (lf 10403094675)) (node (lf 1387172460461703188) (lf 13691486284) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133264076821) (lf 112156897542198) (lf 51133264076821) (lf 51133264076821)) (node (lf 115457101795695841518534718) (lf 134703462678598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120407060603027) (lf 102263642112058) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592305) (lf 102261292744744) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701855) (lf 900825487046672448) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 855760900920426508) (lf 3162411) (lf 3162411))) (node (node (lf 55528894341157) (lf 774702701744554008) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 102266124582956) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941383) (lf 8486511192379956658252) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 936831191771381782) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1206988890263601156) (lf 981868290710913048) (lf 1044936280029069354) (lf 1206988890263601156)) (node (lf 7449485359) (lf 105563585773620) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 13690830900) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 792723702625468452) (lf 958565) (lf 958565))) (node (node (lf 117108257235091) (lf 102263641554996) (lf 936857580050448454) (lf 117108257235091)) (node (lf 1531963) (lf 1117015863360159840) (lf 1531963) (lf 1531963)) (node (lf 14966907031) (lf 1035951066443415606) (lf 14966907031) (lf 14966907031)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761))) (node (node (lf 103364630315148) (lf 1117002667811340360) (lf 103364630315148) (lf 103364630315148)) (node (lf 5033730115) (lf 954875276826345512) (lf 5033730115) (lf 5033730115)) (node (lf 6510338129) (lf 9150593972437638709312) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 693635712381304852) (lf 3375413) (lf 3375413))) (node (node (lf 127005338427555) (lf 954846689523826712) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 8043699245025388494892) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 123159530176596) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244383) (lf 7674737332057157451802) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p39642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7611e82ac83d707ac0fc483790aa20dc332529b866e2d0294cc20d007a018294bd2370ef14a56099821104f61d5290dc03f0802018a906c35f056147862bf849c8eab4834401875503ee003c00291e0a41b1c1c398921a83f748340fd51e9815247a40d75293815e030415f5291847a0ada947c72d0e7147be00a80a923de1bb23b3c8030ecd4a360e08270a517037492047bf8f461efa944c367057d1d363a680a8a50f0134942c257250707040f047198e3202a28f8c0a923e205428aac0a9093a455438b5281a47206aa93fc07f00c649f691b870ea4f7036408d4225860208928e4c05b239149e61488356a4ef01c4112525f8cfa497a93ac33706c149ce431879790aa1e5a938c1850356046c937c72d0e891d9641687648e271d9c4018712a4db032412f82b6a4d70a3c15f522980ea032412f92288de71bcc3ec52698aea12242855267851e0802932c6a124c71b14420885510a549863c2875b90661d6a351c67d0976146c2a786a28df31be43f151c9851e472292fc68b0d41497643187f190aa1fc292dc68f0d420ba41098360a4b3156428452578e5a1d8a421c8451085495638f80a88fbb21543ee52538d0604b416f52518d060b1c16f51af86c21e568d78794a49f0b1c16e524d8bea44ca925c2cd06820c1242fc86110be46d2392c725109e1c02924c67d058e0c143ca8861107e1a82923c481018d49162468574a48706641ad52358d0648d2920c059033a04a291ac2c7246948fe38e8753015218f40fe523d844e02a48f787608ebf21343af523b86ba0ac23a8c83d0ea148e63a29237907a1c0a916c211245948d616e91a3060948ce4308794a4631a0c16e91b30d4148be3b08777055948b601d80608e1b213c38651c1a3a20ab289bc6650d8a44dc41a46dba3821b6a915c67d238246d237ec6fd10be469a8ebc66523ae203a914c04d0129489e03881b9243a089c3a79215909e1d82906d2150ea11d3638b884d0e151bd63df86f381521bd439046eb8e9a1d5437586f30dfe1ef490652258e3602a2377c0a90e2e1c6c37586ef0dfe1ee4906d20d00c9488e41e87b8a4431d5440187bca43f1df4156521d837207e290dc0610006046a90cc07f05561c343bbc84f0eed485e03d847b018d484e90980a88e5b20f43965215907a1c6a909c71d22da046a908c0a90e36483e377872d02450abe054871f055e1df6379877ca41b001c1e5520b837e46b2394c84d0e5148260ed8bc0a40f00f4099920580c2473e05491cf0dfd480e14d920180b608028ffc82d0e7547f63da8740a3bb47743a651fb8316046a8fcc84d0e991cde42787368f6b21343da51f781521c6c8fac6ef0f720f228f9c0a923e31cdc8f7c84f0e3147b63a081aca3d71d344268740a3d3473c3a0416b80ee05aa8f3c0d923cb02a438d91e38dde1cb408e472f8e5e20b43a951e1823601848efc72923bb213437f51db8e8647664278724a3af218441a51d58de61d520f5c75501521bcc38f41e383c600740f5416d80ee05b28e9c1b903ed05b6072816ca3a302a43ba91cf909a1c5a8e6c0af01620d6a8e5c05b053647260df8200a38f1a2c36c91c5a2421a7a8e1c6d92383217c37e885190a21b128dfc07702d9448e1e1850a86ab1a2c891435386aa03041a947938d0e0ebc27746fb8df61e4a8d1d1a30f2946f634386b0a37707240e5867aa3230cb48c851b98d0a182435746a389ca1f8c35186f98df221228dbc08908c546d634591a6a32f465c3ca51b390821e0642a87808def210c37b87a906c146c68b18034a35f1bf43d251ad809a07928d5c6930db51e2e430878aa3531a1c260810509e1469e35b86daa34b217c8d1c8610efd459616f87838d8a45943c151a187c20e4a8cfc67d0d45467616281f305d120e641c86648fbf21143ef519b80a207923cdc7f7101a1e6a8ccc7db0fdf21843f7519790c220fa8cac6f70f1e0baa8c9c8450f054646044817aa31f19a489e518d852e08ea8c5c6350862117225bc5871086211440444ad895a02cc25b51898d260cec174518783860704190518589fe13dc077518381c2042a8a8c38b22a146066f2917f9bda17d46f446b58dc21ad28bec10b005e079a8bdc2ad0e9a21343ba5179864e0c828bbc0af016615d28bac6990d6545ce19586d2a2e3017434d83e4a2df1eec8b6c82d0e5d174e1f285c90ba619ea8b5c0b9017e00d28b4c67f0b6e459e362881322cb211442b51638386071433d45078d36141c02e848307c9458634c86aea2bf1234063515d8cde19d4284515b8d2e1aca8acc46709351fee42687faa2af11fc25a5155909a1f4a8a9c2930c9d454603d8483086d143628686710a0d453e2c486d2a29b1b94369514b8a12141c34d9148a28f01ec1c29146a29311f402e840b07060f928a3c44d08f610da8a2c6c506c2214c42a87a6a2871a3c29086a2a28318e4335913f865e1b4a89ec32d0da544ee29b91398d8a1fbc89bc86110a144d60e3823aa26719f435085b122632104408c855102144be31c86d2a25b178c104512b8a9a14e2894c0e301da05e2893c4a30956031a892c67d0d161adc2f685f10be618ec891c6a10db2448641f911f90c2217a88ec0ed02d1446e33e86050a3a1a9288cc67d0d1e1a8a88bc4c5098e00d288ac6bb059a0cd41814209838e0a54104511383e6087a34fc67d0d3d) (ReplayFast.packedGroup 6 0x457e14f915ea6c316642f6535fa47206b29aec2c706054d6e2218080a6b31bfc3949328a6af00cc0f3535585ba1e043d38360a6a716140d65351823a4d3e8b68014a69b11f4257534b84d2099c369534986d21b4a9a3c06925534aa437f52cb901a1c8437f87bf25954d162018068a5974b2c03240f9907a03e2937c57d035a49bc08e517ba2f607e29a1c80d23d94ace40692b2a6830a7c327533f89c203ea99ec11d251e054a99dc02503c14ce611582ff06a14cde91f8068a66b122c1c183e4a6671bc43bf533186fa0f2a997c45901314cb631b826ca657037409453298316036408e5327853e09be24580c684d709bc368826aa64b07840e28628a6470e0c20683bca64345b408e531f8c6a1b4a977d1670b694b6601781e8a57b08f40f152b585fe0d741a852a98e52215a950c0cb08ae026294fc38307794a5631b82708e2701fc3898226a45f09e40db922f044d49fe1c483870cf5116e026826908b602628fdc06123be47ea925c29f06b14926030923f8dfe1ca408e52358f161dfa906c043048e4832915c75322da048a913c13323f5488691083caa433063c8f3520d80da48623a6c06d0e991b6e35b86daa40f1a3c92451e1851248fa2e9c05d0ba5471e03992a08deb11bc37a51ab830a481a283c5070a111dde1418776844b01c4112517d88d647828bac27d2419458603992d88acb11e42b2512b8d6e48aa430c06d24fd0d5635b835490bb1a148ba485b80a245f242cc05d25dd215e0c292a890ab061494a484f88d24ad2426c06d257921161409226907b1aec91a483b8d76492a41cc6b7238d20ce35b91aa8a771ae429d45378d7214da2d9c67f0b6516d633f85b482a301bc0a8408380da020a113c071044d054e037815282ab01bc0aa407f80da01fa210c0730841108e0398422810301b404042e18d060b8216fc68305bd0b8e34182e289cf1a0427344eb8d0213aa274c68109d1139634084e485bb1a0c16e422b80e208aa212c07308491a8633e86a08daf1adc36b43038d760c0a29ec6b90a7914e635c853890631ae489543098d760c22183c6bb060d0c1635d83048d4b19f435244e38d02138a36cc6b70db11b7e35b86de8dbb1adc36e422980e208a22dbc67f0b6d16be33f85ae8b6319fc2d8482f8d0a4582416c8451071207e422881e8f1f21143c74813908a204a413c85510751f3642a87cc8edb21543b647e9907a1fa2393c83d0e4d2036426929e8dd3213437447c3909a209a3d7c84d0f851eb63d787ac8f3b1ebc3ce47898f5e1e223b9c7af0ee51d763d7875c9017203440547f7901a1fda3f1c80d0fc51f4640687d0904320cc41047cf90661f3a3e0c8330f81205641988148de3218437841bd90c206f240dc86110351e8e3d18830904b1e8c41248058f4620123f6c7a30fd91f663d187d88f671e8c3d94803900620ba400c82d10011fae41687ea8e8f20b43a346ed909e1bb23d8c84f0f611b1642e86c490a7216c362483b90a61b1241ac8590d891d2e42b86c48ccb20ec33246f1906a19920dec74b0379005637880148ddb1bb400a46e98dd200528fdc0d923f54c560c19314a4cf016c933524f8d06493a98ec697237146f634c91bca31b01e48c646b58d0a1ad28adc68522b5460e0289182886f01ec21b409d80ea027204cc075013144b602d912c840b016c102420380b6080a103c05b040d08ee03c823aa26b01e489a46af8d0a1aba278c68709e10f9602e83e482530164094409780ea025a04ac0750129026e03a809a89eb1a1c27a44ef8d0e13ba279c68709e51ace34286b28d631a14358511d80ee44720b4c07702d1059e03b81668413016c104531b853e491a98cc13f03594a069408060a62f08f40f0531580de03540a853138b3e00d2988c45709611c0e381883d0ef20ac2987c63904d94c1e13e835f05551dde038818d06024c1c0a847618eee1d82986c6e5065644ba985c0b10c9d49ee0c682e524f54c261c183baa60f1cec11547a18aea1d96264854a8e771d9439d437790061e821b8c3770d960dc23e5c7a30f951cd64268734a60b01b4123804300fd4c0e139930181920afa97fc031077d4bf603b819b25d94bee0cd8508a5f300cc1df52f7824e142a38ec3dd0a1502a6054871d105a20042b052f5891217c2979c33b15294bc638e80a8a5df033423e80c6a5db033423f80c68e9b1d3404152eb952a0cec55452e989161412973c293057d4b961af81aaa5c7032c0bf47b980e2484238dc0a90e3620f43dc92b0a5c3031c064817ea5bf1ed437f46f580e61bd495b52dd887212c296dd26f035d4b661c0842483f707ec05451d38502474a96bc0cd25a54b563db87c5909e1f12969c079051a031a38bc0a90e2e213437f8065000a07aa968c29106b54b3e05487170e36213441e86ff0f724b3603192cb800e0f22964c0c9258f016c14780c6a58b0ff424b52c3a47206ba960c0b3018a0aea3aac2e50ea94afe1729210a57b00e4041471f81521c7c401882f0c8d4aee05982bea57348dc3b152a188de4a8295bc46707024ad61f983caa55f4abc05452b38fa61262958c3f3079d4abe38d92ada46e0192390c7210151159636a8564a55708f415d52a982660472953c0dd02214a9605780c10575080606080bb040145562bf9154a54748dc3eb52a1843a0fdc3775271826649c294fc7170151)) (q (ReplayFast.packedGroup 6 0xbc4a624927906a20542d748a5914a252419b8926a9ab09c405b80ab057d4f7e23793dea99f006401581e692eb534c35048a78d76209a450c97111ea228445348a98d1e5352450d4cf284623d44ad88a911422272452c33512e9228608a868f059a19f435d807b00f2229445084bb0a9e0cd4175878d106e209c2c9862d0c5122a647a895b022a22a4372858f0ab2250434782cd11760d048da9195a32a2192a5ed4d305d522a6a6788f512b62274a1188a8915b1e24a5e48a98d1e0b3433e86bb1152229444b854d0976144c88c88410f0220dc413924f0b4e22b2a6ac2eb233e534e37d884aa99f533c47a889ca99f23d44ad8115299d25d61a08974a9a312d422f54cf81e2225c9928341117553361639164a997156c29c497180f601dc3b2496d8072018c426d27d109923d64ad8029016a04a408a807500ee25c447a94cb12da1b2c0bd54cb816a02dc03a807706a25326196817aa64b1a3c16682df246a0baa4b6c96d20f30cb41b9496d92da0cbca63496d928225b434782cd00ea01e403b833520f23d3c175878d0f1e05dc3c087a901e20d8416f824111c123d601480b5025225c44ad80b7298e1b44365832f065a0d4447a497180ea01dc0a0817691eb01ec03a801900f253144a2897111ea0cd483c8f4f048a4c9481454c780ea01dc0bd54c58d321ac2416c82d10c9530ea1984e2a983204441386590b6152fe34c86e30d6152f642586a0a9770a3ca5854b9809e02625bbcb8f16fe0e6c5bb54b78d8e52d60e681cf0cf552ce038827924a952c60df8202a95f50dc1978096a95b11bc1c083d125aa1092a55c0cd09651ba60da86e8a73b0e0c9ce54a988e60e042e083d0a94f17041e754a580e611c440654a3850e065491254a18af6158aa4fc5850afe43e2a4ec199062e059aa4dd0b907fa431aa4cc28d0575525e23e84b0a92b0a341269493838208ea6ddc5ff1b7552462fd85f51b69217e42f883ea26344c4350548f899613f41c6867aa8ff0164a3f548da4c64462a45c38108de0fd4a44d3d10791521e78781371ded52163158635086d520e3f68708a9031b8434c82f30d6151fe02e850ca7b711a41f982efa7b60f3a173c2e70cae0bbaa3ec039087e0202a3dc051021d51e62f1820282a3062c06c8150a8ef09049169475a4fa01fa99fc047267d51ce03c8297018d51c68a8946f8c6a1892a36c3ff09c21492392c3ff09c21c94031546b862a0d4aa34c0d301b23be2392c72501f5519e07591bea8cb01540f3546380aa00d2a30c1b7048a49daa2fc2b5065618e404582708ec309e4155876124ed517613c81b7047e089aa2dc4770b760f2aa1cc483287151660cc83172819515e18b918c8583032404c42b9858202c415c5455a3261ea2a29c341223244848d35451812605faa27ccab289b2cec3008ca0a89351241bc544b891a454aa24d3750b21511e0f99052a88b16542d854439016219aa20c6e30da5044e06f8166821b044c00d810c8f27130c3c9543f852e0d62a1ec4c309dd50ee06584b2a8730e2c1f243c185c219842da43b7876e007c1e0543781960262a1ac2c50f120b72a19c7e310a550c626184f0a85f1f7440885af0cbe138aa16c55707421122a15c4c309e550a619b8306a84f18ec36b5425858a0cec1755423898213c2a10c4312775507e3cc919324a150761199178a8370ccc18e541988621512a0bc8070b0d50560b08546a827156c29d54118fe61f7c272540f8d16467aa06c29706ad502e420919ea813201c40487dd1086139432a919ea80f0e542d75405821213caa01c4910b0d50060b093ff8992151a9f7c54f27dd4ff608284f0a7f708cc31253f9a4c61a7a9fbc23306351fd63e787f486130b1c18453f5a4c6467a9f9c7f327e3210c8cf53ef897614f2921c297062e490a9f6c7bd24464754912800b03f14fae039847310194fa68c8832d018e01d40bd53e783564d9c03f53e5809e025a9f1c05103cd4f8610e93df87020fdc9eec3cb27b74b7c03253d9807e08742008064a7af166431153d58882011404153d3807e0fb41e593d1a5be018a7b4cf69213e0ffc84c4f6987da0fd484d4f639ed217047b153cf8ae24f362648544a797065c0728166a79318e423053c78a7e44729e2c0b30b324d029e1c07f26ce06b29e0c197277f050409453bd86be061c94053bb8992159c2a253b9829604a2389c28103721c4a9dbc0450886020a9dac16702d603b42a2522f847e48ba9d9c0c509614ec605782baa75f033415d5313807a01922efc5a1262517662ec85df0cf54eb61488358a757030409451dda3ba07e29d4c29106ce4e829d3c47d07c94e9626084eea65f09949975257a4ae08aa9d1c1b5253247740fb4a2f89c228ba9d0c0cd057d4e7e17f835aa73b10341f2539b88d620329ccc059033a031a9cbc36d0da54e560319393a4fa02029c8c709271f1f6424e538d81ba0504085538b833e04a29c4c6350c5147b639491eca6730a040dc807124aa1d9c99c538784be078a9c2c293056d4e0e14982baa7034dcc313527b8ec61cb493d537f8b2a16d29bec28524494dee1b586d2a6f30d9c14882bea6ef0d3c063537585220684976515f8342457a9b9c64f26e31664314536f89821e4a9b6c585092d4dae1be83c8a6d318dc139531b833a016498d53678e1a1d0a9b2c48d26814d8e13d85bd0c85) (q (ReplayFast.packedGroup 6 0x42c84b90491f8a3d2c8108ff302560b9401c820d23f53f8602e805b00b255a48248fc51e96408409b803927264a622c4c0bd00ba1b947f090a5218216249d090a0a1830174ab4909d0806427a852c6e5017a0fcc1fa90a70b1255a485250a7a14e442a7f0c3e7017e02b402d8059004a43041f983ed07ea577410895df21f2442c7f093e3096240fc21c8457007a0614aeb8f6aabbf1b9405e80bb00b216247ef885505ca0d6486f55dda0de162483650c180ba577485f90c10806162485e55dd8dc21b9417a55db90be497aaecc32702cd575e13d81b5048e575aadac0ad002e56d2aebc74d01060f1c387875103f157561b693a0aaa7082caa955d3865e07a2ae8c135030a06baae7c8ad29ad5736aca95cbaafe560c30555c9804e005c34383bcab8f115425855c58a9e23d2a6fd4df24a1570e106902cab8317bc4d34faf90821e04a6b4fab85ca43627d4c05d00b641ac20190689f4f3e9c201840522053e9e87f840722013dce7d4805d1ee63eac2018fac9ee701747d48faf07ce555c7d683ff1f4e017402c8f731f5a04dc0a18027002e508c2b383b92b82115c0bb886e9f530f9c1f683f51f51570605f80bb015a008c8df816906524c440bf4fa9a84656547d455bf8f76488c8b69225001204722f7c5770bdd56f6196810aa21f19d4337850a9f670f1c0fc45ef8bde18441f380251f660fd49f1910eab5716542d75585850e1d52887c0bf017a02b402d8059096a3f7c836903b0266061401e820d036a018494086ff06ba47e4ac2805b20da01647ef827b10aa443c0fc4fb3aaee3ecc28e89c29f6718441f38fb2aaff1a6cabf4fb3817e02b402e84b521fd17be30883e7017e02b4ad585ef07ee12d47d955bb8f020b8a2f7c61107ce02fc056805d2b7517ae2f7866f0bd556ee25a8faaab6f56dc20395b987ea430aadbd0bf07ee433aaabc3e72aad56d60ba8094ab6704cc7ba55b18d161b5aad7c4310c4518461fe840508060fcc1f3957700ba009c00b910321d60ef4abf869b0c2156b631c809308c556aeabb83e70c2556a619b91b4a3cf062c8f355a7908256963c082dcab47076c92755a183be18c42db559f802600149ee556b865255aaacec3a70f621c02a79c63129e524a649481f31189566e2a686daaaf755ec464559987e60ff485955978dfe1ed41e45595804e005c1de559381ea13aa9aac2c526a94f4e1be93d2ab23017402d900ba016085c824558f80ba01642855333a6660b72ac6c1f31279562ea6c82dcab134a5c156510f8176017402c8fdf21fe0b942e090df2496443aac3c21111ad55e605f80bb00ba0164abc5585857e4292ac1c6992afd560602d805902663f0a7b8c05b00b204dc09e8f70aaff017402c957d8982142aabdc99303e624baabcc50b099215d2853d3a1214d55dea3f80bf0176017402c85750d321324285522ba45607f2abac023002e043aab9c35d2ad155c619d88332adf0d84ab6c7ad10d151461979450aad705840bc5569817a02b415f556791424942ab2c05d00b2558e0998fc8aac30844106901caabf07acaaec01307a1556e02e820d20554236108908caab3005c01281e6aaaf02fc05684b4a59b1c143dd83f32599555630f86210bcd554e13d81eaaaa31bac0fc554f81d603840bc554d86fa0fac1e4554b836a552614481f8aa8f0f2c05381f8a55b4ab43eb5545a2d60f92aa1c48b07c955062cc862aaa7f175ca58553d8c9616642f3553b852a094c15d553988a654de1c284368a7f14fc8df5535a3764802a99c3290da554c629a8154aa5f064c92a439189960e4433d552d815a02ac1c28053006954ae2a09150aa530a040fe55278322048aa92c429279d548e0c580d9025a4cf23b4c2270ed21e8c321552182e2044aa8fc61b0cf554762c5947f224d546e197817b02fe037c8df5519829a0c12a8bca8b13b203d4573551580b2050aa89c05b040600ac0635511908220442d7550d864a1b4a8b9c62f2a19139e372917287830e741e084e70cbe198c2da94d905bd0f063f087e5102a1e241e0550f8cc20b8245bc6550cae22daa86c39b0bfe16baa85c68b0d3d542632f84db0b69541e368950582f605e40258098aa0710c423055018a9a156c29b54ff865e18e40498270a5ff006c97f537180f601e49b849138d06244aa7ec1f320c153ee371882ea9f30f742f654f78e96464c16e51dda3ba0192a7ac2471e7953ce0ec85b6a9e301ec03b8548a9df0e048f754ed80564802a75c4a50b21538e03d8075005a006431a94e2a9d31f8c27154e78c9e18aaa72c63b0db1538e230845f094a0ef2a70c2df29bf1e24425919ea9bb01d403c94cf04d5536e2d894d9902a1e12a6bc2c505bd1c7634d871c93a311cc38f495b8cfa0d041aa48db91b618044db49138f06493a459c9451165234e4208781249d22fe45f81d703be234a45fc8bf03b2244a4a2c32d298d23d625d84e4917701ec03b8892916f1394452c2df11431e243f248938986152a447c8f51142224c447489d8f1e0454175489780720182449c029016a04a444994bf116d224e17888b6911f229447a895b022a02dc055807500f22274166888f112e22ec175878d0f020b740e981d711260afc13548bb8d2622ea2e3c5c70cf522964ad88a51142256c4e886e31289274605a80290252252445089c6928b25141a089d09293) (ReplayFast.packedGroup 6 0x55220f0c05900b60b4c0f082bd07ea3f0c1f383f31fbe0fb47eb8f371f8e08440788143027221c243fc54f0976138a437c6d72242467a435c1b52aa51bb607894228dd315040b44597830a4792169cf6503c20fcc1fa82d300b641b4850910b0b2207841f983f52bbe4292169cf65057a04bc0f083ed00760fd406980f100b2050c43590a10dd2508c2b3887d111621fc34084bb0d6e153c27187db0fde14dc29c846f0702062c08e872b0e661cdc37687bf07a21a442cb86f105a64c52374c3e703c20fd41f682bd01e243e44378f531f6607841f982bd00760fd405e805b20de3dac88390a700da0e0491686ff0dd2556481f4f6587ce02fc05684b5057a07841f983ed07ea03c41f390f32b2a016402e850d017e02eca1885749ec31b842c84f53817e02b49884f379ec2572405f80bd015a4e8425a84e7057539c60c2889181a60472446c193023921be0138017089a451ca1883b88c23091c03f430d861a0ff42009100861b43a420290ec856f0644ac241e180ba016418681e1056e06147ec84031fb50ade15e813900ba016c02c82b720d23f6484e80d310dd0ade15e813900760f9c02e805b00b20ff430881ad0e8a48dc393888d245a3f0415b9066911b017402c90991f8a0adeaca80d309a603ea0f0c1e1057a00ec02e80f1017a02b402d8059111a39c430882b71d8a415c7e488912b320614841817f2ab6116c8a6926c856f39c4308840307fa223415e8139007603c41f380bd015a017401380171ea6034c0c28f3706ce06b43a282b70e4e514407d84d3077243aa308c5770c213cde1f382bd1ce20ff41868fa908063d4c06995731e6d3d4e02e80591fb53cde09c803b00ba061493881ab05ca1d14869872701f6134caca4e71861a0af402e805b00b242f48348fd901a655a41ae83671f5649c2446c2bd027203c402c958690df4aa491641e1861a1b2c2c8830d057a03c4448886f03c201f40bb861100b60174834888d1ce2084499d825d21390786186889100ba3cdc43786cf0d960af40f086111ce304e401d80bd0176017402d805920d23f647ff9037030a0834940888d23f60d7419482e506a24362437c05d1ce221bc79bc6111ec92246186805d0c2242f2437c2bd0da202ec02e80230c223cdc0b383270622224443790869e6f016c02e9069017a02b40128329065e0cb411d90871e6e0adc84e4f37827200eca3b4e71817602b4011801702e6576404a486f848209147a9430d817a02ec02e80591e6e06140c181871f923ed47e8886f06c60c341ab486f9e6e061402c805d03123f7473882bd027203c41f39557229e050cada817f10dd3cde1f380bf015a3cdc25a4f538d9e017499d8f5320413da610690209e6f0af4ae087451e6e48dc09c805d00b601647b48fc101a6478a7b4c13901e20f9c05f80ad00b248b40a1886f096202f4056805d28a2115c15d8f689e6f0af409c80f100b23cdc0bf9587828621ba79bc2bd027200ec3a292370e861c341f380bf015a3cdc96e8080a677005c99d4f53817a02b437982b69e6f1b3c368805d017a016c7a98f37245a561c7a555c18aee0af409c81acab7b01c40dc86ecab6f508c43e41e1802e00949a581e0ab6b02fc05684590961564602e805b0d3617b2ac3c6f3274156061728854a10704cc84155758d36143aa90c24701054e8e42386a4a72f09ec8e05393aad21bce1b7939689371bcc24d535f900a158290ec6f90d4944be3c482e2a18319e4339850e857b0af4850c55928fd427e3509097a3660b7a81cc21104f63f8640691e50dfe000c0304fb38dca163a7b9c3f3218d17be20190bc8b131624875840721d916261ff840122050db61f683f707ea43ea185c3f507e60fdc88642bd9ee657042c4830b0bde16441f383ed07ea40e42c480bd015a0164011801706da3d843698fb302923f84ade82bc9fc3008c00b832f02153ece05e95d486db40e405f80bd015a42e49d0836d096122f60dc81ea8bdf3dccae0830b07ea3f8402d8059004a17bc7e38fc327c6084413d8fbb1f6656d478b824711793ece02c83f500b63f0c0da80bb0046005c193832f2a42042c7db812b00de060c94c86ff23f23ecc40645ef9ee60c2c1fa85ef00b6009484b904d27c604cc0c2902526be4a6284bcf7306160fd42f7805b004a561cac093e3030a403c01e821721074d7c030506b8c62077c1718ff3a9b216da7f0c3e707da0fd481c85891fe63f8281cd5c91da93fce1f380bf015a1b4c31a84b09fc30fd41fb83ed07e60f9c88695cd21e50c2e7b995c10b120c2c2c84fd585024872185c05900ba0c2c7ed8f730266016c83585ef004a3f5494c93e320713f5602c805d1fb6061409980bd01761c143a381af06ba4e8484f835f06b2436a185cf7307ce017402c830b2b6e0524ae595749ec302fc05695c691e308349d1430b87fe57047b985890bde0f9c05f80bd015a01742588fe11da60c2c7b493a106db0db489782ba8617017402c8fd5030a04cc769805b20ce02b405f84b110aa084417290d306160d741b181af0da61d1422c9237112e3d82185c05d1da602b405f84b1017a02ec1a8931f00ba0c9c18595b511e2420c1208f609fc302b41f380bf096210e4ae08f730b120094ae493e308aa115c7f088d705460844ac84fe18da602ec02e805b00b2008c00b8fe12a1a0cb41b1836d2a42)))) (q (q (ReplayFast.packedGroup 6 0x1392b3dc62f0742530ab3cc511073a138a6edc54f0aae376aa05c2c5106e502ab3bc3a1285d59d62a78553192137462a785570aa6374270dc54f0aa6386a45bc0f5116d59ce2898cfcace305a41ac831eacdf075c5c748a5914a13aab36c2c51fa20b72b24d649102d59ae0ed8b2ca49b1654346924cacd30b1434a86f0accf144c64b5665a9b20b8ab1dc6b70d1658eab31c5430cf5530e34094c2acc3077cad3d5a72231597e28b9118acbb1a6c1ee8504ac831a34b20565b8a2658eab2cc1df2caf0b1416e555186525542897d12f0d8950d6a1a86c4acab1e24170565395b22b5c2aa8ae495b3155c2a98ad8aca3013404b564b902e20643c487e32c960b82b27c2a304d959362898a9ea9fb144c45bc8b729f9592e33184e8ac931f8c27551b3a3661a7ab23c78b05d159160e982dcac87076ca2256418bea1a82b1fc7870f121f8c362865b09d158f63178f52ac771a0c9fa5433a86613aab1cc31b033205a2b1bd1670b61569e16295a6ac6b024413856338d3619eab18c47b09692e8e30285fb174558be03d911709de13c41c28101006958b62ff8c6eac5758ac6d58523148d58ae28e8521145158a60618358a80b0ed4a0253f18f321a2c9f8562786565102b12c0df0215588e33e867f194525fe0f0897eac4306641ab54178fe2505ab0fc14d06115876018801f021d586e0a6817aac330b141705617894e031ab0ac0f505bd584e34286e10da5584626580348d4703d4351560f8d260cec36c560d81e205340be560b8ca61a7ab04c69b0a09581e34d85f0a347468c9ae54cd8d761a0ca66560589d2580e3f18816ac0349448d9925ea27344e49f753f38d16144c9f995ecab93572443255ff8a26145c6d655fda34a1b62a7ed19f10821e043ee94fcab831adcae055fb90821a828ccd19909d157e6a1984e8abef1a6428255f58d2e179aaf9c77f05b957c607a89dcabdf56ec42055ed89765402af5c03505ae57a6266867aabcf0cccaed55e5a85e2102af1c5ff2bb5578600f81e6abbf0ad413a54418d0a5102aeec3092346493aaecc85f233d575e02a8462abab129cae6c3b108c53ebe7d79118ab971f943c494d6ab93210c92f55c78cfa1a0464655c1904e210492f50678b7e419aadac3371079566635b88271082542a481c1e112052b4e288851315a5565628885131b6d561e420869eaae713ac45082e2aaa7103c2f8860caa63037c08855219de615fc77654fd89ca198c16f54af8d6e1a2c9fa54a7a4c61a92a50c68b0d1e311aa3bc5110a2631c2a29c69328a54f8623793e0a773067c9dc526f831249ba903c6bb240d3d4e2fa8f52a82717f4a7e53c788d652827d3c4911f4d3f0631b8fc08b13010ca90436d86da16229e0c18f2a614cbe23b94a69b7717d46dd51ad819a525a8a1c04100fd44d62a69412844b0a0c112509988de45822b2c1950ac9218601c886086ab19f41aa41c98392081280dc05521313f6e0cd8fda8dd3066c3745017808202027f8c29d28f13f9e19d88329f6b06849254e8d819652ba72bc0e52781393e065932e933719f48a1453f833614fa3e8c5cb1f691dc637094c48ed70bc4a5f453b83364f1a224c2952269027648c86830c5a01cc03680710c6e23cc4da81df04961dcc3b8809d1cae1b1204ec771136a2464a3b806d00e618b4038863711e6077c125876b246655244ac87ef087201bc3e88ff1202e11240268559013a14ec0b0899e8fa31dc44da891900da01cc31680710c6e23cc0ef824b0ed648ccaa489590ee61a0c11c91ad1d1a1b123b8c9b5123201b431680710c6e23cc0ef824b0ee61a0c30c87711c9e1b123b8c619136a246403680730c5a01c431b88f303be092c3b592332a9225643f786d100de11242ac853b133e15047f3918723591126039806d0c5a51dc03888f304961dc43e8844709221dac919954912b21dcc21c86831336112480d9553133e1ae4362501b80e20274026857f2035556e2e09106aaaf05842a455538da255460b085470cf20c82aa4c06f00e20c224cdc6c90b152636246876f8532031a224d4770c5a01cc03680710c6e23b44d281df04961dbc3b5877123261fbc3e88449072a0e844c6899b09e603c4171499b80de01cc25c84c30a7a266aa94c161210d52160df9200a8ef18d44c454758bf207643189444a77f0a3c103533b805e006c0f352cfa59e00040069488a623037400d80312553508c1de5271837e0812936c00d079148b6a428624a3f704ccac251c5a3be018a89bc37d0799442e11f9306a20f567caa850f9891a43b60d08574a1b306e4a9450a780a20442852c0cd0b193e9e1f9830c86170c2c7d34b7587420e745ba4db39b6e52446d9500b8072402a29fc0ed0a7d42762018585093942661269282a10f130c2a341138336044a837c67b24fe41a62ce8034a0cf1a2c8e286d6a07f0d6c1ac8325064140de2e79542a01751d40304fff81da150c8df4f69a01608447b44fdf831604cc8f692269fbb17441034fdb890a15042ba4fd981ca49027ebc6350b3e10bc3114fd19fa23f5c53981db14e93f5e0eb81d915153f4652d8a6903be29727e4c0dd277d3f1634d85e69f8308cc1364fb58cde19a433a91bb051e080a7d5d28f02a93ea602780949ed701bc06c818b23dd3d9631785ae9ea71a342ca95110d413cde162913685a718bc89942bd8b82) (q (ReplayFast.packedGroup 6 0x380a9fac1a10a194a86848902f047e41f25f8cbf50a262fc26d7c67d2dc64fd26d1c04f25412fe65fc8c230a22304a6cec2172f2912be23f84ae96b30cec1a08b58918b07844624a259b4628942908d9c9b47146c2898a269a4f1a2cb86486f8d1621ba666cd2706823332516cdaf145a368c70057a1866e469c9398306af3f0bd4867579da126084483049ab932e273c28989aa9b83445c01a810109e136c62ac95c89b4b37046d88da4af37049c0d156e98126117a805d00b1eb135d6b748cf09abb144c65a4d579aae35746ba85111afd355e6ab85170a2635626e0cdc11c26144471b4db18a2e144c6d84d118d223442bccd0af06be4242bcbc3370605287619a8a1caf2b5584822579385b249fabc8c053021d331668f834119895e3e19d833719795e360ad854aaf171e3c432578981c2038c33d5787843a0854822578589960e4abc1c2c7058a32dabc0c8d324bd5c56b8a960eadf707cc8c456f7adf6154cb7b577f9a2e0cd46a95777892a5ddabbec08702f5546e06380872a355dee2688546aef331fc24a8c6eaeef0e6428890f2ab935724ad857758ade16329bbc34d26ed5dce31b84e69bb70cbc04382b504e1373e6ed8dce804f005c013805d077e1062bb8d1990a715dbe0ef969898cf27fc2918c66aedb180459449ebaeda145c28d89eaaedb2fc429189eeaed7113c36957698db65d9e2ac858eaecb0b6c27457638d3617a27f9cff305b95d8622a93a4aebf142c9c58504aebb1a2c3478d16aeb717d465357598c26433ab62c1df2d895d5e0b0854aaeab091c8055753816202bc1ac57518bee3902ba7c5ff0c022df2ba6c5591fcd5d2e19d8360ae9318045b857478ace5002ba2cc3103be32aa332c6e50b2114be0ef867f0d265a34b2c9717058a1e242978664ae87153c60d51b9a82214e26fbc6970dc246e26ecc6e129d537366ec854f0aa237326eccdf70aae3762254c39b0c0653ca250c4a90942031aba0c5131c095cf6162973cae7f153c67a51a1875a4682b9ed73d09e153de33f94f6ae7b03c48b256c1ad8216c2b9dc69b0cf641a62cd9068ae73058418e5737875a13cab9ac4bb2837210441f87f1223e506c29c57338a26322aaecc68b2bb14e8e9d185b09717154c5c5573186520584a008573287d5cbe3008bb0ae5b0f74209572b8996166cb1957298aa6156ca65925d10653f1633b8fc4a74720549d157278a4228eaa05c68f2815228645084e8ae4b0e841ce8d98a6670e841ce8d948bd70f742f54e1b858a4cca701ce1b1c055c8e5c1855117315c86047817eac2b0b14b0a566b83be59aab53c1db2d4d5c7e2a9854d1bf15c760a68178a5b3014496c566bacd62f12b8dc65510615c662a99688ae2f3f9cb8ad1a52cad1dce0ef95a104961dcc40c57018aa65c026f9c5530a9a37ca4f0c1d913c1170e0f985c2ae2705040bc5617875e5af224fc49f2c2d09be02e826ea9ef077ca7b5711872a4e92449c16111252f9e07a96f296d72f9c0ec8b6aa4d349a4284570f853a54d2b86d19f22421b626d1c51f1b45111e2bf8446ae1707844be570989960f541c954af8cfa52baa0bc54d282e14dab83d1d90f6d1f7e3f987df10fd252637185110a2a25245155705892a3682b81c04f02f950fe190943f06395c062a68df4adf75bec6ff56ff855255c2b7ec5550aa631d2b7dc5571bc15be641388630db95bde2aa8dcaa9f31a6ca7c56f587ba106ab79c2c522c922de28d88b6ade30f747e24df1858a0baa6e8cdd11be15bbe1cc887e896f12dc8cf4df19be215542a68dc29be337142a88df0a99712eca654daf9b5e28b2b76c5130a2e146c51356eb90fe324a6d7c5150a3236ba6d2ce030a3a3692b74cd030a22335aa3bc2c50d1e0ba270cc5530a9e38626abcd571ae135e6154836098e335e46388c9b0a2232326bccd7928ee14746334d7998d6145c6424d578a3a355a526cce90a2e334251ec5530a9e35e2516ca4d145a144451e54d180ea01ec05580b929a121e60f08878804301dc01096dcadcf5b6418d56e58a9a37dab71c68b2dc31a3c3468d12adbf14744fe54a78cfa529a63bc5550a9a31dab6ec31d063e01e4b6c56db80ee01e418f50e18afa161487050e3a1be15fc87156d985aa0b5c01a56d786be40928b2c68322c95b5623080cb09695b4e18d861d0cf55b4607d91db03595b3e9b784b4ad9b04140bf556faade1b62b65c1d705b95b2614e85ec8a7b053429e56c783ae595a837c03505aa41bab62d25f2d8744cc42086612b495b0632b958aad7f012c04a56bd820a13d2b5dd4d928895ad631896b4ad73077c0ed8b22ad6f464ca8756b583be5a32b59c1df03b62caab58cc790aa23242b57c08f076a118aa46c67d291a3432b56c67d27e95aae24a8586ad53084482d56a783be2c829fcc67d27f15a9633b831aad47180453856a1870a5a7e02983baad3b03c4a6b569b83ae2e72b4cd4db05c55a5e19d9119107e15e488f8832ad2b2be42aa8ada95831554560569381e213c2571cb010aaa2b8ab48ce2d0aaa379ab47ca890aaa2a0aa0dd1b5029a506ab46c68328695a2e15491449b9f37e42a88dce99cf339c2a68ce8ad1330242a68c0aad0f1a0c413568583be59ba37bc6f70d415a0e25b950aa6ab0cec9aa54e98c62209a40bd4e9102d2c660ef81db16315a061c78504acff200c3de567d81ea) (ReplayFast.packedGroup 6 0x10627e1c0552f59273e228943a93731b8435749ab80de000c8f849a78d2655824cbc27b220d264e34991951065012631c82b8802b0dfc0248014931713f427b94b4930b05bc0b44983a37608124bfc5d7273925ee01d80d502a65f540314973832622424b7c4752a99259e234954c92c701e414a80c692bb11bc1c083c8928703540c1815292770ffc2209394839f08ec0e78622925f15f40c4931892370394374472580761c92091c19302452426065847b08a2025c00f8436919f04cc7dd48c9830e241245ac70500c522662cc93fa90ef507c182487582c219e418e48738aa653f2275c69909d621cc4d38899116a14842898023002e21d408595b690eb016417a814890e7269c44c88b50a42144c275887312c646a443b4873934e226445a85210a261a6ca3f8559123621d44398581119d21ce48a890910e62324b5e4875925e46a443a48cf867655c4b8b95db225608642d488ce923726ac8d4888a916b22642758673134e02fc05d80591276246c2be81a9116a22240a189cf28fe03c42ba9731128625747f3895fa34a49424a3c46d256522662758899127655dc05e80bb1286273c1ac833b05ea42ba49dc69912dd248619a892a9133428444c490f859a546245cc555104d22662758969017613ac487869b0d12467c41f911f0ce602fc02e8059127622e44a388990a1a0cdc2ba9731124122e605f80bb00ba01647f383351172257c28697310ae924ee8cf883f0f16078409595d9128e270448e82c528ee0baca7081f301a64d1a487c9a7127613ac4b9869d00b60bdcab2869b0352259c487905c92e724ec27588772bb20cec43a493b934e13ac49d495786520c724a7c477036a488249dc9730352222a49bc41f0c45036e06d80d309c92206b1e888092570b1c1824929859a0ba2487c5c120cd24160d5923900c5240e0a6883a91ff0fb487b46718176008ca8686d3065a059a275c69909d619c448d869912860b144d389cf0d6e25fc9b79423131603c42aa89b90c5e4592338c4eb0d3619c44d3891703c223fc4e0893b12f61adc9b789850aaa26bc317973c91ff13ac48b81e112fa02fc05d936f28fe508c2ba80f1287a0e5447f82c51206260c84b9640920758f44d948ff925658f449b48fba2ce3d92464c39512064dbc482963d121d13ae34c89a7017e02ec02c8023002e51fc2ac857509d623ec48d8909123a144c464980110e5232648485130ce6016401180172bb20ccc1a08143119223fa275c0bf017651fc2ba85590d3619cc4d380590046005cbff980309d6270449d89931106144caec83330682050c4ab88c982220c94b9c44eb910a0784a3f855906ba1a24339805d00b2008c00b814301e2044419688c90aa6144ca04919f1f86161c42084910fba13ac1ca8415125123264cb88c90bfa576cb0083332e72253ac01c9a72ffe0164011801702561484c00c10f2b655ffe34c89c29f87016c02c8fc3030a06ac3a292370e5a018c001811caffb0b3419a82e8aff70c9c9fb57f982560be2bfbd3fb04665a929fdc63727f518460208610a59b11a496657f584fe0ac2738c12d1ce14f2604993c89f830c9c7e055038c6a540abf9c6e10b1d46b620791ac9a871adc6a156238d06588a79bc6831e6d478e09891e2a4b719f492d49d180e6274290cc06f243148862e0922105795fc61fe97ef807e018abf6c7530e0a5fae030800503f1522609992cd07e645b442b801100065222a74c67f29d1510e2c39443234d50ce3409432a98319fca6057e9856a0acc06357e78aa21d2a1dcc0530771217e42f950aafcb156c41957e3849a0dd2aefc0872bbd5f8631284490be15f7e7f58ff91fde3edc1069584afbb50e49d3845cafb7142cbd28508afb319c433980eeaf97022422f4021865202d405b835900415ac6b6c803501fa057426697ca98ef31dcb5857d7815e5eeabeac7370e015f4e2f0867aafa30cb40bf4a07866e281a6bac5450a964f3c0cd80c6949b29346ba57cfa81a06640bd578f82fe05ec06f947a9b1f5e3c6c757cd806a0574b6e57cb824a03ba805d02f2016083482e57c982ba03babe3d041041a41c2af6c1050b1e05dc29f84f08fbf1f7caf655fd866e57f492757c58ace4ffabe1c2c72f6d5f062b3858e9a871ae435d8d42af7f195c8d3540589825012af4c69b2bd15ef603b8079064153d6365817ea0e70cdc6bc5013a0e653d4809507da0fa42441208f58af7746fc0bd57ad80f65eb2bdcc1a10639406680c90771e9a09148125019a03208fc1238f44a0333cc41209018978f0cec19b8bc6af6f0cdc182577b82be5deabdac7a10a915ece14682930c4940a6146823a9e9f422c7a7824720514d6e022935aaf63065c0728128af5f06648df57ad870a00d2accc67d2b3156ce09c95b2999f2e340f98dfc942f144c50b438f871e10da526ca4d0a3a333a688d1a710663442bd5d09104224172299c797106e14cc18255c78d06571aabcd57928fd5ea614d8202af4f0d7c7fa57a589120f9242ad0a91fc6215483857a382ae05e2bcac69328495e3e6aa83351a315586b2b92352849335e0ad8546999f333c668851319ad52f634594bd281d3336bc78ccc99630cdc658529b8076018a5b9c0d30b2d2d965ab8b65066a2dca5acc1d72bb92d0e5ac929b168536766ce956120115c7e0eb821eae1b075c9274e03ae3e))) (q (ReplayFast.packedGroup 6 0x25d417682eb03da333c199960706ea1234bf498871815554ea0d89b10d0e554cc478dfeb1231bec411588f9dd61a142be8ef3311b103c309580b8666264aaa9c44b01e213fc0a1541b889603c40a186c70b1e15dc34284ff2836184c225812b13623b8c01d83f52a3b602c031541b889615dc09583e70a4a1fac382929a959f19a436786c70d0a18345678375258e0a4cb034acf8cd2199c342951d0536554a520c68515a62bfc28b8ace94531a1430949dd8b0a3a3a4ebc7b50fcd274e0ed8c0c889704ec225868514b1112e5028687089628ea3fad7e906e9112e28b8a2b0a26292c26f84d509c228a44d8866d0d9e62342ac85670896274c4ee89d730c2497ca0d89d4889726c4270988d0ace156426f84d5145203c436786c729d616440bf9837148a28cc248807d029a18bc22587f50a7128a64d880f10d9e1a1ca8b8a3909c2135426f85170a2628a45238a5324be21043f8988d0ab2159c520971d0a71623633386c70cd61414c3d858ab1174b7c4ae588988a2032c23d84b0b10f18c4c2c5885878614128ebd1d70b5d61ae363986b018d5476363915f053e5472c37ced900aa61bac41c1b504f607e2c40d2df00cd1fb63f687489dd715f42c28eeab0ff114c1df587d88ae4f92c3dc40b081e3b6257cc68515f22c12c3cc685160961de2ca8926b0eb1b1cc38c56f0b1d565636381a10b1d38ae342868718e22fe40ef8e072b2a38aac37c687253d34ee342868719e2384c1a08d3ab0d715b4a8e56c99b6e1b1c2c785910ade449aac7c5130a36292a971cd451c592be63438ae70a262be26d5c66d0d9e36aa6dbc6670cd6563a6d5d7bd111d26c6c3589b11b6e145c28d8a6d13ce4b8c2f986851b5660b2971d74f16f536de4d88685175d36ae07886690cce1b3c33583dd0a1614142f385ed024e36aa4d8d86b0d0a26c43008db7289e03d452c4db78c02180c6db92e32d9161b62468504a5c31b3c97056c98be61a14b7a982ca5c717cc30086031b6e03c433486670d9e1a1433589c3305a271c1ee850b0a0a179c2f68b0d024e11fc14e92e3018d36de3428dbc936361ac34289b10a2e38f24d8c5f301e219a433386cf0d0a19ac4d88db7160a5b242858505033e61cc2f385ed1b57123414e986f02fe032c20d49b1b0d603c428985fd0a3626c46d584ff2d92050c5144dab9b565b261ee98729b571b1c2c78daa936336d433586670a0a142c0cf85f30cd261b4c38847f13625b24c39c685305926c602c86690cce61bc06385ed136161c62558e28b0df0164a76586d8d8e1644714586b8d0e61ac70286850d0e1804707586b8d0e2e4ac34c6c709561642c33d7632c0e0f7430958658c6e618e2cc8624b0c3076cbc045c38d2a170a930d2612e3d5b4e18c853b2da5617e06f86e8ac9f0cd488a83610442593ac2ec687227d616e2a581130a8961660ef9518b0af50bcac35855b0a217c2c29c22f22f15b26b6485e6b0a30a6ca9a555783b65462a69c4312aad24a61a0868f0bfa24a4a69925eb09f123424293d6af73066cbdc504f89920e3a494c1f31251409e8278211041a409a827d011042e413a164c2c905bd613613c92f0a41b0d7c13e920c804b00cc0158025003a0ca4b73584b837e4f8a94bd80d042e4a5ab62c68b0c625b12c24c6870da5611e2ad95b0ada3034c0c296d0b08b0134a1b58438982508c277805327196106a11805309dd60fe1a082cd0605598eb318320b07b001c03287090fb211b484e583b88a2012ca1b583981be038c2a358378d9e05e2aadc4772ab5567601f837f0882567403251afa22a0cd48d75835b06a40c4849820b20c160d6c1a8219041e4112c1ad01d04264022b8dc55b223e1fbcb8d86d6b0670e6c7b25831a6c2193ac16d82f305a2eba595cba7167a077c5954ca383ae0764651582fb05e60c45d24bb3976631040eb8bce9767076c0ec8bb2b06317d45d5582f8bfa180471c582d9c7a17e472053678c0638f280bd01726ce06c2a76d4ed018d603601e980cb05708740345829807a018a3bdc7470ef5609e09f81331f95233e09f88ceb04b0844bf65823807201fac10c60114d9607ebc4810ab03b458c9f142358c9a08d4312581b82824e2ac0cd4b50475605e24285412a6d60560cc8317276924160c281331209604e2968168a52f4a5c15551e984fa47a2c08c5cb0cf55f7e8dd97deb01f166433d580d842e0182c05c7050fd61492c04c03900c5601e05780c309615ffe00d97fe860b0b3418258058336059ac01c77d22e96006038806f1e35474613f91d12fe91d860db823f0ec15ffe01883baaf2700cc0189792a5b7061496d811aae7309e415847b38f661c52871c32f0c6e584a870d0e121c55cc60e3829524014eae4c1820701d24eaab61d3ed07965b06006801303d559fe14992bb22a54db61f7936cab6f59fc321558988f211b42c3534fa69e4acaab2c4310a95558614e8206aa33546432996c0aa335b0c350540bab12019297cc683281507a602a92f903d153f62338498a87701540f45409af12043a9a3c6e1105d166e2cd83e10bd94ace17482ed03220472416c82d234d47c62428436a34b19e4339850893df46944f9851313dd308e6098c230a2a27ea8d2c5210a36302a3fec56102a61cdc3fe51958c6a51026a2cd45068233f28b3d11709dd428621a8544a12f133428550678bc6) (q (ReplayFast.packedGroup 6 0x555a3fac32f0fe938ae558854f155d381e0829450885318e415997e9094210a422f4dab8aaa2aca69dc233064e3f0468cc2730192025a67dc3190cf5333e10487d10c4930fe3438eb326463ad25e6c6c70b2129c65388eec972b0a7c3124af9890e4d02567c3f307fa2b3a569c42b0c452b3ec378ee294e30fcc7714a4daeb63282520d73130cd26c6ad286610b65263e3179518837706d40dd82dc919313fc20a4571960e076c538444b8d1e22b4b2b41b1889604ac4d880f10d8e1a14343814b028601644c784e10ae206c42bb858f033e0bd46d5835d09fe23245148ed9076e10e452690171cb5232636385910b1e11fc1f39869224e232413b828f159e0a4c7718ea714823bd20d8c98f03622b4c2898c9895a71a140d88caa93a72ce464a81d9177915c60d8898f09c2112c09589b10d0a1a1c2b881e31d2a3a1c01d89d318e20f9c206841100c63a2474786ff0e12161423487b50fb2326c64a83cf2c7a4db24e9c6c70b2210445144571931e138422580f1028601640a589b10d8e1a1417a8dab0ae216442c7847f033e5fa427f86c70b1e067c02c8687119228a476c8e9512eb01549ab83bc91931b1c3678b9506e915c622580f10286052c0d8898f025615c4270868511922a242898a90919336ac34282f501e21b3c0bf983728a2021c046803b119115c634281b10d0e31c422580f102960bd41ae898f09c2050c09586cf007625d42b8817e92eb06c422580f10286263c4d884e10d0a1a1c638987b12ea30fc64d868f192a0f0c6d5814b05ea016408a86cf0d8e299c09383d907ba5fa464b837503e6165419985c531220b9a4bac4ff1dd515c63439451011a13fc1ea83bf15a506c64c784e1089603c40a1814b025626c436786850d0e03dc17a8dab06ba25d40bf983713a615c40d89451010e023446484ff15a60e0c1df4ad39d0e3b5c12f81e703123acc0df928104223a72464c0590cce1b3c363866b0a0a23247438ed3250e097c0f38eab06ea3acc0df83f504f2457c74e89dd1db523261ae86cf0d0e1b341df83b700660f9c0f388c906ce333a0d8c68703c63a547438da3009e3a3c99185851d1206c43a392cc8ae3050cc1b819701ca1b3c0bf8dab0d0a052c17a80590cd2199c363866b15f20dd42b88b0b0a2638ac5e6850519f64b8496482770526581c569860d1b46106a67dc6690d9a5a125e6c4ff179915c6333866d0d9e19acbf48251063646fc2b885450906141257cc1d30d0a0bd433386cf0d9a19ac1b38af90a0a2f34667d24304d92f3658585131dd661ec7154b0bad725a6c60e4af98cd21b349218fdb0c512b4e74e8edb1da60fd4520c20d2ab5274e0728dab0d0a0bd402c86c70b22163c66780cb0ada159c9bb97ae92eb274c22580f1028636ac342814b05ea263c02c89b10d8e049c4ba8a410a2e2b4c2c78ccf0ab213fc19983672bb62e5456a4ad395a62be40ed8a6694831a14520987895a71a142bb851315f229060ed8a6e92eb03c40a18127058a36ac342814b05ea03dc02c8115025625d4288851315a656943c68a410d262c42520c68514de0d7433486670d9e1b1c33582eb05da0ccc0f681f306ea23245e68b0a92eb0b140788143022a052c67d868f148225d453382eb0666333a67dc2c50d0a04543638aff0b1e333c2ac980b162129060788143024e0b14342814b05ea0d746d580f700b2045409586690cce1b3c363866b0a2e1a3c4ba82eb05da0ccc0f681f306ea333c4648afb14822f360f183dd2c0e61b4bf44a4d8d8e1a142c894eb08ae184c76c49d3931e112c4d8868501e2052c17a835d01ee050c09586cf0d8e1a1c5e683751a32333c52689d3169a33f41f38cfa999f1b1c367868505ea0dd409381251b560164334866d0b22163c066856d0ace4bb4bf492d3258e0a4cc33831b199e46fcb898fd09a331b3c34285770a22144c4e98b551a1633ee0bf81db270e23264648e84979b03c434284df09c20ccc5e685770a26274c68c8b551a1660dc0ed814d107a32f4ab58cfb29961fcc8c988130b66323633082dc979b03c40a5868505ea050c1b3812706ba36ac07b805902561b1c680858f09fe2e545148ee307ea018c91c81b0972b1b1c2c7859108fe0f9cc3496c922be09dc567829b1dc63a9c77a8ebd13bb0844aad49d3ac9a2a924c7c9b10cce1a14343866b2aa6263c4e98cf10a0a15644ee83332bb633ca4eec687169233ac3428cf10cda1b3c67998612d8a32d49fb8bcc93a71a1c61e498f9362506caa986690cce19b436786850d0e1b34335898f191a141434785590d4220fc88f89d3191e46d41a095c9189a18ecc4949d38d0e1a1464683332bb6323a4c7c44b01e2050c0a589b12836554c4c789d30cd6199c28285590d0a1a1c5ca8e0703b6049c1628dab05ea016408a89dd0666264c70949dd8cd6199c28285590d0a1a1c334866d0d9e1b1c366837513ba384c4c98d3b31270c747ed862293bb123414997e925da078c4ee49d3858a112c07881431b561a140a582f51362554c02c81150cd2199c36786c70d9a19ac34786a1108220fc3c0878b05d60ccc1ba9657024e14144e997e92d0b1214246862293a75a1434389d3163d623e342860cad0b1a1cb424ccf8d0a5fa40f1860d1d29263e02c81150cd2199c36786c70d0a1a1c335898f1c0237ec64281270a0a0bd467482c50d1e) (ReplayFast.packedGroup 6 0x51cc13b829b05223bfc77e8f0103724c9c0fc87570f464d8ac81c289042a1194244847d0906191c7888f0d1e161014c5c855f093962062dd83f731020f3ac36c1a130da3c42ae8c2851e2a09e478093db2ba16346c6885b92ac16346c818f012392634477d590384f263fac80c5b9256163feb988efeb1fb62943ec8732b1f7019410d98f9a3923beac7bc46731eb0dfc21058b387ce10041f283831e0d4c9e46d85bf0b7a3c249938f1490573c5423685b904ee03141ee882b1dee0644c798efd052a3bfcc5994b2b1e70644172922b244a48443a8800f03f948ae004800b245563c614d98951df920ae1f0882ab1df3c5406280b108da11dc23c8f0d1e123c441f083dd0b3248b42b384b4963709ac11f8217163562eec7181aea7b7178c78485d11e2600f41fb821b00ca1bfc38393db0efa3c04156c279047e0ab29edc0cd1e1a4f6c234846d1e12178c78a53db819a3c3401e85b931764f6c78458bb80e2178c78a82852356203477b8189317563a60db8281041a07e2c73c0cd1e1a11a423598bb1e1157460668f0d0162639c77e95d131d2080aae8c0cd1e1a639c77e80b131de3c24ae88202b1df0334c76d4891e1957460668f0d006604cc0c280b307ca0f9c78798290b0a1c1491b874731b65744c75cf0506ba5d4ac74ce4908d211ac7848a231e21639e0388133030a0a0410691ab2b0a11ac2368f031e0a3c4478a98e586ce3ed2c71c12b026663860948ef68ac73c3c0a1858509fe3c4423581890ac54ad613c823f252e4ad493b515588d64552c6fc00f03f163760c3827d1019636e038828324494b5e13d82811e024b5c77f5463a4fe518ac6cc48d090e3c4478580730312489491198cd12b9635e780821704fe082415698d5847e3bfac69c1c7037e0c9c9b458d1843600f49ef58cf86ce3c0ac66c3ef1e1d632ec4a8efd037e20a491198c90b720812c64c3f3318f11dc1e758c5a90a3bea3b4c2850ed122f603888bcb1873bfca2c8ef8b1830394a4e58bf80e201cc77f8f0b08f651cac4ac5c108ee3c3cc5283ef31621f5a91dc289042220961f9955a8c83082c11f88448c0f0ccc2de821304f64d8c32084791e220684303800503723bfc14b80650e0e1df491d83588c0f16f4109827b03f21d5c8fc88250dfe181cc15813f2bb147762de91dd312962f677b98bb89fe3c428eec00100164772c5cc07308ce1c5a3aacef7290e1d52c5bc32902fd62d69108f02ab6f085c77d43f184fe16ec1f884692b6e0f3ac59c8030c8562c691183ceb15f0fd478752218302060c0c481871df23c4478284f90a02392491098511df94f4617f9276a44313fc9218eff1e125ec478783f5025613e4280807700b239249108f15053e457c1ad8315278a19ea910d221265e001c9e8522188ee17040dc80710512016472492210796084410692230f7e3c0477d8709244a62bc09593d300c63c1c01b81830312061c77c8f111e0a01dc072850109f20d9c8b1946b24fe00d2c57d7b1315b060c77c482b851611b41f284ff0b723c4478786d5032a191c9e3880110554a3e2e0837d08ee0f422e6c25f1b450546913928f02a1171e2e685c6addb103481b56cb865e021c0bf4a379af25154b654a2d87da0fcc8794a25945a2894b7685230a3a28dac55c6310c5e301a8bcc51b0a4237ea5f7c21d042e41025ebcd0d1b0e0cd46a74bc9979233241a08d2297930cec19b8cb8978f2f1c5e48bd706822fba5e3cbc717aa0cd45f14a2389ee13f48dd4a1d940e28745114a07940e284a6c7cccd1b1d357688c8d0c998f33346638337196e0cec6ae4cc7998a144c66383411a41308e193917893df27bc61158a98a0619ea7d8d8a91f62110478658a9888610ec78558a7860208aa956d2ad29f900568b68014b14b11a42c283ef0939628e74881b11cb962860c28120b13f01541df589d80960442c4dc04f0d0e61fac4cc7d50f8a1082c4bc053022161fe1c2987ea9fb10eca7e58958512085438b5893880612749518062b12306c47774e6583623992c37c209297609cac36c479235561a634282f51d9560de1428644af3b4794adf801107915e1ebc39031041a4182bc3c215043640228bcd17903320c6a504d7872f39281e5038a08abe357c4549580b8cee187481f580583a63f02a08c4bb282214da65bc337067632dabdac5752d36031a813c0eb02cd401e803902699630cec6584d7799e634f419a8d7696632cc458c8b6ea8770ef4019943aac9b007401983bc9c371304b1949c78d1e386a46dc8db138d465e88c91972229271eb2689c6ad3702e405a807b00ee5ed2b26c0b9016e01ec03c85f32c9a20bc364864f0c4d5a16179885cac9b59342f9882f2ce31b2ca63564dad3602e434b964d016e02d403d802900f200ac03b85f30d5e5a1436587650f4259c4900888f22ba17a2b5cc07500f21b243658272ad3717cca7d56858d2e02e405b807b00f21abc3649372ac9b17cc9a389c6abdf0c94bde55a58c6e4dc289fc639227d555e03d80792a810c362f983f70619401e10a821d0436401aa77c46f29dd554e911895ca9cf02e405b807b00f2539aa0dc5b907a14fde03c8077270f0c9418f53578c02076caf7925ea5c300cc01882d8a5032acc2a98aaea02f00c4267854b300a1512775c32704a20a441908199018d2bb6576855315fd3b5e3618e8f8c02))))) (q (q (q (ReplayFast.packedGroup 6 0x1c414284770e351f4639087bf32010d0e14782bb047a18ec3e884690786392424291fb1e164adc3db87bd242a1f1440195bf0baa5cc477f828521321bd4324822905fe0d0c0a78f051df214fcc2a55bf8412080ca51ceff03664fd61428226a3f716e48fd92dba77e3bf28fdc5b90b82512c78a41a3ab7e0f22090c1a302423c348f3c4031e1d0806bf88f0683473c3c0d18efd02423c34100846b1e220684782819f1dee0b940cd94690b0a04d48fd92da84030484786818104023c140ce819903423bdca348f1126d20474399888d8fb245f2100c1211e1a080444681a31dfa060414392f10e8e479c77b819f1e2215fc8fd986d035d47ee05780c106ba0d7c15f8f00a3cf068c77e828731e522360d18efd00de028477c819703323bdcc798f04840322340d18efd050e07d40f88f05322e6474100488d8b72223478481a31dfa030c787986d23ce3c1c9ce8f13042a47ec000990ca3cf61b40908f0d03463bf40c0803f2fe2643437f81f30e52203403780091df2046c0cb8ef6a3c301c40398eff0c3e3c2a8d5c03f1e0d22368d5888ca38b0fa49b5488d82423c344468ef7033e3c442bf8f0f0b1a61b41f78127144d46ae0908f0d08d2223477b81971df201bc0c081a31dfa06747828287244a488c06180c107ce0f3c99785b90c9e3c52446cf0f02423c34c7e813503463bf4c5091ab32110d2e23a91c51e1104860908f05033a066477b946906960dde8b688568697528c78981211e0a06847889917033a3bdc0cc946906960ddc78491c51df201bc0d18efd03021c1494c8efb111a4bc28e2c47908e23c549fa8f0a911b068c77e80c1050209ecc8f437782423c140cc8ef900de0684788819d1dee51a4c8b81a31dfa06040608475111a40e48f3916d1e020a043828eff2532629c77d434b87ce1044783803f238a2232090d4a31e26068c77e818101820a1c0908ef7032e067c77c8f1100de61b41a58f0123c264443a08376b2230604a52880d1e1611e423a8f151e12103c9fac38b206d47861ae93a0869761b40908ef7033e3c440d18efd030208441af834b06ef06bc2be8f0e8697048477b81971df201bc0cf8f1103463bf414381810e861d0490a880d32224fd478a4121b0da068c77e82e5030204840d18efd05ca0a1c0c080c301821cc48b6837723aa648410682111df63c049d793a1049a0d7477f834b00e206e486c91e10b72454c78a592183463bf40c09584b23f3bfc78098a7849a4ebaa51d8a703463bf410a818129463c242df83f72d860a1c7829917235664768ef8068a94761b4a515917833a521aa51d9171e1601ccc538f0f23f7068c77e821523f63c4420380690dfe48dc39494a323563c12c8bc1a31dfa0854c538181322e0f9c2058f07007e646478a990d0502646e30f8efeb21b61b40d18efd030248140378ef9032e0664c865919842a0a248ee59178716068c77e82150be6030ca1c91710b72645c783803f0802019437f91f91faa3bfc2cc861f0bd1645e06180af3229629e0d18efd042a030c05791fb1e2211c478598a707ce10047839915889a12c2c53d9111e2a629c37f9913b0da01a28fdc1a31dfa06040cf81a11dee47ec7825911814e068c77e818108f23c440cf81a1321b1d54782590985ca3c12c53c7290ebe068c77e8181314e3c149fa8f11033e47ec77b58a7833a066477b946910ad4fd605381a31dfa06042388f0b0eaa065c77c861f1dfe06e4c5352ab880a64228d5c181033a06649fa8ef6840306740cc990d1ded068ec3691ab0346065c77c819d1e0a080405780c100c21bfc383875f0efa4804b9881b3037e3bfc77d910b044a4aac78051ab818200f4c6241a384023bdc0d18f1530da46aac87c5d70405068e06092011dee04cc0d18f0eb21311ac9574b179dfe3bec780826b047e2c5a9fad46902390806c368200a6d304d4787471f88ee3c52100c0c1040e080478981810b7217442eb8f151e1211dc9b48ef7033a065c0cf8f051df23c4414586d500de1c7a9b4c0af018248040df8efb042e3c0415f8f03042e3c041b39908a49306749fa41a3830206fc77d803d321e068c782819d03323bdca3492488347071c77f8283066606fcc8780711df600f40c08061240a1c1438387470efa442c780991126d23c44789819f03463bdac88c1810afa11d478481af0bc60d74b3f590f9df6086c10b8f1326d23c02c85d2011df961b609f8f0ea35703049009731037e3bfc77d8071050a61b4b988eff050a01c40609201037e3bec10381a323563c4c23b85d71e1164260d18f131e0a060406094852e62081c77d8eff0bae17447848f1508ee636c91b98af30514da605780c10ba24e0c15f820906564da20d1c0c1321664240d18f151e0a060406091c91df600f4ab092012e6201842f181b31dfe1bfc91b8f090506636c3af84751e22066cc538ef8b21b489c77c590983463c540608f0126c70874782835f04fa521477d803d252e08fc77f912d04123c242dc861f27be3c2a0d1cf050182068c780821d22ea1de4a429237301a3bea0d1c1a31df2066c9b180c13212642e10d98c4b2133c4423c91c91df646acc83d73100e23bfac82c24d0575068e9b1818100de068c78485bb08ee0fdc37782018402086c0df8efa834704540a681a31c92288c100536381820a1477f81c724014c9e02e88db018e) (q (ReplayFast.packedGroup 6 0x3440dc82e5241e1d8c3cf927706920aa48e9875322da549a0aac0d101d23bdc0c883c702aa03bc29685d51dfa0b940dc9257244d175607780e91dee0644110814d0baa52cc401802f1fe23c542ec85dd8b72190a2ecc02f040917560178ff11e2a11e42398f111e1651c433b9184878f1ce439680e91dee0d46068885681d303bc0688e4901ca039c0748ef900de17642f283511e2a0a7c14c8f051dfe0c041e38f0909fe3c444008f0b278211c48f943c78bb20d4478a829d1dfa0a6477f81b900360a4c780821101ca3be414f8f050602039c19185e501a200bc58b83c702aa1cf43b3931704490f1e2ec83511e2a0a7477e82931e02084414c8eff0bba06e407781f90bca039477c806f0a5a1754380871908de11a41e38f0b1e1a64248a391aa8bab17641a88f15053e039414c8ef91e0a3bfc180829d0ba917762ec83511e2a0a7477e80e51df20a7c78282991dfe0c040dc80ef29750d461a880e51df2179403780ef0bba1c621a8c0e51df217641a88f0105223c141468eff06020a3c2eacefd037203bc9af435181d2039c0178e490e7e3bf41a88f090bb608121a8c73f1dfa00bc07380e90baa039477c80e701d203bc017835104091756724821d1e2608142ea98108e7f084439f8f1108f217940728ef900de03bc912922324aa4754aaf8f090b82557415e555f8bca039477c806f01de176406280e901ce00c4724871707ce174c9d4cf1325af101c78747178e2e4abcc8c85b9007e3c4c9ce8f068e7f17742f285d901ca3be403780ef24aa1df48ea873f0f9745d4782473f852e3bfc0dc82bd0e7d179607298ac8bb3176478a85dd01ca3be40c1806f01de1f2c2668efd0e421f649d48f090bb23c5407380310bca16e42de83e51e2646141f3840f1e2245f478645e5899a3bf407793a91e12179478592d701d2039c72488bd1dfe1884c5453a98bb23c5496b84cd1dfa039477c806f01de170423b818327da557a2f2c5d91e2a11cc09085e51e0a039477c806f01ce03bc06893a91e1246141ad8f1105fe063c8f993c0a753176478a84cd1dfa17049d445d98f96193c724812101ca039c07485e51e0a58cc78585b90bb24ea478456338c3e40fa9d4d2d7099a3bf40728ef901de11bc0c198af2d854b5e014802302421f2c06385e51e0a133477e82111e023c0c1b39752a2c34ea478147cbb16a119405985e51e0a133477e80e51df201bc0779255244a1c848ea92230f96458478a92d7090611ec7848f0d0b8258cc00982bd04223c04c6782beac671194c6683caa5af039477c806f01de11942668efd0e421f2c8b08f0b1e2a119403780ef0e421f2c912923724aa200c96b85351e22122478485c10c854b5e232803100361094211838106fe10e47848f0707760f9c2068f13231b61b410a8068a2c31194245848d090e3c2478891611e1517960728ef900de03bc0c685e5231a1194245848d090e1c847848f111e161f2c8b0c53522c146362f280e51df2133477e80e901ce39248c685b90b8e3c4c10a963325ae3bfab19c0ef03720c047ea94bb8e9e4d7e90a822aa5af1874b19518d8c9e1792400c61b31511cfe27f8f088bcb3c540728ef9031a133477e806f01de17942ee92f1244a2004911873f1e1262bc997473f81ca3be40c68031004600a409084ff1e223c3c36a8565278e14b429a8f0d1e164e9c24f91508bcb1a6c07480e71c92603a2eec0e701ca11e423b8f11230a3c222edc5dd0bca19ea1a8ce4906a23c5423b85b900de1a6c33d85cb1e260fdcc5a86ee81df03bc13b84cd805e48021a8c5db2fa503be77e82811dfe0a1c7828351062e00c4014802300365b641448f15005e392430e873f1e221334af5850101dd1cfe77e82811dfe0a2478a861f1e160a1c7828351062e3be417f802325ae3c3405380a301a215fc29a93c126be1cfa1a8cefd04f63c04090802904ee52ec1438f050046031c1408eff005e463415a8350a9773bf41438f0504ee04841ad82891e2a121c785848b1e120e042468f1105023bfc1438f05014e034417f83171df214d49e0873f0f96109296bc2891e2a048424092d6a71f0f9c2bd846b271d4e46a1c84030af611acc918f0127223c4c2068f072fe23f6437f87090ff61f642b092c50a5a10e48a85391a72260a40348efb042a52ec77e539188d64e42c91c483080615ec23599231e0e4e74789939130553f660c9818f032a3bdc77c8f05324604ac7ec5923807e62862bd846b312562662bd846b101a1f4c96298a10872454429680a8839739245118f1103963c3c2bd8f15038e3bfc142807108da00ccc9183e512fe0f9c7838fb128e213248dd85031dee521c0c991cf2fe13ec623684911e163ec4c50837f3131648e241862aa2ab06248aa59038b7a0a2410a81f90eae1f643d19902b24311b423b84731e1a3c24785807b10b1479e8f38062b23f11b41459224b23b3bfc03886ff101a3c0cc8bcf050322488477b59118ace46fac86c6ff0f6a0f9c20784111e123c1c787837d321a0a4c78a84770b820f2ac86d3a91e0a1c143a393a106ba04fc0c381aab14f0a34c53590984220192c80c7d722f963f624b843930aa4542c50c4911e163ec42338496b0ab14b42b052478526491aadfc37d08ee0fac2dc83cb0f7e1c2484cc03f0fa304fc031471b831211dc14280710fa21c6c2e092da8e37) (ReplayFast.packedGroup 6 0x181c2588f03019a4e8437986390575181e2e88efd07ce10447878f07007e3c0cc8687d08bcb12048a941558ebe18ec090829b02aa3bfc2f28f090bae54fc77d945d1e02080c01581cb10b23c320aac47304121ed42dc85d702aa3c222f2c29b07021ed43af84730bca517477d941b2961179623983810f6a3c04a0d93be8bb746fc77c45d587ee516a266c12100b6258c77f87070efa1bfc3e188db018e4b1c14e829b1e023c54782821d08e64facbfa833f306d0d460c494a48697102c783803f081e3c4c46d83e70242216478080650dfe1c1c3e1877d0c0e1f2a100c57d02470d7c0d7411f88ea3c24207834a81df029c7888133022a3c3c0a1857d13c503a60669246814f04cc07780e91e021d4c053805b1dfa3c0c05e80ad1c920b944788efb057609849c940ef81da0484077829325d903b6014802b003200b403d88db1e163c4c2378f090b9e103caa240e981d204cc05280290242016c02e8efd1e125604108846f03c23c1478580691f6a1c141ae80ed06b61d1ca348ef905fe62ec2bb811e81df3c040778efd02463c141af80e90266029c9b194851e263bec2e8929704126352091c0ef1dfa03a4724812304023f6c785846f1e12178c51182028403048407494691df24e7c08f4123822a119409084a126ca178c2f08f0908de3c2c827850a81df03a409980a5014e00a409095811e063c147da835b06ba0da417f80ef28d23be408f857731764d943a385b93049047e05290f90a5a3eac42b40ef8052392418a80ed1e1611bc78484f709fa19ec30a950c81db5f4437440e9853a0a7c0778efc805304840148023006203a477b811f1e12080477c80ed08ca11dc23a846f08d23c547888f0b1e1a150421b8fdb09420a74149829f1dfa3c04077d5811e0903b60768f1523c203a477b80ef01a2061439e40ed81da3c441a882011df2047c78480e91dee008c0918f0125fa63b2091c11f1e12048c77e85c101d23bdc0778211030a0f1a1a8c1231dfa047c78480e91dee03bc1a884cd1e2a1704c798f0505220a5c7808eff042263c47ea8f0d0eae1efca54928f1e16451c78344cd82463bf40748ef701de034414f82991e0a3bfc0c882e50f710d460918efd01da3c441008ef901d23bdc07780d10a823c2c03983511e2a0a7c7828191257d0d461008ef901da3c442a08f0b0a5a048c77e811f1e121704a564123899a0a5477f807101de03a477b829b1e0a0644912872d06a103b60918efd01d2047c2ac82011df203b401795750409048e0748ef70baa0b940918f048bab047c784873f1e2a17040748ef7032603bc068922b2421048e2ed8f01023e3c2439f8f150b82048c09085e51e05048e0748ef701a20a341488eff1e0a0b942ea81228ea74584782473fa3c203a477b819301de034439e45db81d23bdc0c980ef01a2176c78a91e10e7b4da48f245db81d23bdc0c9811f1e1203bc2ecc5c104220f1e9f696c107a10806074814d2fb2047c84b415587020f4208fc0e91dee06140748ef7023e055477e8f0305ca3c141e382010b7203bc09085d90bb63c042f2c36706b1176e0748ef7040216e407780d1042204cc99097ec8bb30a4414b8f011dfe084445e4155878e080408f80e91dee00bc2eb92672e6248047898f011dfe0a6c10e8f0503220554a5983350efa5ce21e3c0e90bb2521c1e345d988ca080408f80e91dee00a401781210bb202c42ed8f13043a085478092c71df9176e2eb85cf1dfa3c54172821108da3c1478091611e19176609092011dfa08541088f131e02173cc908f14878f0f1c05282010b7203a477b80ef01a201a408e916d2fda3bf42eb93a8878f02940748ef701a248fa1a4cf0528e63bfa100c0e91dee0344018820107ca0d247869487078e029408e91df0bb50f1e0748ef7030a0f1a1a4c0e91dee0614018820101d2521c1f283e71dee034408e83c722da11b43828f1506925fc40348efd1e0e0854b768f12878f00c410083e507ce03a477b80ef01a20f1c08e91e522da000445a43c781d2521a100c0e91dee03bc06884650912120c7888f0b032601cca4391e4823f03a477b80ef01a2047c232848909063c44785819300e6484208fc3c71e0200c410083e50b7203a40778f0f290e047c8b68705304a3bf42eb8f13080e60aa1e3c5d91e1a00c410083e5004600a409083c7019a216492392d331dd1766018820107ca16e407480ef1e1e179408f948708063c04398916d0bb247543828efd00c600140fe45e59e1e03a4077811f0e6245b4a4391d508061c1439e85e51df9080607483e7023e45b438282011dfa176478085db1e1a521c39ed7f130563c1c4bf8f128bb7103c20594871e26486c7834349805e11b41a445d9805e04841e3828f0bb1080608f916d0e0a1cc48ea83e701d203bc2ed82151e26103c206948704023c322edc5db00c9179610899090bb700140fb411f81d23bdc0689487023d0f1e0748ef701de03441e38291051a3c1477f81910f71175639790d8878f03a477b80ef01a200c401481211c9221647868133030a046c909916d00de00043828ef900c603ac07683e7080a174c789415582aa3c041e385d51df91766c9094791e29175614784cc878f03a477b82e50372064407780d1241e1d8c11543499fe23c520aac1551df203b40758e4906923bf42ed85d8869303a477b819101de))) (q (ReplayFast.packedGroup 6 0x1c6c21c84770686113c22a8f0b1e0e0fb421092d507951c6e1c0837d1e16123c78346f588223c1c1be84111e0e00fc78783e70dd711dc1e585e58f7e1c243e843d189624c3425a428d904a09bc78982bd02ce3c241e88f0b091e3c1c1f68f0904de3c4c0b382bd07a23c2c2478f0706fa047c78a847705de0f2c9119161057e3c1414685e4891f1044c8a43d19e1209bc15e811f1e2a11dc1778381315e0f2c3db9215057e0ae4146823d1dfe06e49fa42bd82ce3c2417781211e1a0f44785848f1dfe01e496992c71dfa1bac02c8ef7030a1bd414382bc891f3c241778f0d07a23c2c38d88591dfa0a0424786f5129f62d477b485982ce048402d828f29d91c6e1e88f0b1e123c3438d8825a4d63bf238dc2ef256e1edc90a81b905021bd49738f031e2a645c9fa829125210f467848f0d08d20fcc0b382ef07a21bac77f82bf1e060a4478299173162636a375c1212ad24b4a1e8c167024201ec9638efd1e120bbc1e88f150526031c02c8ef73236123e2348f0306ce3c14c8b82e531b61d4486c43d188d20fcc177802902420a24412820d1df63c0c1b38f05030e277477f991d31b6488c1e5800731c6018a15ed8cf1e090986b9891c904e5059e06282bd057611940628029024208f41e886d1057e094c1308eff1df601c40db820d1dfa3c0c1b3817f1e0a061c141925524ce1d9cc69822502cd0f4606282bf0687392424742bd85de3c2472483d11e1a0af49c192e7090e3c2c95b87bf0e120f8c01e8efb04c2123a15ec4651e120bbc1e88f0d07e61bacacf80c51c923c5415e8efd06863c2c2428f110e363bfca9d82bf091f1bcc781434388ca3c2417783d11e1a0fccacf86eb1e2a0af477e826f1e26107c1a1848e87a309bc1778465018a3c4c08f847b1e2a0aec785823d27420f4477e88591df6629c4228efe87a30e041e887b7242a499cb9894a290b30e0411e954b036a253c3a783e7242a184c9fa962704a63bfa1f1c3f300c90bbe1378f1307c64b9c78a82ef1dfa170478485b90c1e0f9c1778efd04de3c4c1f192e71e2a0a24090805d081e10347868f0710b24b4c5118eff1e2201c47ec4a2382420174969803f1e1a3c3c2368a2300f6031c27f8291290e64740314a239e1a16147d848598912120c7888f0b00e63f621f1c2ef1dfa16e41378f1307c64e0c15d8f15018a09dc148828d0b823c249ce8f07007e183c1378f1307ce103c7868f0f08da64743e843e385de3bf41378f1302420acc1f18f0d10b2288c784805d081a3c1c01f8fdd1dfe01c414081b91fb23c4424480c700ee01ec77c8f0b09fe119c1bf8f6b1ded3f662068f071e1e0f9c7ec98989fbb017409083d925a5288e42c83e704de0bbc77e82b307c63c3411e85c108d247ec78a8a231dfe187c1268f0b1df608347d5c03d162f622c0324a239e2201c414081b9319e3c140ca923c90b309bc2dc860f1e250f8e2dc8f130242047c78a85c11e1211f442c840f005a0f92177c5b9277d09be17785b925b60bbc46d81210b7a16fc78a8f09052609ba177cf0305de0f8c05e928887c7016c77e821500b23c14143875285df0bbc10a821b31f23bf2177ca231e2a04841778efd1f564b4c77f8fd523f21bfc96b991285df2c5c46d8121258e0f8c78491c905de3bea58bcb1725b50bbe1fb803d08ca0bba58bca231e2a04841448fab25a63bfc7ea91f90dfe3f747848477162d3f76c5999129f570a2446d8121018a119458b8f0910b212242418f0d1e223c2c20298b93206063c0ca81b91df23c1477f8317292a06d477d4b1787ee441a511c8db02420a4c063812111b603a478684871e16122c78492b70f7e1c24202918d1dfa63ec01e98f887f700d41c1838b1e0e3c2c1fd94fc93c73c0477d89dd851a64124cbc2bb047a4fd20b3c1671df1258e23483e9266123167848efd04f61194c4a98d91e2922d6095812890e33c542438f0b091a3c44c66838100e611940e38eff04f206248fb48019e02080c0df81c71df63bfc10c922e8397072cc8747cb9c92288c10247c387fe3c3a3dcd3b91e211e7e37f875f0f3e3c1405894b11df61c1c3be820922163bfa3cfc0b129623bec0908203041206cc95a8efe8eab00f43e8441d842200a4090923731c601a208ccf07007e100c2488211255a3c2c08c841d2871046638487070efa084413d8121090650e49ce8f07271e3c4427f8ef70ea63c14158835d06b200fc37f91f90e02100c108827b052e0a7c77f8f1500e2474c236880d307a0464ade47539dee06443aa473f9e1e09fc1fa927113ba3bf239ec3f507fe3c24783847d2739048e01e827f2ab6019477e86ff00b61d7c09145e59dfe061cc6d4123824209fca2e955b1dfe258c77e411f8ea63c3c78985cf1e1216e409185e51e02120439f8efd042209ec09f873d00d2265c383811f0efa0ac4788835d06be3ed4782475382461204985473f81623f72091c4811e2604843a98f0f1e261794780873f04f61204090813f0e7a01a438287070e8e1df409184111e0e00fc3cf91751e0a1f0c06387b900ee62b23e1c059028621c23dcc4810242031cc5f80ed24091e7e14f87ca8247120409084b5118e23142bb80c7053e3c140c381228e7f1204090873f04223bf23a9cefd0e7f0a742e895128e7b0ffc1fa8f071e12173c9ce460787065bb22f2cf130902392406682930bca) (q (ReplayFast.packedGroup 6 0x3c548a484731e0e3c2c01f943900c2103c37f8f1323f216f47ea426f84de3c4402481231dfa09ec10882010ea63c140f28f0900ba11b42338f151e1601ec8af42ef82420794784805d01da3c542398f0b242e119402481231dfa09ec10882010ea63c14a3998ee81db09bc788804902463bf413d821104021d4c78281e51e120174076915e84df01240918efd04f6084410087531e0a0794784805d024211ac23c84711e1a3c54785829f242d08060148121025202940f28f090092048c77e812b09fe3c3c788846b08f23c3478a811f01da101c98d841d1e0a1d1410041e583ca029413741e582463bf40f28f0d052a012413d8211315e441a15ec029024204ac08b98e0855b11ec24742958b820ab2137c26f00b20af423782951e150af60f28f0d0092048c77e827b04220f1c2ec82ad8b7e047c78a429583ca3c340909217315e0794786804902463bf413d82112ab63c5408f82990b7e3bfc7ea875723f21efc37f83cd000e6422137c04902463bf413d826f1e2a11dc2ec426f83ca3c3402481231dfa09ec108811f0b7e0fdc8e38f0b0c3e3bfc7ea91f90dfe521c03441e5878601240918efd04f60844090923b118a0fcc2348f15220e16e40f28eff00f20a6406380591dee09bc43692ca84df064414a8f0483cb048c77e8049042209ec23483f3220e16e491d8f15078623140dc81e51e0a0a7c13782951dee4e6403b807b1df23c2c1c0841d0ec61f1c115814f08490a560c993651e2109be0918efd00e211a41f9804904f6084496541e582463bf4038846907e6012413d8211259605560c8894e824701240aa8277053a0a5478a8eff02463c3423681e51e120fcc0b38efb319617740248155052a3bfc0918f0d03ca3c241f9816724e23bea0f2c1e504de0a362eb860e84df079402481231e1a3c4c10e840516f907960aa829d1e2a01240918f0d08da0a5477f807105363c1413b80b700b60f9c0b38efb037e0a340f28f09057a3c4c1378f1107ba1f2a137c029032a4aac40680370fa60fea0f2c1e50b7249c20f2c26f03c90a36024815504ee0a5477f81231e1a01c410e8f13057a3c2414682ac857b175c7ec87cb1e210ab609183c30829048e0aa82951dfe0a7478a804902460f9c0b38efb055a0874789840f08223c247878f072b7e1cfa156c2951dfe0a6c78282ad057a1dd48ba42bd80e26372156c29d1e2a0a6c78284771e12103c2058f131e0e4f64c01870682cf00f410b80650e0e1df4156412382aa0a5477f804902463c4c10e8167245e3bea0b3c04902463c4c10e805b005206fc0b38fc31e0e10045be4167837e01240aa8295053a09dc06280b700b600a478584cd27b23c1c02a8035071218aa091c155052a0a740918f090bae4e9ca1c838d0c55048e0aa829d1e2a059c0628049051a07fc77d98af02450a3610b8efb03ff06fca3241679e0e0fb40b38155052a3bfc02482a324e22c6c77d416782aa0a7478a8477052a031402485b90b9607fc1468f0b091e3c1c01f837d07da059c9ee428d883e18aa0b3c2171df6519478395bf1e1d055602d80490242059c78692171e160af4784828d02a90af60b38f0d00b6048423e80c7005a236c78985d7081e4e9a0aac1671e1a016c024812102aa3c4423f80c711b6047c78a82bd07ce048c77d955729610af6c5788c682ab62bc237807302ce3c3402d8049057a3c4c08f8f1504fe055437792af0b7200f4a588efa82ab00a4090819503263c1477b815502521bfc0958068857b012409088db018e120478a85bb04fe471c0e5c3431e05059e02d8049054604840b38f1311b6031c4008f13080a012410e81cb1e120f6c5be41cb8b72101402483f11e2a12342438f111e164adc911990082cf01240b38f09039616e42e88f1504fe09bc0f2828d842e63120f2c3e3006e001c01e884f1df61ef40df877d253a0792137c6ff0f6a63220e5c1671e120124151812129623bec01e821707c61c1c3be98d7040621c4a8941678bae072c2eb81210916544a024cf0104de3c4c0b380491dfa175c9df404980923c34780816700ba04841e8828d08da119c78a8f0b052601ec063428d87a23c040b3805d02420a3478a829325ce22cc063428d9e020bbc1468eff0502113c03892250ea2436492a87670e421e8c0dc82bd0522192411583411e09113e7818f0126f2645a1e8c28d1dfe06e41408f031e02059c06284650912122c7888f15057a0d0e91081931ded0af603892550ece265a146c28d041a278a146cf0102ce017417781211e060af4969828d08ca1224241848b1df63c447858f15036a01ccaa5828923aa0f440f542bd9e0601247868f0102ce0174177826f1e26048477f807105023f543a891d506860af406384650912495478883d1a44254bc77b42bd80f60af446a43439dfe01c414982911e2a3c14c8b991e857b17242e7862a851b277478040499e0204841378f1302ce11f415e8efd051a01749698eff0372103c25a811f1e2a46b417782b9009208f41a1874f242a4fd21a1c2b931d23bec12e8f032c260bd215ec28f0bae544a146c26f1e26059c23e840f1c920f4408f8f15024201749698eff050a46b421c82ef03720aec14883431e0a113c22a8f0b1e0e11cc1bf84210f8e1f243a887671006436411583410c91059e177826f1e263c240b382bd023e3c5414686f50962) (ReplayFast.packedGroup 6 0x46c77e82e52b0a08544788f1300923bea08dc0ed1e023c148e48efb007a00140098ef70266033478681912e623bfcc6d923723cd03b607682170422046c77d81bf1df903b60098ef71e0a064407692250ea21cb40a78efd05ca048c0079526829f053c0aac03d1df606fc00280b12401053e0098ef71e0a064407680290242638c9024119807e0462076cf0500263bdc00280b100e200040058eff01da3bec0e0811b02321bfc8fc8123290a3bf2091c2e503ed046e00280b10422642a08cc0290242638c03040ed80263bdc7828217320e3bf417288c080930124406922524261bfc3a88003001e5fc403181fd1e0e0fcc2dc939d1e11012600280cd1e1a004c77b807100123bfc08d901b22da3c1c38297f0802761b400980491dfa4efc34d80ec8093001400981191e1213fc7888189019a3c342358f0f0b0a100c8528049024605541ee8b7919a225e40a74155973e33fc4df814f83de2032091c0050026033478681191e123c3c2c284ff214a3c4402485b927223c2c1a881f103ea2d3208cc0490f6a001400980cd1e1a00a41f98469265e257478a8f0b0c3e3bfc14092cf031248843dc40ed80921ed40028013019a3c340588e49277e16e4a9a84fb1e12639c95840499e1e001400980491dfa1bfc0668f0d08061d54c7c40498fce1bfc0028013019a3c340248215041a3c4c77d8f031e1e100c09f85850fa25fc429280371e0e134c80d8eff26460a04784846924424b3a024c0050026033408c8f0c80273c3c78080491dfa09ec10880ed0806101c7868f1300261cf43a3813f0b725fb2076cf0100923bf420e87450027004c78484ff1e223c3c7808005027e06242be81af06ba0d7cba98f0480273c040248efd04f6084407686ff0f6a47e4c578123052a07e400983cc8247033c00240ed9e02012477e821100520484094812b315e01a2024c029024204a400280b11c92012478484fb0a0654d2024c12b1e02001405880490dfe6034c62404982563c0400280b10f6a62bca42895d1df63c2c10b980d0f3e16e41e784771e2a4f6cc8d400583ca3c240a780050912072c7884005800a3c340f28f0900ba01240918efd042204840aa8f0528e63bfc07685b91faa47e437f81199e1e61b49a240ed82aa3c140a780051e1a03b40f28f0900ba01240918efd042204840f58ef70316064c77c8f1100ee457c78794871e2a100c99380691e264e7408c41eb800a3c3407681e51e12048c77e804909fe3c3c78884030af610743eb849c82ab05540a7c0051e1a03b40f28f0900ba01240918efd04f60844014812103f63bfc03c81eb1e0e00fc1fe814f255e1bfc3838073001647e43fd877d1e1607dc2419473018e3c1414c82e51e2a3bdcbfa81290676158a0f5c1fb1dfe01e40028f0d01da0794784805d0092048c77e827b02420e0c0f5922500e63c2c2419473018e3c1414c8f151056079478480731e16120c0918efd273a26fc2de8f1283d707ec77f8079000a3c340f28f0900ba012409081eb04020f94a3980c71e0a0a6441542018092048c77e827b03ca3c242418f0b0422122478894a50eea0ac41ae80c5024208041ac8f04840301240918efd04f603b40f28f0909063c2c0398721100a122478880051e1a122c78a86d5278e3c3a0fdc0051e1a03b40f28f090092048c77e827b0422048403881b9117a52cc91285b90ece200c91b814f1e0e0e0c0f5954307ca3c5406291d1045619141ae833726723c120f5c04902463bf41f3841c829f00fc1fe8064800b03b40f28f0900ba01240918efd04f60844090847d000a047c46d80c705323bfc038814f244a22f491b85b927b24524783414f800a0794784805d08fa048408f88db018e0a7c150400583ca3c2423e805d0092048c77e82110242001415094731dfe053c2dc91491e0e00fc0f587c7246e1d4403082bd23a507ae13781e51e1211f40a785b907ca0dec1008f0b01da4b74210414f84023c2c0f28f0908fa048402e826f000a0a84a398eff02463bf40dc80ed009209ec10880291faa1d3c90a87c504560bfc2588439084614b40a785da800b0804785807303ca3c2423e80ed00ba01240918efd04f6084409081eb117a00141a441eb8092048c77e827b04023c2c03980ed1e2a0794784847d04221c5c1778f130b721cf4787400581da01240918efd04f60844014812103d607ec00282e5240a22d477b42ef84023c2c0398f1503ca3c2423e80ed0092048c77e827b042204842de93271e0a0a844e893eb03f60cec3ba97f485433c140c88195317909be1008f0b00e63c540f28f0908fa03b402481231dfa09ec108812107ce103c20e87171e261de441485bd264e5fd4323833f1e09080678a80ed03ca3c2402481231dfa09ec10882011e0a09bca1c83e7081e3c4c3a991dd09fe0654788426f83ca3c242dc83dd024604840f28f0900ba485c02482a31e2a08041508f05071601ec23e80ed1dfa09ec0148e4922e263cc77b84fb296a00d401b82011e0a079478480ed0092048c77e827b31e63bdc27f8f110daa0654108826f11ba4812137c029024222d2100c1e51e1211f4076805d0092048c77e8211024251cc9938eff1e26103ca1c85b9091e3f5478391f9007e1bfc3e1990881db0794784805d0092048c77e827b0422048423282010ea6521c78294731dfe09bc78680ed05de)))) (q (q (ReplayFast.packedGroup 6 0x231e0ed8858918b1aec166883691831324a0c481f903e170a16dc7dd0d065d9441b420185b65edc06a8200917b44ac2be963a916b15e4aed4201a6ba5edc100945c90e311a424c47b3808a0e943d9808090b31a0c41a86c5102a1e2442c486d8c62077c408878110b332342d8484f8b26194ca728624905707ac33a956490530cdca5785792bb1209616386b709e203c42c0916490071484a0747e1866e15e42c095d88f93264c43187810f2e1f2492847db8d260cec16286830d6e209c36286db22ca1e343ce855b284a1f26a9197b68f8f234ca0746df8aa6596a338c6df0d9a19c414f81a10f8e01dc24687c90fc212845e647c98dbe1b3433887c91f6a0cb40bf829f03421f1c24687db0fc33f6c92193728fb7199c36386870d9a19ac06f81a1053e12342b391bf062e4dcca9584372c3a2f3428580cd02820de236fc6710f920a7c0d087c71f6a0cb40bf814d0666123431d855906b6490c0b0831521f21b949b287530d3618d49e2867b1c3612e48278591019a12ac0fc86e501e2200c3f086df0be620bc3ed8da10bfe383a3edc7610fb637342a785ff1b511f6e27487db223e1fbcad885391c451f866f28db51c0a38742ab83992ee11b7e36f8761ae4a36841cd8dca8dbf03c436f8c1120d6322a36fd5c901e21b7c6028d991bda1dac3b08a330a32406236fc55709d21f843ed8815223e0f4432986de900738946df8def1c7e38446e7853907364662400c5552d5519c614f81a10f8e19c4922816106b519c66db829f03421f1c7da86e50ce2200431b88030c5a17cc199863b13860d5447b891d30b226ea401c0ad065a1234a2095770dc24d946fb863509621642400d365053e123402e805b0d3660c23f3c46929111f2e0c281ac8f93068414f915f00ee1f1ea648358827704ec9a947c382764cfa3dec13912f51ee607a8ac28f3f0b1c7f947838ba255823abc5f50d1a48c23aac7550eae2e123bac07d0482404a3b3c18521051d86028947b021a00bc06f95d302f51d5e5bb875507322dea3aacb7516ed1d4e372950c8e9f11d42be83c913ae149239fd1510e2e105239ec6cb0b1d1cee19a83411abd1c7e1af83010ec11c6e10b93bc8e2f11ec21b470387fe24bc91c87d08deb04ec9a991db267d1bbe06a87248c9305ec02581788c8f01cca774645837249ec11245e18e9619642d740e381c658422eec56d0b1a11f428645db8c6e589a2ecc0df02d1172e02580968b77076c30096988ac718cc3178c188a0718a413984872a71046e08d84eb0bfe2e8a275d7511c7913362b58cd6891f18d4ad7444f806608ec14c8fd6884b076c1bb82e28847144c9fc441d8b4207aa1fdc63704660c9c13943f790221e04a8785b087e31a0c8a243d187423d921e3c65922650e36197817886ef53642d9435189960f84285434b8d9661c21a4c051028d0d0e32894a6867f00c400f810a85df2bac07a8a8e85cb129423142bd9bae18bc70e42b1833646fa150c6e520f10a5631c84b084df1e0cb63422ba0e20b947f14227b07e20ec11382018e76054a0fec0d9267907ee19d8d7883f318dc119862883ef0da41ac41f1aa060eb40f7c0350b4208e40f5c4312711079670c96e51c01072e2308095819602520aac6392dd1053e27595788247037c4c24121940e287419d83411429047e1968374823736cc6dd8dbc8233193c243862881db01d419480ec81df032412894988137114404d40ed811e5f32024c42b005318d49eb401388a652e2002c0ed1dfa004c77b8029000a01248e48efb2ba263fa024c0ed1dfa00a40028f01019e09fc13c80491e2a3bfc784811f041263442f985e12aaa3c2a076cf03002600a41438f0504f63c041b380a782860bca024c02904f23bfc13f8f1504f644b477e40298052048c780821100923bf2014c0290246001406780a71e1603b478480131dee02c408d8efd02321bfc39491f9024212ac1a580ef1e290486a1c85b931be215a053c0131dee11cc23880a68233046c77e80131dee04cc0918005019e3c0401480ed1e12018408c80031e0e45242dc83773049046e00280b1318a004c77b813302463c0400280b10242603437f87070ebe1df40a78eff2216046c782414f8e0e1df40918f01005203b47848005225a3c54bfa917531d501260918f0100520124adb4123805203b478480a500263bdc00280b30162048406699211e1a3c54235812302663c4477e8f0331ca3c14ac282151e26173c8a9412381da3c24235846d1e223c542f187ca81db004c77b846908ee11d478680a79e2a029c7884049837e0014058820300923c0410e8f132a7e174438f8f08809300140588121019a64847868f1508d2178c7844029809203b477e802900263bdc00280b1040e472c77d821704363c0478980cd0bae3c34a448f088053004c77b813300263bdc0c28028823706dc95a4029809203b477e802902aa4812014c005005201c40378eff1df2071ca4e96cb28ad03b600994870236048c78080ed06ba1c0c08d8061039600040a740ed8092004c77b80ed030a053a0e5c013030a3bda0a7c1231e02004c81c8ef68247046c0248f0306ce03b40098ef7030a3f8208dc04900263bdc00282111e023c0c06683671e1a04cc0c280ed101a1bfc8f3800323c903b6038806f318501260098ef7000a02cc782819101da3c040668f0d0266) (q (ReplayFast.packedGroup 6 0x2af45668aef0d76154c28986df104e244ca53865510c62f5ca614ad9866a3412560c32f005208045408b11284603c4197832716022a4c55e8aa70d760b1c34791650b025382540ca8115812b5e55d8a910dba2a92560c32f04022c32540c32b065e2a045644abf95824dbc55f4a8195ae326456b86b709922a242a38559064e0cbc0148a7d2b520cdc431912b204e5a3c542936f150214744144ad7864e0cbc56b8ad90aaa154c3f08aaf155a4dbc555851d2d2e2a5256ccad709922a242a38559065e2b64ad482c7231a218c3c082df01e2137ca188ae495b30c9c6a34ad789920c9c5448547005215648958ac7866e3f52544c327065e00a40a68ad70ab2044c56c867d22ea2a24563917314fa58eca188d390a26351a563c02915b20cac193832f22ea053456b855902262a2456394af0a2650c45614a8986560c9c19791c715122acc56395a924e65f0a8e3d1c72862476a8e3c7e128624a028bac327065e2b5c08991751602154ca188aeea2eb0cbc1938abd065e0cac566832f22ea2a4a5ebc5ab17ad45d635d8029065e2b6433e885124660534216892a95b30cbc1008b11064e0cbc56b81130ab20534100832b00522b628b9c3370d6e214436d92330cae5eda56cd4310d6e571c576882710a2218c9198abb15960cdcbdf97b695af0cbc19393cb1537132428448539522214c5494a5f8af21f6a490ca5f0d1e467c420879715362af44908acc953720ecb4b8aa894bf2a5455391c7152d225619a830490a729f44148a7e8ae358b4655442d866e0cd45534201865e0c9c100869909925f142b3917284030c9c197842d00520cac1008c5706560c9c1978029085a08043658ad70d064a0455e8aa9113e2acc35b8851223e1e2c54a82c51fce5a3419d918914be15742af83f103e621aa100c6cb0d762b5c100968f15262a2444a8a8514fe0cdc340902710a2214c3c68863035248cc3f18a7b059a3f9c349960f222a0bac2ae857d050a036c2cb420195ae1aec3418a9b0d8a1eb44289233058e4594489852d0ae22b2419b820095372b6454d4ad78d3213249d29423105e46f48d8985b12f2120c1ee939c95372b5c5778ac315ca2a6c2aa87da885b1a64365842d0d5d409e34088270aa62a2256fd1db066e4a02216c327065e4744a92842d0d3213243678adf0ae655949e5902722e92b7e2648adea3a3549434c86cb263a474441751db9586154c56351d59c22154c71a51d18992559421893cb23a2142a8e9ce330a2a383a8e8c6d1273a103c22e51c7a7e25f0a8d5c693068257648cf855910824ffc3cb89029fab0cec65d49d5955e03d44ea4adfa35615123e4c125221d1b7619a82cd0f923f9a014cfd5065e0c9c1958b0f099200a46928d6b19960d04ab29419029a156441d9273106500a626480290ab22b7c2a240298052218c3cb86dd15bf10c456f5185858a595cbca957123120b7c738820b04f61cc690f87308dbb13242a5814d15725f0c8c240299fce338c65d8337234e1b7421886910c7600a468751c58c4219ea8d8c699237a610c28551ad8d1e3392141c2870506410a65bccb71af946ae26493ff2796141a4afc95f2b5146660e995b484035f0c93a81830401463619b95d8a30b20ec6214bd7ab522c1a5e4cbc917ad45d62e9850aa2e74f2c2844fd58c5e0cbc581472f860a0c0c994872f1fa945861a08832a25b03fc0838034a217060c0d64d5f8c5e357a3dec1830f791c0e01f8702a20f154cb3c50178a9e504270dc6871c3510b62169016a1ff1804c3050f980e2613224cc46d093143ae19695dea1d310ecc7b50d9819a2e7a852c4692389425e06693848b3b01d496442358b3a08d2841c03900c9166e34d859a939f11ec4e74973826225ca010c02d004141e60369800a0731304c20416d832e05b280dc0cb30f914ce35d85328a5f1adc2974ff381a6478a7f0c3292f9934468da8d109fbb0e2cb404fd98d0258fa7e7c6cb2f811dce3188772804300640104fc38aee5c627d8c54f2995021604295d48edf188c314848b0edd3dae19296dc9e2b102c9a64f1380a246c2788c10b021a014ca1e4f0f8482608a786c04f070a114c1dd4f0b88f66452784c05900ee065c8934f07833251ca1b2c36526f5306609a926e945b30641fa8a2c983330641ff840321d1306660c90ea9e0b0a6c1034f038aaa0e842899856902719f43a593f91026194c8b948098a3a200440388091022210cb0591728b0f161c29b8491083e1172780d5e50d493bfe4bc91bc9dfb05cc22f4efb8f1e0ba277cc6392a653bde42892330609392631c83192c6a5b6270cc55b288538069fc869f0cb254426e7c63b2b9137360838dbb876613ca6dbc6e5065a51241504db3875613ba47ac63930b914e625d88f50a7235d6078971c9abf155cb3b4cd78cfa5702668c5172ddd170e2ca85c298330ff487f4be18c12456a5e6d66b28892e8e0998fce973f120425a4b7b8d36142a5bcc189030e217a5bbcd750866031c5bac57319ad2c6e0eb81d91941288e33f86811b3d28763428699209e19ea50ac0e705b1281e31486230532193a4f1c0712479275e28580dd2ebd27460f69188937708e40e84997acca51124c2c1331f7d25ee2ca83d092f31304a1184ef00a60eec01883830a0a606c285494f8c6a54ca48ec4c9130523de34788f18cfa499246ac34117c1) (ReplayFast.packedGroup 6 0x250cbea8828956718dc2d082310c492ac609b9336955f0c9c1199294955b4574bb1498d80f22632100c0af018612d2089c11304022af2395c59503b61caa555c59f0b4244b2469c8d30d3d2aa6192831a954f4464890960e954b145c2898bf4953f1adcb464a9799462d8a544c69b0d321832540d66b167e297e0ec81db1789275607e81769357046c30590ce924319bc28448bd85de276a45ac3532db250fa43bc0b9086615242a5915f0cea18aa429d16f265120a601d813900c1209603882792449204e06684b48fcb1b242c847e180e201b47a047b98aae0e84b2483d08f37117c7d4845c8ef718c43178c048e7b076cad185f92d751cc624395368bef17dc2ca98328e5717e42d9471f846216840e846898d22156c8d346478d721aec62740298f3644d200ac029065e00545794645af664e8200ac32f002a2bf41978a8f06560cbc5648a6d065e0c9c55c8aa3066a0cbc581832f03b6493c3bf911f2fca2c3a2fdc68f213d13966588d2a885b32442898c82869717fc317881285971a342fe86a084cf17fc90e910684c7121c21b4135866a0b3499282df0efe1e243c0878b2466212c3d39477060a496c1b0827b0306036409a8731023909762b6858e849f1dfc2c7911f2e99005600a832f161d00563659767064e093c00a8577047a097419d8fe710c61e5c13182cd1076264c0c1813523da4ca2131cfe710ca1e3c4318781230a315a12ec32f1545096e698862f1a99095632693d6849f0cbc1958ac882d7076c3cf4151a2a20e3c28540158d9600542c8412580aa4c8a089c20125d500561938029065e05441a5816b002a044c1318f2304ba3fac021812b0aee0cac11e83531ff2061c9e1411382a20c9c014832f069605ac00a8ff50aee0cac1a98ff92f4e09f4095823d022608f494b82111fd63fbc12a9485053a6194938411384fa04ac0c3824e802b1b2c2c782cb002a3d640a88113002a0cbc092424f85561dec0d741258292052c092989c802b15dc0a8856f059610b40958327065608f40c184e5002a3c5c994872b0e5a45b490a87450e0a06bc12d8f4d049e09747a28f31036e4a641128f3b1ebe0a3c1ab425b864e0cac1af83531ebd00560a882cb0aee15bc2b6842d09ca050c089812b00520cbc193832b047a01d4484825b04ce098cc4e901b0196008c06880c704ee19142fd835300de3f4c86e90812066005486b464580de41dc81290a321363f1c00ac1b7002a4ca22fdc18306be06bc94b87451f761cb499444e5864e0cac0a08353000a3e9412d826704c63e747c78f9f042e1c7a216c12b065e0c9c19580f10076050c27f835322161d143a192370e6e018c98a82011ebe436c80d83ed21ad0806216820115990b2e0a8812b0aee08f40c184e482270544095832f064e0cac36786cb047a1304a11858f274a03fc80d811300b2610c280888f2f2644b478991bb2015044e9d286cb0b1e508c81c8577022508061a08a968227406c26086cf0d96052408982cb0982017427e91490706603c07f812b06a617ec89691bb296a080478b8f5f1e8a191479d42018402139601c93c2867b4ca4164c72d0e8a442a089c149022603fc26086cb1f6e061419e84fd22920e0c02e82c906a613942fdc02b05b1139607f812b0d9e44b478997de8593130436782c9200a236cb9d433d89820b2e8d882f48593130470d85c916f508060c6818b1fa505461978327065605445498a7d14fe0cdc1a982f3215d0546193832b06a60c9c014832f0e7a15b42ac86cb0d9e0cac2fd89db0aee054426084ef2072508c078810b01ba0804928877f0f12447c919884b281e0b245658699268e46c43f0978885930cdc7f397c31fbe3f4a100caa925e606960998fd282a315bc0b58559021a08045588aa91c562abc4ea8151034a12ec2728fa51efe405c27f87e5067a3eb43c4846f05be0b244d582cb0c8d08060868201066e04e47d24201958a2b0c3dc820082a32aa44ea8f751f4a3dfc19d81508bf72bdc55e82c70b1e15b42fd8aef098213bc81c942301e2042c16f80dd01c21e2442586890cf655f43f0882f1622446455347e18b924e72344c6890d32467c58847db8982452c27745fbabe20806ab395c480531b2cbe0832b064e0cbc100802909922a0434d87db0fc2214c35b8877117a24844128a95156e0cecb9e8dab116a2ab42fd936f155520964128828924313bc1ca8a8d1ea62a2a45ec87710a60cac193832f005208043ed87e114fe2aa454b86b7099246acb9e851d157d21de429832b064e0cbc014820115021f6c3f0869b153e2aca429c32f16020cac1978acd06560c9c197852d099200a41008a810d121f6c3f08853085a2af2429ca93157a2a9c35d82c72e7a2b8c9b78ad50a3a537c490952311511f86588852d199a1f8464d8d491afe340cbc186dd0ab24ffca11814d01e221da3f0ca91159614b456b8abb14be2a923edca810d361a24100832b064e0cbc0148ac11512214c3ed87e115be2b923edcaed15962aec3ed8aa48fc31adc3f085530a2636ba3f0caaf15861f8445e4ae58d6e33346638dae90a72a44429851315092b06193832f15662a041938201065e00a4344869b15122bfc54fcafb153e24a45334a8996022c4454486bb15792a2654986df15dd2a06100832b064e0cbc01484c91512151c2ac8a8115822c44ae38a931602))) (q (ReplayFast.packedGroup 6 0x369c2a784bb2b8a21fca538d1b01e20e5429e8cc09b6f25146db8fb291132224aed4f238d26209c36d878d10c6156417482eb0db207b408a863b1559366e0bc816d0289364e350925f0d1e336268dc8431082288c48a89af104e364c6cd80bb1b2133067918db48e77192c32680c689cb139439d8cc08ecf00f43b3473b89ca1cec68d4cb18c9654f424193d689cb139419a8cb119b1405e13891631581401633f89268eaf0b143ab4f2db0723c426cbc0b1276526be4d78f2d1b2d3ff60ac8fb69eab07843154f519ffa3d5421f843b1ea13d5685a84431ea93ff67ab90c5088242da7fcd1bf29913fd6a1b85908e273d6c01c87129fdf03c4a284feb872a41aa4dec32f1379320e981826c817f57b49fe810509ea16442c7804f08ae14fc05f4bf59dae231a3aec1d928ea0aa440c875d1905005e00b8bf4931b005c4c64aab802e2aaa789c0171e253f8600b912c9ed7005c7b54877802e21da45ac01711691dbe00b876e96ef005c5bb4f07802e3c1a6dbc0171b6d392600b8e4881c7005c0714fdf802e41a27ecc0172e7503b600b80ec9fab005c90b4fd3802e518a074c01701d13bae00b8eea9f9b005cc354429802e10a23fac0170fe93f1e00b97b49f8b005caf54fbd802e459a7ddc0172dcd3ede00b97e89f5b005c7f04fa9802e5ac27d3c0172f593e9600b93769b83005c6e044a1802e12827d0c0172a35127e00b849e9f3f005cb6c4f9d802e41ba7c9c0172c5d3e1600b92d29eff005ca394f75802e4fa27b8c01722bd3d9600b93749e9b005c97e40c7802e031a7a2c017224d00d600b80349e77005c88b4f3183c24fea796c62f1b313c8e3188bf69b27153c2ab8d929e434ed42a44f0386c2088415194fe9cf3530c32a96ac9b9f18e4b13487d8aae0e8443e86530caa205c7b24d7f9abe561a571c1db0b2a0b14b3495f293ab03d4b3249c981125f5a29ec32f01264f240be841f0a79270e2cc97e093830cb48ca49bd8c72024c13949b3a1fa43c429a8ffc935f18bc6da4995864e35fa0f7c3ad076a07ba4c3c2332d4a07e2449c0170652058444984352db907c600b81f1076a540a4bec619063d21d619488752ead24f649e83172ac925a624687a0927b18d421881eb0c4e16649b248d7a832534c33a88d6922b1adc6df48d7886207acc0a8548910b005c57190a1006907be00b83bb2aca05940f745df8cf6078600b85de829f18dc369405d82ba275202dc6b9227501661d684ee804f005c31b8aaf046607e43138677184603a2011c0cd258d005e46b81e112fa24f402d8885002e009c02e876b0046560c087814f2ab201646fb957b122a26bc07a81db1ede04dc7c7493dab1a016e4428017004e01743b580232b06043c09c805a910b0174013876b1109245e2ac95e680bb017446b48fb8c5e02ea457c6e5065a0de2445c0f529bd22262ac8fb291070be41b845398aa6156c29c48818c6e189202ec05d127916fe7c9820d1f0901762df884113860b2c4de805d139116fe2df82f90f0254540788917058a0b840ed89b28b7f3cb4798888480b7016c7b88f98804f16fc01382f290f7053444a45fb88d20f2219cc52d086d05de296815280bb017402c947f221e15646e740bf82f23a340bb4027804e5c2a05dc6b92fcd009eaac8026815b0b142fd4027915e02b42df82f5004e2654b0b80bf017626ca05fc6091e4102ee1518027127a016c05f85f3017502fe33f805b132a235c48b89bd130e5af49fe81db03e60b1434a85950c5e0e5425c8e7923ad02f619780bc804f02b449e85bf12d20164013887b0c12029c078891711ae26f416294d70d2a07cc3bf835f2c8d02f6049863904e9009e269805d0836053c25280268177401c46b40ad90f6017402c850d0ab2443c49e812b12d202fc05e80bb015a1a64abb82bf0a1615dc6fb867911020d643278dd9143a235c02e805b00b207cc7de9049208e4144825818508ee0ce40399342910325a4ab889c090fb18bc781487b85ea16fa43cc62f0b2a23ea2dfc8791e463cc42df8f2d111221f49b793a52afe21ec1ca8881110516fe79885bf01e2222a666c1890359222e66688848b7f3c8c79889c328fe156402e8059221e134c0a4805d00b6008c00b810f11163e847ca8dcf110617042df95c89e630164c134f2d80b2052243cc0590292609c43c4f23ae1602f442e860912d202ec1ac805b127a27244de88d70676511a790c05d00b61a5c9b04f17891e19d4a0c4dcf80ba016cac896070be6373a715c239064136ae02997029aff08cca0e831f0cee068492593fa9aab130c88e4d498cf60c64c0c48ff9f4e23fc8804d2b8cee19cc33c85ed2e1e3f12666c059028d331e31186290532606264dcd29092a34c232ecfd905be197433195f899231b0cab94c838bf2444a5fac6872f1213b47894bd7a46a0bb25b1c51317712c2e86890c308ea430c86594891f99274e58589d296232c44ba78db50c0a2e92588cdbd26ce2eba580c483209d2bfe11f8f2c8347005413a400daf3a00340d14afb80da01cc7904af798660aa46c64aef864e0c6a576c2a918612b961a08d2495c71344267803495bf144c5c94ad78c720b9256acd852e92362a566c46d0939204e9d080c510252b2e37097c0958b09545034ac383f2121c9fd4ac1809a079a55fc2a330092af62aa8a6695771adc35d8d54956f) (q (ReplayFast.packedGroup 6 0x1e044508b3aa5235cc413651f3842247ca845c21121154a3ead68fa702a92c6658c8b3103b22ed21c6c14d071939e63198557073239e2805d82720154a262aa88f6a5032b240d48afca4f71a7409a487d8a2621f2939c32b2ef920262ff8808878f19441e34acf87ce2b3a634c8bb18d1261e193898695f701bc57d526f898a5cda2c3c54d0b0d49ae18b96d28a07140c31245e18cfe1782416c6b710593bfe34c8efe9c930c3c72444238aa6108a932c29f30153bae23b9880927701d477547fd808a24ea0c7c18f0ff914be318852e96ef13245bb471b807a1c6a1e3c6bd078d1dd615187748ddf04f4377525b83124e6a0f8c8bb03e12b3e2028ace9a7718dc69d4fdd8512556a7ddc6832cd12fe6234936c8e4b04f439249138d76244a552caa517f1302e34c8fdc97e35b6c7dd4aa597e22a9428e8c0aa4af0f84bc2525580a60efa929c67b24fe13b41dc52479a02154c677523f8a2e148c51d51c780620f848e3523d99be155467e4d339a66153469a4ce799ce154cb9f523b9be637ea91ad7d101be5322917c69d107948ae5b086011a99489e6db91a905f114f61ca853c992f325c2a98c88a4431b24365826c8583097c160521f9c0a18045c9521d8f125b1a90dc4c90ace597290cc6e529d5485e264965c941b2ce42898b349417283428985211415484e680851319dd2ba668485f51a1d2b7656e8ae8950b2a142ab8a82a42334243008b52a41f2bac2a98afca40f5ccc64c51fb858a32ea8fbca53141e0cec50f51f384f6502a8f6c199249536ce2788db31fc1479e64a8513190d478e347868d1a0d478692796571971467e0b1919f0a9219e4bdc519f82c6152a695c66d1a5533de1ee91ab0cf2049cbdc850c99d333dc6754ae7a33e2b9a506ca0d0a3633a283bc555295d2fde5fb90771bb9477e70685131c6145e6b338c8899ff33fc2898cec948f45e452351dda352475a8edcc070aaa30928ebc69b07ba13044eb942298f35bf4642855718f14746a57948ca38f132cbaf51b19a0a144c67951ab8d360f7497b4abd957a298a8cfc55715b5463628994aea20f441c53250b5a16a09b24e3c69d138d4616428911f0afa3f9a8bac639309145ce3768faea2df148c28e8a4aa2cf3f84a114af195e2154456d46f98d1e467c37c8e79a29639e28afc5911b465f428aec77f0f1646228a5c65b09c544ee88c884b0f5a2a9c23c974b03124702896c68f058a03d428d94e0a24f535c0969794a243148c28b8a3893a30b140ef96592e2a5c5c4d3877f0c76156408a878b13a22ab267bc54f19ed445e3c096c68bd33f7c2f44fc39f865a242a78c16a1fb082487e50a3809a01440bf4dfd8dca44f26efd0a31bbe155c6fe5113ab1e5c9c6ff51078aae298a880d10115bf2b7c5d051018bfa38bc2898e0aa1fb080c147826ca1e30a3c9d750dd9742154c5c950c381620314259436386c64d22824d0491725025e0588096a16b59441384add8aae2b72851c5530aaa3722634d43118d250f2523ca470a2628e2850c3ab1b81426e31788b8a0df006c04c5069a0d241ba840c32d2d9941de2ab8dfaa0df2ea42fe8e3aa0d317d43008baca0a3192404c94c896eb13245ba504b839e189a824c5530aae2e0a59bd6a7166d411e027817ea04f610401a4fd9802a09ca1dac3b509e213bc1d68fe0876b131479d8fe1076a13d2791c26d158209c269fc54f0aa634fa4fec51b0a2e27f225bc68b0a9a156c25b4db9a0720eec9d24da78342031a6c9d4011735334e7a2859098e71aeca744c6d8b22163c2b58f4498d30eac7f04c65a49e515493a4c398ad210cc2a24bf78aaa154c6e34bf3864e5fda4e3cb11138d2d162658fd89447156ca948bf2938f33546c988410f0236d463782c505ba076c5be49af85f2433a462c12d2da12286b4e942291171e2ca3b48458a9e12ec4509250907b0be46db45078a1a141c1f094388b530cbc2d1c09302f50c1628d888a826b04d46de43038682447c91988330ab20c0c18245718ab6566a181c14d210d04d65688b11026a19f4181832d1a5215c45a28dbf0682364caed88430ab231bc90396012d8a05340788bf7210e05f40498da9135e02ec6cc4571865a36e46698c6d0682481c6ba9600860713946da8d93108220fc3c087970f1634a466a868f059a0c1418182eb05d20534140857112b6576c23c8c6f24a648622b8c68f18e6427cc4380f1071a2fea299c6e5023d04d66de8ad11b4234a46df8db518720d0429985a30ae252442d495ff1f9e5f142b393bb029a3ecc2c6883d1ab662240bf81df01e204d22d4c60106820b34345919f29c252f4420883f01ea1e5c3c5872f28ed168e6df82cd1446168c2d489af284257fa2d4c68b19ae155c26f909f18e2508463245a386821a2ca858d7f10be210441f85590f2e1e2c41d983f029a08842a384b9118a16542d190ff2cc22114a3b45a390563192299cd291b7e30e41a082cd1b6a288c48a85330be6046c2b88da90976153c79185a30b52271a299cd291b7e30e41a082cd0d1614cc6348cd7135e3304197809318de586c9034c698a9e137c84f8c68987336d46948b459b7e30e487f8b449b3f159c7d94d1b8aae335a299ccd50d1e1a7c68d8d290a660d046df45339b420b343478a231b7e514c6d4869f10821f7443f854f0a66169466b4d1b90821fc43ee89151b3e) (ReplayFast.packedGroup 6 0x4fe6824948927f122e645c8b32940346a4b6f8a00a9cb1b941968378a9bf155466b4d1b99de338c68d8d16a9ab2e842aa8b86a9972dd4875832f26c62ddc7db822d04d9530e608887f183552ee28991b2a9731a7491354b3add6322aa54c6e730b946ce34791b32d8d529645696c6a12340bc10b9090a13f427cae782c71975528e35088410f022a6447852ad991657146494dc7a55a322a271c65b09c6371a790c431091e07e4503848d01863c82426c84d112d527669d804f07f54b1e0cd80c6a53b075c2254a999532535c541479b8862123c503938f09021e6a8a5d14b104d35de6bb84e4a47f4a7491f851b1b4144ae7d986650ade368cbdd4f978a2e21fa5e5c62f0c622f2a65fc6bb0be60d048e1863b283660b25c8d25f107e1a2c35b8ab50ef623c2578caf10d7623c4329868f26ee07645ea4af1997e2f8c34781d9258d1cbe35b867d0d8a1e7437d94af0d160d0489591c30ab21cba55acaf1156a2b9c1818aa08e5f18ec2f982cd05d20bac0f685bd022a1cbc556851b17212c9634586b724be23c44208b2529d218bc58e4f879f2e08347c34b25964a18cc5c24e0d9c1a38245cb94751829140e1188502a92b30842a98c1095db2bb45d7548d893e118aa23c5131819430e05580b7057e5372833c5d120cd2e0686193a095db2bb46c54b6f8856031a160c04d0581285e2908a16968f2d1c5a74b6d97025c8a5b4cb6f16ce2db443e8b6896a329940f98b4c94cf52345d24a198a362862532cde90c5e38e2531ca6914ce299443e8a62969b52446844af584160ba2570caf50aa22b825a4c1d926ed2d1e5a48b4d168e511c5a84879874221e2a48c62f19c552363178b86a9132ca43198b86970315342aa8b8097ff2ffc6bf8c08a7f31a7c9fc88410d76196c3ee84e316b5521e35c86bb17b51c5e2528716a7834f0471453ed84664fb2a3fc4a725d551e67a28414a5df19fc97753dd8b2a4f72a39c6250c4e167c21b54719a76012c1fd54699c5218bc6f0530da61a28aa1f1c03d07c5501e2c994069c4f62ac713444f83c2113c01a54638ca64ddaa2dc48d140d51563188bd0a8a74f043188513182151266a6863117bd20ae44a882b2229511e2fa887ca88733ac2ab8cde9a43351c2a98d389a3f34842a98d1ea8675c0470b854f1bfd50965f686311b0932de31786c495b332dc56c541b8b325bc206cc0d9031d504631786311801502e21897cb16ed20ae110814d1055389e6f386331859374e35b86b91c4d158e2b18dd2a7e319fcc3b53ed86424f3c2ec53ebaa4a10c450353e98ab218ec78b53dd874258141e853db8aae59ea9ecc4cd018d4f5e18d8359279f0c6c0cc8320a78f5ec40bc5335a8724cd431153c58e76188a9afd35f18614f063188c20a77b10442c846158b4218527eecfdd0b1d38063288e00a76b4ed41a0833b1a394ed6659833719854eceb1884608c2b078430a807925ed4ec62b38884a7530ea431a842f094a11729cfc5670a094e760b084cf086a152a9cdc0c52c514e4e47b92caa70b4e1471e5391906a50cca6188152a1136062cf844f889e4d9a56ccd4b15b236029c7c0b10166193a30ac1e10c3a185405b916a9df71a4c36c8efb10c937e611b93669b8f1adc35c8df897fb371c317863117f90f4e1c583d3140d4e163178dec9a3334641364dc7981a18cc6e34d779b1e145c662cd77196b331419b833b19694e0e1ea8504a6f34de452c537b946618bc52753798bfe293a9bbc67f2c6d412e1f29543287203148255375af624a2c18e53738b6e51141d08de8a6db38442898e34a6d337842898dcaa2d7167c97b916b0c9d4d9e2179388a3a7474c52c53659c0a571470e536388664f3a9b0c6bb1a9d1dee3bd8c290c6637929a6d34d13f14d7e3188e3ca69b18c452753498c6e09d29a2c63526051de63bc8c12944b184c5888a24a67b4cd41854dfb9bf60e646ee4dc587360e746e25339a74a0e0c6dc5323a6e24c8a512ca25219d4cde3478422a62f4c5c2845331af6205ea997c45704025eea3bcc77907794c9e2c8858f264b03347eec47f09613dde09c81331eed304e60984071fb94c8e2cc8b45abd22d1401a5321aa6e281a87bc5991c35304e7ee83ff080643da4fdc9eb182614644fd531781864caa979c45d28720c32886c03107793f7697983fd0802443242ac20d1fb908ae872822b10a940d681a820d20c93d56c038f549ee718d423045ef8bde3dca986ca4b092a28ca7aac4b109023f5405c8f549ee73dcc85f530ba0ae0fcc82d53038232189297ed2f722a604642cf916aa5ef1894313807b03c13f8e0998fe2a5e743ec20290f2a5db499c9018374a09b41341068211204941368268217201d4bae02983bca5bb402479a824520851de61c1830a8ea309ec1558779246e1d44bf548ff807600e4002430d861a23fa2f7c3f50bdd4b6e24a8dec86f30de41b992d105224ec296bd34725ab1304a118699274a10344eb52d39aca0e846b84a9d8c5e335a54cca990aa22a72965d67319d54b2635085e19082210c40885e0a58f0f1c47852bf80f201d4a6a52b58cbe13a2958d887182114f6ae2887f01e214f2956c51718dd48ee01c93e69c2b15544784df380ea3ea2543d23b1be6153c70a4a839506154454352ab8d960ca405f529da47e28aa4ffc9ff0a262802941c05125054a660ed9656a52f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0434586b714b618cc70a89d3192a595c67e4a5b983a155456d40d988f2036248bc69f122e52245b186b724be29d44208a7910da2ccc59c887d1669245e34f8917168e296c56e8a631bc63394a5d8c8094c70e8443e94f3193a341490e881894b73094603887d1829245e531869f8d3e245c52d8b62922f2c4c5b191a92912497c48b8a8b108220fc1ca8811164a2ad47e885b696272c4c5cb8b2d17522e245ab8b3f07422f2c58fd4d92b412c4ea4486b724be210453a8a792d8a2cea53ccb1d16262c7c2ab968694eb2e145c7855716491a7e53a869f0d3a2e749138a79175a21b45494bad908229725cec69f168f3294686929d185929d634f8e3f186629d4a798add0742621c6404addb10e323a53ac815108e2976350988729411a7e52e869d244e29d492f884110221a7cb8894f295171a2c35b943d09ea03c4a514a758d3a489c92f88410f0229d447b8adc922f3ecc48b8a8a94eb1a749138a7494bb497c420881114ba2d1cb6294f319160e8463f4b47a4be21043c087570c66335c3ab855728865b1c6434a5da4be21043c08a5d11ee2d1a5c8c3a10b6d2d1e7478cd71772155c5db4a5d981a300c2ab8ada8b773b5c54244a38d3a60b425185bb14ba522433e8b630d6e497c5358b4710822e4445cd6c511722ce25c8c9df16462c74290907696c72cb45d49887167d2d1e8d48abd164929ae5ce8b850aaa2c9252ec5bb14ba29ac71396e3168e297c9268e311a2632a46178a570a4246ca535ca5d0b765b8c34e82f916c62e445e081d914d52e4634e81db14d52d8e92f88410f021dec6508b632d8e48f466b4b63a4be20fc3c589f5179e309c16281f302660bb252ed6e314ba389c5a38a5f249a32a4c438c2e968f329468694a51859297692f88410f02128c2dd8a5d11ee46a45524a5d94ba128c8d48b9094bb497c42084a30b761dec52e8aa5020a55ac66b8e8f18ed2a9666b8e8f2d1d29763bd86b70cfa46a4b4a88268eaf31ecb638cde8b7729742dd8ba9175a2d5c59f966b0ead16ee2dd8a5d09461a7417c9227160e297c535c60d206116ee2518a5d1c4e508c0788a6b14be2a942dd85951c852a969268ca894d7128c8d48b0714bb128c5528a6b14b71a7417c8db724be210434f8a5b10da2972535d48924be20fc7d991a90ab2576c1998a8b164a2ad45358fd124992a9692f88410f02128c34e92270d3e23dc5528add9d1e29ca552c81110da51d45464a8ba3523ecc332847f0dca0c949fb8375264e03349528f85270e0c6c6aa82d51b65283678297868d3f497c4208781154259b454544a38cfa128c34f906922021adca0788410f0228348249489104d283630085fd184e327cb638d068d3f128cb71869f17fa44c456e83f787ee274c5528513141a3834b628b1e87ef16dca22917923be497c42096c507ee13846074aa593a607640ed8b6291131a7463896c515491a7e25196e30d3e21043c08889168e41245928bcb965a2ea4b2c8b3e9113128c444869d0c1a2f2c9df97c697971a7430697c72e620814ab08f05003a00bc08f86c925ed298e5318adb8ef6335a531cbf71dae31e247bc631179618bc47b4889aca622248349101281e52bc42094890f022b6a444d6532dc622245fe913115ba298c5068cd7179a477a531ccd723be297ca224889aca65b8c34f88410f02298c56d959911112b6ea868adb0c622f2c47bd299176d22264088e0d160e357c52f94451bd51d566e28dfa89471a7425182f91b6e23da251cd9f09461a7447b860d0eaa19942558fb320a2066c23f832d298e22242998f8501d210641ea84ff028603f408181e1245922268288fa520dd1d5634e982d2dc6271c3aa8517264a14cc3508333108222244088e0c8eab1a74c16860d09464c9487d90a917de1d52593ce95041a3a9a47bcd9f11ee1dec34e982d1a36335c6198cad176238fc7218b1b0ead23de57391071dae2a0a2f0c29f06e9158e970839089c72dd4ba392d089471dec34e982d072a5b8c25186a1108220442b18dd1164e138a2b1c69d094660b4306856305f2444c8674563899214b434e982d2dc6128c350884110221dec30683950ac60cb482383bf00660e0c1c282052eae178456e8f530b5e33fc6ef865911ed2b765fb8cec8bc341049fc9103221241c45d981f32959158e42088110d3a1decc1683951bba1782251d2ff076e0e543728d9f0ac6457c92a961d1f6615bc33291470816128c255832d225636dc372915f298e05047d28cd3221e14cc11b91530c55158e3bd869d305a5b8c2b18f5315ba2ffa2b1cae70ac52c9e67695ab0b6e45e40ed81df164d33b696586a110821e048f38ced2d8e335c5d44ceda88e30725fecbfd0d42144c42089d328221e04965965719292ffeafd88112b5616dc66b966b1951158e66b8b0689c73744b71869f108220443c087dd0ac6138cad5942f19da3224b2c8c0e89c7138c8e845638d3e21043ee8bfd10fe158c3188bfe8bc3594c2f04dddaca6543c5fe950d0a2650446ee550faa1e144c66b8e0caa1f274c2db8cd71c591786420867d2296335c2f08e08aa1b18bc3198a74aa17075c80e50478206411a49bc63b126d452e3ee914aaa1325147a28664a9fb2104a77c6a124be5b82992c665264a3ecaa76c10902fd41bebd7906f1ff141461969050968b2d1401a867907c2143a7fcd2351ff1) (ReplayFast.packedGroup 6 0x29b41298ed7060616ea129c5bb078e29b4300801910021a3c350884110961e043d692990f8e094c1fd8fc101920a8c973892706c1094e3008bb7163a094a3e3c67d16461f1a400cc3b29223a3a2ddc3c714da0064661868f0c02316c4569298878f29fc3178a6d078e3a3c181c6010b762a0c53d8a9324be0cec41f884b06061eb453e8d79100229ca53fc62f14da180466b8e8f15250f1e5368019078e3b5c53f43c78c5e29b47478b3f0d1e29b4317860100320f1c32888f103b20e8435d8bb518ba20046244b3f8c5e29b400c8e8f186d2ce61109796924f0ccc5f946518cfa4b243298651124d2a6627a943d01e22a621a5c51d06952cd68eb9112869718bc1a54b33b10e30921a5c34b07363802596cc332cc2345a592c62f26d12c8e2228ca093fb27f46334b1d8c6218bc5db4ae3ae2258f212dc25b0879170e2fc85c2937716844dd4abd8b3e37e255ac687263d2a962cf936680b3131402c4a9d8d6e4612545c54f2e690c46188926a927b1a0c5714885a9e2221246bc93d11ad099e289826690ef02cc43b4a7980ee392249dc0c9127529a6796943094bf18dcad2984f1f6d28363068a0c936f4e4ca53488b89ea2e4a3e3c8a7189511163178c7e8813621c594425383b20f1a107c2c5058e2d020b1c1d71851006634e867d088a102400c89b70e5e1a2c10786010bfe058c57381351516535412941638032083c2ff8601088a1cbc34589b708121a7433e8163157a49ec545825384a648aa107c44500321cbc4db85f308121a745818ae7305a2c443ab8bf71c52083c5c78a672319083e90f8d4d2422144c1a0940f0f8e20fc107888a82c7236c7e082331a760ad400f982d0b3222645618a950e763e940b19386936f0064222869d136e608458149b78c6e17ccbb990eb14be19ac3338669305a0acc5348cb115b618a48a884370bda00cc9334253997e484200cc2530032102421e8e8f176117de7478b88887b18bc6f742539c7e006658e840900322a2c21e94df04a62e1a21ec409163a006455a8d4721fe2e8200ccde5136e155400c85f7163a497c42087f10f021024222832b1a9a494466b80f123524dec2908a791c3a12dc21e8179029a44d253cc63730ba5ae4a6549b7956a38a22fbcb1d156a1a2c35b84090bee2a2c4db8a7908462a924dbca8b0d161adc70a86b724be21045358a9d1dae2e322fbc445156a00647148de50c6e497c42087dd136e381428985f72996387258ec01915ce1112589d7110b6d2b9e31b8fc107f643ac03a808d14ea3e94561867703c20574a0e4adb928a30e49ec4ab5888a0064bb986690c6e1b9452f8a690c4a18ecbb395c8954b34bc87f8b8294d7155c5354a8b8c5e094c53340198032497c420878108122c0c48b8a8a952b07e456184369517335c5528abc922f299c94c949090035274a3884f48033111447b80190812200448b88bd26ad29ae317968690032b9c34586b711e24dec45b8e0480331a2c20480191002508c078909e90032c0c535891704a743fc69840198dca111419580190d0e3ecc33284e70ab2576c19983750566094c7a6831e80332a542048445122e1a747e08d3b293a51c4159801d0032007c90088010c262a2a48bca67122d2a56222869d1f8234eca4e94710566007400c801f240220043098ba5151718dc1958b27229929e669690ff16fd29ae31789179d1e441c66b48b98d1e33ca3e0c3a1191d10262048cac84b75244c1f825a88131a74a278c7f088a18dc5358ca11172245c343985d2d721f041b2840914eb08cc4c3938717e6121c7fe47c19f82102692f88491016211c3e088410f9a204464c8b3b18ae310c204892918de47746534a6b888a328445c97730cd219b431b90eb128a297c1598a6314d2189431d835518860d0462b4a6985660cac128817b0cca3d347d94a638c6e08cc9fd8c230e764c0a52fd7730c6e0cac2998fc104da0a5caca835a917322e463f968f1539296e63f8917993221f464548b9917223de343977291732a1454e8c7e90030acc372814b18da1cfc1b389868d3f18dca6545f7a7e612dc21d887e878f0f1ca3188f0881318bc2fb8408894731f41d08c88888b128c222869f0e5f5cbc71f469f8d3e17cc34e875716211a7e35b84a90d3e1cbc30090490d3a513cb5a92108e5f180434e944f24222e1cb5a8557243e489c536469f8d3a2c442f987570d3e2fdc34586b70d3a166458885f30cfa1a6c1ee877b283634ac2f6944f0c765cc48e194af0d8a0ccc965878915525b1c3978b5e8d3f1a7458885f30ef61a7ca0d864d1f6615bca84469f8d3a17cc588869f0eaf0f7469590f68d3f1a74a278ae70cfa1adc428911f0d8a1e24345869d0b322c442f9869b07ba506c69585ed0c765cc436c8333155229a4b63970d152912a6bb68c28888b1a7c33e8757088a52245b186b724be210445c86b716462c749448b14888b1a7c3ab84451c4e297c2549887195912a61e391db10b22f12222c4a30d3e245c3ab84452d8a31fc345875724be21043c088f710225b1435b84a91c2a1adc63591dd2d1e53a2222c69f0eae497c420878111ee1adc2228bf5176d111634f875724be21043c088f70d161adc70a8a5a8813155428e8801092a0e6c2ad8445295a102252dc9d32a322ef23abc75714d62d8a3abcb4724be21043c08a5b0eae300a52dd25f1082)) (q (ReplayFast.packedGroup 6 0x25a42308379011205fc0788ad28b5b3f5c2d6946e88c3096c2148a7f065a0aec4b48a170d3a1a9442087dd010a0c240f1860d0ca62974ab0846110be40c48688a8513a660d42bf8b63096e2c82230ca7f04b610a415d8085065a0c243298a5d0c761a743068969142e18d4230833326820d8c1aa84812a422cca329c635016202249c7930300ba3f5c2d6c2390069118634e860d08521a9441f8a7f065a096c04282bb12d2297431d956108c24b048a9446183c629fc230865302f205342d64653a08241c410590a88b5b078c5b1904113a65c6c59b4461828208aa042c2bb0d3a10a412d863514fe0cb417c89ef144a0d6c867860d06f202248c8808502fe057408743798e7629721add2a5069e0dc215dc8b30852096c31a8a7f065a0aec33a866f231e16842d68309089e03f40bc97a302be0394934430982065c8215dc2bb06120de4459825b1b0210a431a8a7f28a622241ee869b138618ec1ad812716ea14342ac95c916c6380c578435b8c961934196873b1eea022423091bf01fa05fa15dc3091166096c6c081e30c6a10a453f832d06b610c424781eb04aa18ec325973108c20aec45385592b9241345b14461886218d404497d12a0651fc22f430988525b8c350884110220c24a2983f6861310a4b7186a110821e5c12d863514fe0cb41ad8431091e07ac503848d044212042a4918b029a0e54539988706122f7a1bcc8b30852096c53f832d0d3a0be44ad865306f20dc40f592a501de245a076c32d0cee5ef42d0859f01da3eb4230805302fd11862d0859f0cee18d455480ed0c42118256dc4312ead2b4e53f86a510821f743f892ad165a621c6088c210a72306a542c63522a603a4215845d072a530a42fd8870c621a9442087dd065a25a431a8a5d0c761cec542837106663e9457c83550902380c56e885f08b92a1631a915301d210ac22e8395296527be34e89ef310e27fe4ff851b0a42321252ec63528de188c11b8b6e942f18d42ba924515a525a6218848f29a605848cf896892b7096c31a842914fe0cb44ad85ad231d256e14b8653086207ac92185488ca71a7432948a78c6a10c42478adb0e76281a2d6c4290b325b8c350884114fe096c19685ad0cea10c4ab2978d02be245c04781e08ca70d6c50b89ef14ba256c420435b94fe19fc35288410fba1fc454298871f860d6c4538652950b1a9442087f10fba29fc5428b1312b731cc701895b19cd2a166288a8518b12b6e218815b0a9116b688996e314fe2b6c3f887dd0cfe621c7e1865311a6229c2d694c296272ef45e28bb90a722eea56dcb1d1a86296c6d74a85989a14e46274a73963a3d4c5df8c55192e31ca52dd6751915245ea7a94c901be5e44a8191be8ca72f6c5ee8be30a722f62214ca7f04b6194c04986390dca463ca649235128a2a147d9819b052e46fc21485328ca7096c3298665094a271c28b92b11b8d22b6a2a92991651194e53f825b0d3a1b94196931f2432128e3098eee86b75124a2a895b18650a5e0d0835b052e0a7ca37425b8032074c53f84a304b652e43298917115a44cc34591ac922f29fc8d489168ca7194c3309230922f18bc899868b0d1e29cc682425b8946096c00c81d3122e2c94a8c491780322d2453f8717865a428c0f381c1038a3ecc332847f0c6e1c5c559862915f2454c29944a38032074c22294a10d42210440885b7072a4e9400c81d3088a52843508841102216dc8998593249a2d2453f84a314b61c5e31b8a1926760cb43329773214619ac0f381c1046a376c3148f5515b61c5a12dc01903a61a94420878104b6245ca8c4a1980665782266cddb1f49096e00c825b03a61a944208811088a2c4a12dca5b099a006453f81d316921a9442095bb01e25f4412f8a7f00322d2435288410f2e133419681d304b65462266c01914fe0cb485181e703820714019894503a62d2422294a10d42493442088110c6e5dcc47b8ab30b6e18a46ed866b0946121c39d84cd086d285e50b8a191a692d7e9288d751255096e3169491088a112c0e98fc104b609b2599cb3319392d065a08fac9127058444981091b5650aa444c69d1112369254cca99188d2d260f1801890bf0e54a1741f19a0a46c428e936f19b107be3188b4882cb130c45d8687064a18d49b794192aca45340f7816522ae032c0f8483990724fa442f493b864e08cc7e083fb154a01d40488f9f17e24e6c49d4b57ac1e4fa47f34b478b2a3eea5a0c23917e12cfe345868f153252820f7c4c303de462a53fd82114fe32b468b844b03b62ec2542c63929c6139c336866915092c763188bc09533621c5ea46478cfe209ca60864703be521a549c63b113124dec2389372a01235e21881f9130e19d446b4a8584665fec561945f1f4929fe92f88410f0229fa541d219138d29fe5478aa3253229b253ec48f283218ec6d8495ba4be21043cb895b307e18ec110946e84b7088412d4a7b8466226432693d694e718bc16993a30d1e14845094927873a3e5a456c44b29210c0e456860106062e1a456c8ad04a6074c225825303a65244a8c48ad860631fa400c1d30cfa484439786b728691f1e16391fa86070c0cb518a8f04a6074c4c74303b042094c0e9862f24be210440885b7072a1e04a8c94c115320c0a3e0c2d5137516ee35b936084a7094c58143c7874213a2181c62f150a335c3e0865084a7) (q (ReplayFast.packedGroup 6 0x17431a8a7f0d3a10a41978093057e10b417d84f505ca0ebcbc7442d80ba29fc214832f03320afc34e812b06120bd40f384f5085a2acc252858d219e18ec2ac886f0e5d13d634e86132e9e433a214c69d00ba16b417d82b9033215dc53f84f5219e184c25285910d96078c817909116621d9cbcc84291f9516b602e8a7f0d3a16b4b0b87788b5b01740cc869d0b5a12943bcc6132e9e5e7a2d6c19914fe1a742c886cb061216b49d489c70c261de22d6ca7f00ba06642c894e30b1a1b2c184856905721a7417a81e309ea433c81786a50c1a21042cc87dd110a096c2d6488586a6366c857979901e23314ae28b6a8b5b2d047da85ac90bf01741a990b1212633145e3835f0a9e621c62f43f79f3e0fdc0ae943e8e2f0b940bf83b1281115ae31a845f0c464e24044898c8ad318d421885690ad6117c04480c7158a19d40f0815f2ac90fde0f085ad26822d021a1d45b0c45066653f869d033217fc30089c70e2e513c908982d06860fda38bc69d14fe06642ff89c70c0260b427a8343966a585c56f42f7885e00d20ccc05d0c6a29fc34e819905ee0d0c38b94a914491c5e15f809326de0cbcbc742bf81260cbc31a89bd017a51440bd822d04624e8406f82bf08be54b42314423a4fa420a1a1c05d0d3a066417b834308464dbcbac44238686066453f936f2846271c9d280f10a4614741ca8a0120d627ca1a1c19906860d6e361885e8687108c02e869d033227bc352884105ee19fc1a1819913de0d6a211c05d0d3a06644f782f70e2e108c42fc631163a4d3445b8c1088471a94420867f06873b24413419994fe46a41a181990d4221043c0920724264a6456f434394fe0d0c34e805d05ea04ac211842d812608f421c861307ce25b47ac442380ba1a74bcf43f79fde3eba1a1ca7f068646a431a8a7f28a6066421688892d360fdc218825516ea127ca05434394fe46a435288410f0220e453f8343167e20041ad842286871a94420878110721c5c1a1885e907318c441c485f8e2e017434e82f51d925ab241cc8ad1639066634581988d7f35bc2a68d70885b1c5c47886b90d7e621c21646bf9812144c60b4423ad5a566435d8c59310e2f8a1adc05d14fe200459f86c30d7e0d6c41c8cb508462b62400c32915b619d44b447179f86621c52d45c7aef622122d7c42f0752167cb84405d80ba29fc2e385af0e2e006202ec05d0b5e180434e8019289e535453388008b8f2d242d7c5c714fe16bc91745c78b5e017430085ff0d3a271ca27982d13ce2cd49b78601174248444cd88410fba1e0490f90dd01ea564c2d596188b5f01742ff8a8314fe0174300869d0b5e381ca2880f1289e484456f8fae8b5f29fc02e86010bfe271cb0b8adf00ba13d6300869d289e4844b308b2889db1d2cb5b937684b7057407e817882cb18d4215848108b9017602e816511ee096c53f805d0d0e05940498e07065a2514a28895b29920404bd884f5075e0eb4276803511ea07841188ab329fe26f49c4848721b2454c1b7801703863f6c2e39171161513d653f805d04b60594703945102020cb44ad8945279256b423d842f006a08c455994ff22a6475c86c41f188aa37f20b2c69d02ca1b9402e8a7f0d0e096c4a780bf05f253920b2ca7f065a096c02e895b128a1a748d4936f098218d44e381f102ca13d41d68f9f168243dc214834d069e16bc99a8a170a1916be33781e110be5f2227ac63526de13d408081e10b5a16bc87b8f9f085e495a2d7c9ff271e2e7a0f8c25b00ba1a1c53f832d03e221043cb8781102220fc9b789c70c6a13048d489450d3a282c1ca85af0b261654521869b21ee331caa7843108a6245ca64819b2f621422521cd81065a18d49b791a92096182c5318a5d02fe05e4786814d2f62188c7bb863b14ae2924b8d8a4294bb040452e4a638c6a4faa52ec32d265e0c2a2d7ca7f0b5e2c74a24945522de2cb4506c34116bd282e9d2805c93ff182c97943d387ae0f4a4adc1092e41245e31a832d237e05ec8c88f0d2789217e3438101021207849a2823906263cec2ef43db8c2618341ed8414894f037cbc84429a5164f1a0f8d25f0d4a1a840ccc68f03e1017612d805d0c7229fc04994c9033219a4214924306ca53fa0ccca7f04b6017404994c900ee0cb42148199248653fca2f89bd05664b4485181e70386298a214ca7f04b6017404994c900ee10a4230ca75155d10a653f825b00ba024c34e842928a2532403b80f108c2129c42f8371056a0acc5bb816d0291217ea2880932992037c03b86391cae194c15a82b30de62ddc335866725f646fa253ca0b015a27fa230c09328a208f41ae84610256129c30983e710be21847ac485f825618e4049823d0ca61bcc4308e588ca753fc05e823127c5129e09590e51eda061c91d44618126532411e832d2f1e5ec417c89bd2e62402a1adca9916664cdc15dcadd1829017615d81e304b618d42148a7f0d3a017433a86690b3203b456d83630c1a0ccc506903116c6274caed855b166d017612d863500ba02169b894e680bb29fc196825b08520aec0f18635010a0c241ad846128a622241fb837901620224253817f00ba523422f80cf0b5a0ea430f952d1f3e2fc40e8836706ca1e0c76543f7adc644c41fb435b865a0c2406080c3069e05641ad89572e263dac33c8fd70c9e0f845bd446194fe0cb412d84290576) (ReplayFast.packedGroup 6 0x1976340865c94f30cacbfd823317e6261c552831f090e454c53c4b5f865618dc1198bf3130e121c5aad38f22a642d25a1c639093e0d6c9474b3f8c6e5fec119867726050b86170964b0f0e16d459cc7e325692cde40c82c52ca90f0607a8c9107812cd69b8873a96674cf46094b318ba20a74a584b2d8a8247c2595c47f1b4d2b46038937c945734544bec05d1a1125269b583cf2176170482a4915848e30c243ac1e31d2a1bb659586ed19465acc5e14717a54a0dd2376cba7194630aa05fc0bf138e36f22c5d1a324a114ce4de822f0e2d02fe56880bf1b5a14cc515858b0352356a2c5c9c10a6628ac63780bf1b5a36642aa8db50c5e245466a8be70dda5bca299c58b19aa1dac6ad80bf1b5a2b448d48da10aa636fc34985331b6a19fc6cc8761076e12b431786db153a15fc879458b99aa1dac6ad8b7d18de02fc6d68db51b7e4a640ed877f2e2e447c2ad8b571b5102fe56886850dc221d42c58da90ee236d44a48dbf129e335434985330cfe2704bb4854f1b4202fc1794949a1c633022c5d3bb0ace3f3cbb5858a90eb1b842998db50cfe36fc6cc862f19aa1a4c77f8da10aae5da2299cad11b7e33541a08d290676356c1928333288214cc6d4887502c225f2299c6851b7e335419d8d5b0dc60d04694894f0a6612ec4a445338d0a36fc66a833b1ab61b8c1a08d29129e14cc4a4ceff1b4114ce3428db51b7e335419d8d5b0dc60d04694894f1b320ccc48a89491b5a4c9c299494992924f6a592c69305d25e2c41946ed8dda3682590c2c503e62f5cb634b19ad8e0aa49304b0b8f021f745854b1383a60062585c2df0cc659f254aca1915292bc64fe8d8491ab23545e943239f3e0c8a50ac1c314292b76387922312c616e43064adb81ba49fc7894ad78be6217256ac5bd04262eaa569cb19166231840eb8be8913b1b8c08f42cd859a1a4cab892750ab21ea444e8508957b3034b378c868ba713dc2e9436d98264e9c1b6479b8c6a3c843cd4a99a83a19dc0fc4a858cc22ce4427456b865218d42188adb29a6467c3358675229e15aa0ecc1d916a92a0e0ef937e94eb1a0c8974a73820a4aac0bf4a638bf216542e24a5d89fa13dc8b14269809a3a34c228269229d24de12681e290e3210441f87f1223e24da21dc46708764b121f4c3e910e1295e6f38cdf0676359a524c13f2b65069609f81a4948708b41394a3d96862d92512c0c5257509aeb9893bf04d5285e00d910c87230e4421b4a0b8902193a500c48d25e927fe82b847520bd27f65d282a91851072e0e584ac93e712142ba479383720a044f145ad8f2631a4261801d22c616b24f7c481140d129e25395ac8b0f0e542c349eb80aa00d23b7c24520e9120e241876e93d31adc35c8e1e93c31a043418c8a93bf5ecc97e49c98cfe426a4ddc2331e45257e71985531c1d13b631884ec8fbf56b40aa8395083e1f7a48bc917171a153c5cc49178a9a2e2a47ac08b019d22de6be85531ae5194e33f8652915b0aa45e0488991124824594488983b2077c59d4885a76612b242fc631165115a62b489df03b627a240bc33f24dd0d6640b8358907304246d584f2902f04246dd43938c6a0f4c21783928ef338cc2aa8dec8ecf1464ac9472f8cfe155c43c471780b250146e0465b8c62196a35fc32d0611196e0ef93768ca74e4432c865b102e16d2323ce3325b636f22d6d4b51a31166e31a941908620d0a276c6b709d915a60ef89e089db077c33f84ec89eb28f435f444f8e7651ba214c2310b8d0fde1178024875f0234a76409181220ec456b4359a1423ef2172c635085e0ea422e42bb877a4bacb9042358f021e5c5af4199877a5f7207ec05d0c6a29fc0cc80fd065e024c86182bf046a51440bd90a301be07843228652846b0afc0aa84310c6a0aec049832f0b1a4cec0f3817b1566070c0cd91bf1f6a5fea07ec2e50332017453f869d057203f411a84a5138e184cba7852323520bec84981e30852508c818832902ea085c1a981211e9e277a11ac0fd14fe06648d485910d964dbc1fb40fd85ca066407e8235094a48fa15dc08f2bad08d602e869d046a17cc56a944f305a12a439789d1242108d60cc82e50b221b2c363858d14fe18d407e84f506b64ea415d856f0b320f7434d856b0e2e114c20a40fd80ba066407e84a52e9e1a74309986905ca29fc15c863505ea078c8499031046a1b2c194858f0ab20eba11ac12b229e43444979239301903f60cc869d0b1a03f46c08fd7154a4ea455e848d0c9e5cc4309859a81fb29fc02e81990b1a538c2c886cb061215a42ac86350d3a0bd40f183591b3603c407e844f139208d456a944f0e5e257c91542359a86017434e82f50b1a0ae459f86a110821e0441c88f12eea15b442f80c7046a18321acc25b16823e7cbdc803506b20a6c4dd44a781260cbca2884a702f510a60cc86870c6a29fc8a793a50fb6368c99843f785ca271c291934d0bfe01740cc8a7f167e1a844208811274a18d4b5780590b1a531c6e08569005e15b42b7842908a605ec8df83f71f3e43da27ac9c713d627f42ff9886885b166439d96f086b7023cae642bb83320b942b7856d00ba5084a718a7f07ee2cfc35088410ab20d6c32382bb0a9e146c52242bb80ba2cfc350883f223e1a7415d8cc51a2110a631a845d280e15aa1d7c9c70a2e17fc02e869d057635dcaf142e58332)))) (q (q (ReplayFast.packedGroup 6 0xa5e82e813f052e028c250905b0e663efc27f9057259a1d1c9a981831fda0c548e647338942416c00187330fb24272001c1850146229c250905b10ae4ca40018fed28d60d7427e4297a0a6061c14b8f35114e128482d803920ba16143f3c7d10a031c143a39318852f229c250905b019241141af818720ba13f4000829689fb161409f92c30fa1028e250905b0146140474d846d08d2119c831905720b213dc27e951e8a03417409f84a120b61614c4988b720aa028c250905b01563a6c001803b007a3e54804891720c6257c82b87e71f7e140427c8ada92bf22dc82a87d31e6a032482e80a3114e13fc3038fbf1412061455849178006001c000905d0fa63cd409f84a120b6161406490450146229c13f8acd0b2e1f5c7df922309fe0f2482b4297b1ba0a5a45bd05d0fa63cd409f84a120b616140649045114e5fbc38287090e8e1f6445b80a5035e0d741af975320a5209623390588fa700e482e80a3114e128482d85850fa204fc38087050e1a1d1c8858fed104a41540408439087e1f4a412d05d0072229c3e887010e1a12849ad905a8fff13fc7df47f59fda1f4ec0b90588147128482d905f014615ec82e40a3a0be028c79a81890942416c23588a701661f4c3eb87ff092e10e421f844320b24154c2a95368fa700e4453923713d50f8e91198c68147028c82b905f0fa64164250905b20be1fd41f190548feb10ec3ea87c521d10f8e82c83810312032482284a120b611ac45383e3208647d441243e3809e416406484a120b61fd49428d9d07c640223fac3810942416c23588a72b2d1f4e250905b08d6229c24e84a120b611ac45387d70fa6488c3fa926d24b5028e82f891712be41640518f350feb03243fa40a3a0be028c48b47f5a08a09fc13c87f520c5028e4af90590146128482d846b114e296c37f87090ff61f64c7e4a5b8072229c4f5495f8942416c23588a7116e1f5c3ea92370f8a257c82280c91e6a00e44f5c7d120b9257e13e827f20a60a8c453895f20c22824c158829025626149458f9492bf418c250905b0c0e43a482a49178942416c82f846b116e128482d88a709ea1f5c3e9923724b6000403148b7914e128424e905a914f128430ed05b0a63100c82e44a1819a032c79a80390942418c27a853100c6225c2d197aa8a63128483185310c2341742d1c3ff080e0fd482a90610c0e415a298c6ff0f6a1d7c250906301963cd474d85a3014602940c481870306061482f90531fda3efc33893cb31820bfc8219461201214c427f90568b471c143a387010e1a1bfc39a84f501963cd406690450162168c7ca8611228606ac7879009047a0d7c82194930382414c17f9457262a3fb22d1c4a120c6032c79a80cd208a168c380870d0c3920ae12087f58c3e410a30ec61f1e1e410a2d1c7010e1a032c79a80cd208a4164c459057017e102c82a844127aa162411e824120124a0c82144f5827e4172250d05d09ea4154066904504fe032c79a803900da0ffc3e886ff0942417c23c81891019128606680cb1e6a13d482a803907fe1f442d187010e1a41142508fed1e1e01fc3779043047a4a0c7ca44a18e021c3437f84f520aa0334822827f01963cd401c806d094263744069053030a3efc040844120b215040b68f0f062e410a250c0af016202ac23b847320ae4164a958541094245da2d1c7010e1a168c82244f5819a411413f80cb1e6a00e40368e9b09ea415c23b905d07ea1f4437f87010f6a203438681890306061482f8fed1f7e14c42d1d305201114c607293b901ca02ac28084f907920dec78944f588160334822827f01963cd401c806d1d36417409f84f509fe3efc298847320b211348a38567095914c60c28383015648142cb8d9d01a229744f544f5a0ba04fc066904504fe032c79a806d20be15f423c8189268513464c2813926563e5214bc7d32139088e73386d283cb483cb7b81e5100250ca0f2d6f7248e0a5c54384d1248e07942d184f51c062ddc30e983f112a01c4111818314b6077cb8b97150af211e429880a88c3b134427a924703ca1e5c3d381fb122d168e92396f7052f13440f28297116e475486e882b0f2a07ea14bd2472dee13440f28d1f052e168c0fd956d16ad166e2188635091e166c1a18a070cd615242408efd263d168e6a585531a791346268805d16f91346907832d09a251044af44d18c6a5bda14bcb5d0aa62d6a0f2d6f7292a483c2d1832d03ca10c440081552d362dac24084d10cd61b1c33494192f1a0a5c3fa44d18862055419688012d362dac24080932a06134431c861d03d6281c118869b114e0b647e948a78c7210c45628155012602f487594c91e9a229a30ec6770cde168430e8fd313792dae049950309a210c431c848f1566189c33a86770cd219bc116956516d63f4c9a441e58b462e2c0f2805d150d2e2ea4a96f71b9e168a5c2c17d0442587a5b2c16104662d925c1c33516c5168e2d1949489a3057c26895648b4750cc90796f70b462e0cb7b45a3865e05842d144298c6e0cbc13a932d011a10a25c1d20f065e22dc6908b830aa638d44958c9897070cbc645892b1c212df670285531c512dde69f8d3296df4a044ed4b6b82aa3d342a24b65932a55425b1d45101e249443bf878124661e9c781935c92570cdc0498b630f4e1e043cb92512c1a24aa5b1d2750546168c05e814d2331) (q (ReplayFast.packedGroup 6 0x1e82e806909ea000c2e5901b08a610e482d905908ce100c05287d70faa48dc3e2800700c50296034901b20b6000c2e5905d00ce15dc20180a4810303747df80df1fda062c06880670aee13d4164811c80d301a482a80811e6a05bc7f6818300ce15dc27a803f035a1d1491b806307fe4172034c0811e6a05bc7f6818300ce000c0348457080a415c2bb84f5035a1d143a3923704ae4024c1483f520b9095e6d184571d36173412b8269208a410c4ff90f880d3020479a816f1fda060c033857709ea416c0d687490fb201a482b846926161272034c0811e6a05bc7f6818300ce15dc27a905b035a1d243ec8745246e05d4001861d00d260a4804845b2c2602941608a09081a184a052c43908a6209424b408180ce15dc05290550102416c29883b989ea60243fa870520be1d1c666408187723fb40b880a520aa019c82e80770aee13d40018081080a415c1fa98090e021c143868747035a24bc0c3905f20a611fc7838f6520863c3c82244058816525a040c0391d3610e422a8081229e1c4482f8747125d0ee601c807d00ce15dc27a8003029a442c0bd87450e861b2c91b870d301202041f384391fba1642052d05d014a0c567f680670aee13d41ff98090e0a1d1c88541fda2a21412052c39500ce15dc27a8e9b02e207f482b83eb062a110c220905b20b21c0cc04905f0dfe1c148a787b50e8e06b430b80a512910c5602284f5272907f60fe8fbf008a019c2bb84f5062a10e404087110e8e06b40c48732862b0114033857709ea0c54040870b0e221ebc3a381ad014a062482f952b31ea416218ac441080a41620fec0671b6e011427a83150f761c441dc808120ae10e4220905922a214b42028fed031607f2202d52b13d50c56033857709ea0c521dcc37d07d601142bb84f512ce0f244ae905b014a11dc82c9063278608f484b882b2089019e27a83b907ce2234202905500ce1d3c21c84511e6a01149ca474f911a1d3c03344a188ee5532033d05d0942019c20283b908324154381873389fe417a2f2c0dd3139128682c888d07720f9c27a840f20ae245c82c83b9111a103c82b846f080a41540018067007e01cc1f38075094205bc7f687d10e06060c37f905f101a11fc0cf850184ee031a250c04b0e664a9c033d059080a415444683b907ce019c207905d20ae00fc2f2895c80cf4164202905507720f9c830905d00ce012c0288f3520125e1c2d5959c80cf3efc82c840520aa0ee41f3873309ea00fc28080670dfe1ca499484a080cf13d4033980914125e1c9148f348a03101482a803f07720f9c27a87fd1e6a05bc7f693590fa1101644683b907ce13d420590570f663efc2809059080a257479a87bb203645b40b784d08a03415c82e85010e9d1ece4468003119211343d948c987722234205905707ce13d482c88c9144e05bc48b4a2789ea406c48bc4051e69232600183b9111a104483088db1fda060c205905720b211bc82e83e709ea232482f847f033e031c13b92ce9193245c497488da0b641742c2888c916f1ed439483c900220472446d05b111a417c464905520ba0ee41f388b7144e1fd479a4a278006172c21c845320b2119c24b87d70faa48dc3e287d1000f001c21048b7a0b6223482f88c920aa41741dc83e709ea1fd479a816f1fda060c9a987450e5a289c45b47f589ea00e4c0487010e0a1c343a3808128fa442c21c87f4944f223482f905d20b613d40b78fed03064d4c3a384ff259a415a446d05d20b60ee41f3892f111a1d22464d05d119227ae381905e91930e541dc89eb11923efa4f5d05b20ba161427a97f1062a1c12429c8532149261600184390886172c79a495f8c262c448304857858a4574a6b43b98772415482e84af87fe02fa250d5311fd90ee642b905720ba0ee421c850120b611a41fa8bf90fae488c91b83c9000e1f421dcc85720ae0fd439984f500060ee41c290590942257479a87bb27ca05bc3a38fed125e060c82f9353095e416a48bd1fd12b9215e029929f0e6713d4399905b20ba215c48b840312be0524513495f8e66416c2c2905c922f4174399905b08064174399905b122e415c26984f509fe417c2bd85250fd2640248bd05d0e66416c2c2905d0e66416c1f784d309ea14943f592cc90af1ccc42b88a720ae0f9c82e905b09a613d496687eb0b0a149245bd3291f7d229e20693a490af1cccb7a885d305a41823e9ca4f0bea2962399c73327491d3e00187b28e671ccc001874f0f6711ec259474f8f660f9c39980031e2a415c82e84d320b21d3c82f847f09651d3e1c084f50e9d1ece256873380061ccc82b847d2d9d1cce9d2905d0a0313d422b844d1e6a128482c44d1a6523fb2250c3f5080b0e04237959730110a5e21c83b68477101405f40e7a226474a051c4430f65000e05780e70fa63cd406490450006417c250905b114e08ec82180a304ae3674034888d0e1108ee038827922a9028e3e98f3501924114001905f0312128482d857f08d6028c33b86730cf202c474d81cd047635241898fed20a601bc1af91e881cf04ac26840038942416c14b905501ce5fc437f87050f6a1ca43a390a520ae13fc82e8fbf0006414c0c8858526310c563a387ca81cf04ac051898501ce4e2a14bc4a120b60a5c052846d08d2418c82b860709fe41744c284a120b6161428088a7301201a479a80c91411) (ReplayFast.packedGroup 6 0x11e023905520ba0204001840307ea416c82b84570809020600790530516061c82e806120b201cc0038f95007601a68e787d0808f003c829828b030e4174030905900e60ffc8e79098801f417482f806120b2001c7ca8003034201a423f8f7f2086003c82a804709c20dfc0a583ff21321c0491b87b1074a110479a80751ee2418c5688183030a3fb47df80e52715003e82f81a1000601a423f8f7f20864174030905900e6001c7ca84f5001e0fd42d1905720c613fc1428b731f7d003e0038f950076417c0d0800300d211fc7bf904320ba1f44380870d001e3cd403f8f0f047a411414893ae801f1c048ec86ff0ebe48dc0038f9500760684001847f1efe410c19984f500ea368c7b88b2b1eca08f48318277208a4fd4568822928ba003c0c180f880d341740038f9509ea416c2c2803b31250186030808120aa001c7ca905d01f63fb406a84f5267e1c9c0c186f520b601a40cf80a4810302041348f3481f703ec82d905d01023cd4091905f090a1504a9c9055000e3e54270804702763efc2c288c48277048c82f800701ca4ee2091c0fb20b6417427a857b031206b43a487d9024641540c7917c824715ec27a8189035a1d243ec83f922f903ee74d800301023cd407d806180c2417a07dc4510a82066c59689090062007c2cf8173237e026431b93fb229e4912040d05d000e3e5403e804100c2004482f80811fda15048a3905509c203ec7df88c50aee3f6a07dc5410316246a040c06120be001c7ca801120ba03540c180a5033e01a439387c3024641543a191470e6e05da034c7450275018620f905d20b2001c7ca803b09ea0184c50905a80c34174001847b00c212cc0038f95007613d421c8451089a3cd482a83ff2729018682e8061094a1134257905480c315dc82e80071f2a00ec27a806900c21bfc38287290ff61fac4b98fbf010251b482a40818aee451c296855900f6001c7ca803b09ea000c1568f0b20c2102c82b89ff1dd6158483181952636414a034c00301f60ab47858a092f0e102c16090571e6a02040348fec81f715dc82e80071f2a00ec27a905507fe1384a8e40a3800e3e5401d84f508f611f482c948b20ad004630e8011000e3e5405180d51fda416c02084f5272a10e421f9059070a2cb412b905e8147001c7ca804109ea0044051818f30121c048ec80fb09a6218411e9395087207a411e807d00060a7ca4c92dc8147417482d80071f2a010427a9059087e100c9ca4011a0b6415400883f920b9004682d905509ea001c7ca905d26b61c3c39384e1267e0044051429fa01213d48228d9d2ea909a60039423009e61fa12bc57f0771063e1f380030a623c2c82d418bb16e05b20a9ce711f7d048e091905c8277001c7ca80d503061ce40a9852d00063f5409d906309ea06b482e914720aa001c7ca80d509ea029499f857d0e46417c3da84ff0942415a09dc4f505260a7c82292e520a5048e0038f95030604ec82d80a5125e1bbc82f905509fe451c82b852d07ea1ef2052c183000e3e5406a8fbf1fe61bbc39c905502a614b48a340818aee01b423a80071f2a13d40018189268606b413b87451faa1cb40cb88911f7d01a62bb905d000e3e5406a847509ea063c296914720aa25bcb83933e80cf13d40cf87cb1f7d0116bf892a30875001e034800720aa02047df80dd008a416c4c293a5014a048a022c007008a4e940408fbf01ba001c82a905d07fe062a022c00720aa4174033857709ea1c143f5804507fe14ac003905520ba0ffc4e340458e021ec40229057000e4154034806700060f9c252840f0b96418435a803f1e6a095c1bd838b07ae4164220917f074d095e0229057081e418446d80670d6a12940408fbf01ba001c82a80691d36095c33c86731e264024bc382530b562e9a12bc04520ae019c3828747246e02047df857709ea442c7f684ff01023efc0338f0904ee01a49e58003094a172c79a806d20be163c0c486cb0dca489411b8479063647b48314081800e415482e83ff0101062e03484f53012048ec4e8f348103417408a800720aa01a4033857709ea052484c87050fd61494269810c808b011400393a4808b01a40408f35008a17947df4045822a0114001806901023cd4b5f86390786001c82a806709ea3a6c28685670ade0054091914f1fda214c82d4081878601a4033857709ea02047df850d0ace15bc2ec833d1fd90206022800700fa062c7b9404581024164237800300d2172c79a800720aa1104022837d20ba0fac033857709ea4dac3db87bb0f621fac1d38a7f0a55020600180690b963cd41e180670aee13d40c58fbf010227fc19e985f1fd9062e82e800720aa0fac03484f530121bfc3da896f20be246c18a408180d24174003905507d6019c2bb84f526d61eec8b687eb265214ac7f6825301be429a003c00720ae41741fa808120b601a480d8f3500a613d4c0486ff0e0a1ca43f5818b09a6044406e80df09a23efa0c5d05d00ce15dc27a85248103001c82b905d00d213d400183ef03161f5c91b808120b2095cc048f3484af114c2e5418b800e415cc52905c810341741f79552800f019c003905b08161dc44af4007800e3cd401c808120ba019c2bb84f5014a10e421f905922a2624c235856720bd029627a905d0806602438487d90e0a1d1c03480670aee125c235846720be4164374910b1fd9))) (q (ReplayFast.packedGroup 6 0xbbe1f389fa85b70154a1d42a194da05161d38b93028a279c1508b7107722d4a0a2c2ef0ee22ebc1d38b9317620a845b88b3b16a60cec34586810d6e0b141fc80f1028a045445489a705d6138426a84df0f1a1bec16d86c50b4e2e921fccb53058a535c056877f223e1e2c7f383f92c1d0e9e1508b71176246a44f383a716a50bbe5d882ef16750fe62f985590c761a4c19d918905d607b408a85bd155a2eaa177c2a116e22d4c17a90e32fe61564b8b888917490a8653682a123520bba150c2a114d90bbe1778b928543279c1508b5285df0bbc5d7805d17490bbe177876b13cd0fc61cc80be85df2d4c269812b0542043417743ebade62d4a1ebca7f17490bbe5a9942317260bbc59d94d70f0a1e1c40a87e3268e17cc6cf8b9b2b8a146405f8df71bb22eac5d2897b170d0a86095832d05420d660bc97b114910a8609580f107ae2e4c1f58baf06b20be428d87e3115e0a84ae284e317350fae078832d268e3d846cf8fb30be611fc5cd85590a9e12ecb0983eb1bee37645d58ba527ba2e1a1f5c4bb0a9e02fc0338519029a46e21ebc6e502561a1c9d298710b2236dc99581f105f21a6496b93392af90e9e1dc8b93074e3f9c94b8862877306a45d0835d02562cec179912d0ee22eba1d3c55903522e84349858f28461b840788b3b175e0b1409f94e086ff0d74a40435990922ebc28d9118862b2ec45338b87174a236435b833b16760d645d58df7174253544e483f10f1a218c18a435996761adc1ae8a67170e2e941ac83a505e60dfc5c943a58b720b1419d86930d6e19fc397855707e2209c8e18ad50f1a0ba21bfd1a914d90d665338b87174a19fc3b8885d29aa17ccb79887930ee03c41ca888a867b0cdc5424315858a583c7f38a9f231211e40c4886a860729e45af41238fba1fc409142c9a74a37fa160c4c106b10ab629d8cfa854f2bdc5d8429fa96e09ca14ac781253107660ec8bd2850b5e4cb4f42838b361e6a13bd7b3260109beb9891cb04d909a685783f52155095e5d98b2f162a077c5a7422995022ea461681d7194902062b48080841f3e9455441fd8dda40c20ecc1d91a1507a602c9026835b0ed440b41ab8e762262033c17b0c92032c033418b8a8644720a9cc4303e62cea05dcca103163264a2681ad017e02ec65396411942062c64c944d035a02fc05d8ca70b2a054c645884110220f440d541ad82a6322c28b839d0d4a21043ee8d5f2966508463f40bb87ba1a6c0c58c990176324c264939e81773284a26867d2eba03f43508c7f1646210c05d418b831632840a98c8b2eb621f40d5c0fd18fd062e0a98c8b0a2632840ca8c63031617ccb16941b188618ec5538cac8317054c6458513194221f43528c7f10821f742cc81ab072a52cc264818a8357054c645851319421a9442087f10fba1a7443e8c7f0aa601a454781230126540c649419580ba32820c7c4bb10e1062e53e8cac82ef1b9c0a741539942054c0bb91a9060505de0c58177140a148c8eb80be8317054c63f8ca715c632820bbc1771926130c6508c4300ba29fc6319119108220fc3cb911f195a3f9c19d8559282a421c4878c5682ef054c63f86b90aa232b43458b232d5905ce4568b3a82a703f4650404b8096037c0b7810a827707cc0014123897614f207dc32f01262e144de40f9a09e07f2072c08d04e103561089094814b1a0c13740a3867655ba040c9f51406075c4f24069814602040348ba5194230a40eb844b1a1101a60518081111201a45e0844b17a101a604080a3014a22240f182b901aa318c456806881ab02040519886814b102459d40a38102588c0f185f3095260b4588944f05ea484405186312cb203f430081df0f122e1c74186c50aae1d5c5c940a385722bc4a858ba481030ae457681e30dda01a617a901c80c33f941088fe8808f083c16f404582663ee2008d659058a1dfc3c5852f153e5c544d3971723120a240c984790af202a2007c48b0902104a003c3f500c622dc37f400389ea003c0c4800320b615fc0d6874500c2000c0088f35008a41540038439009e011c98440078006004479a804520aa013c023800700d20204030c00320b6415c03083ef20b9018603090590702488c00185fb20b502061c192a880d3000c007905b0afe018482c87d722b10116001800f20b615fc030905909ea0112023c3e7008d019e22c8295286d000e0078189000e3e5427a80031f7e39c4396916d0e8a1c14034827703560d74033882880d3003c0018fbf000e3e54069806120b211c40c4807309ea4792001c0691fda01dc0cb905d00c241640078471031201cc27a80030afa028c280934280d3001c7ca806120b2003c238818900e613d429a8ab7128647fc39a92f10e8209dc0d5835d00cf0a9c9d09044808f41740078189000e3e542be804180761f9a007c06120b2001c7ca905f20ba003c237847320ae418c308803b0fa21bfc39484ff02a5003e82e804120c6168c0209063001e414c0c3905d20be018482c8073000e3e54001803b0fa201a4380870504fa0a0c3868747208a2634023806703363cd42c28fed04a2416c3778da320a9011e0c380071f2a13d4008914325ca06ac11e904506ba425a020c00f20a6061c82e806120b201cc0038f950516011c79a804100d2001c7ca800f20a60a2c0c3905d20be018482c807307ea489482b8ff30ffd) (q (ReplayFast.packedGroup 6 0xbc408686e3002a025c3428699275620bc2f9809503b649443c2875b0546087c1358b08812f0dd40e49240812b04344ec80071c7207cc6844007827e3e62002d4bf022e0bc408685150dc604bc41783e70d3a0d74003823d012a00145248860812b52fc178810d0dc61a149a58015012e0994b134037841a3e0a003ca4907ce078c0408f8f1ede061418180071f1a161429587ed035d001e207809501363e2401b8f8b08de001a181c3e711fe2412135c1f3154509663178d08812f140c1048205040e09ac987801d012d0726017933b040a140a02bd4bf022e0bc40868515025e015c1818117025e1b8c4178515297e0bc40868057064a1a643428367069e0d34a6e8fc10392103c1ec8fa52696033a0e4d33b24825d7c2868679099214ec8c3903f28ca096420a847f229e43b202bd4bf0392078c02b83670a05015ea5f86e303c60724192882f0d320f9c178868527ee14c402b831d2f621c5c28194bf03c60bc41ae80ef25823e140668a4901023e3c7b78f8d030a23fc27e40578cf219dc16b82d52ebe10341ea85031f8a03bc02b4531a97e078c0e4832505e20c7c55497b101d619dc8d286e90a06512c31541c9841207247828aa88a2b045ca5f82f101e2508c45e44ed89924472201c33f021a0f94bd284c1262d0f4620180be86b30fd405f42e189c6043208fc55703b618bc1d082e0822f045c1ac811f07a10cd62cc85cf22a2188a09cc6710c55047e371931d297e0bc409c8fb30cca15b46cf856f13823bfc25880cd0196047cbe88ff9299219c4b0e8b2d062e550209cc9c10dc64c7405f94bf05e23bfc25683b7066a04e45199777147504e698e84ad1dfe02fc28f84ed1c0a372cb82813889db02fc28f83b72eee37940ed876107810cd65258e291bfe1d5419a81db07810f4608b86e30d321abc30789c106b21b8c34c86af0be652fc17892d51a1e295471c8e0b14ca076c07a8b3726e50d6665394bf05e22814371931d00be02fa09cd31d08720e6c77f84ad076e43ca08bc1170b7204be37186990c1e1aba08bc139297e0bc41ae85db29f617cc0f192d5025e2f446088c2913f2270408b4137858a1a543c5881b1f760bb42e284b9022a448a097d4bf0d5617cc178868503ae16e40978cef14222754276412f8b721a540f996c716421e143c388150eb61f8ca3a971f149e0a8c0978137209a24749b2411783e60b1434a81db0b2a03d4add96190eb21e3440e8785043e0bb417485c30b8a205413e811708ee0f444c482ae82730d644e085b90a621b8c34c86af297e0bc40a9813921c632840f18889201d04e663f81530d32326428a81390a81145605f84ad092a41b209cc5f3140a32842ca81390f710d6637186990d5e52fc1788a050a2a32648718fb306b232840f1856f11124cac46745158d32145450245418a7a322a1acc32d297e0bc41ac45158a3e145464580bf0a7b4e9426084f1081a138a298cf05277e22721d4c63b11010e4e1d483928a5f4ceca3d45258fa62952281c5bf042e08447c0450181723f7c50044f5a00e011a276cd0928ea343a271c4c113ad13461629717067655c41058b2489531b1497784a18f12323224ec5d724e1125e0ae8aa503c218d45f891ed0c49124e2ca865a890b0cbc0a744258b2a4a640ed85f929b510260ed82e3084a2ce43c343eb8a9a156cb7c43d78c5e155446343a59022076c4d843358a3e14646ff43159b3a011a166c5171e010a865d7801180220f5a023ca6d00232d4c59d8bb10d6e011c533801101e20a84a6a96f28487011c15094d5002203c459d82c70d76299c8b24047802203c459d82a117420b345a9824313ce011c3c4884b13362ebc0d48b71065a0a845d089e7035246545b8424385422e8459d801101e20b340828b9310e62ebc0f28b5316c21aec023877f0f0248cc3d3876b16e20cd45c191152de60d841218b28859b00440788b3b05422e841668b7117622d4ca6b833b0efe447c7f397e50ab2364a166c2a10c6a0ca4a208baf17620c5456f82cd281d0c561508635065251045d78011174204144f38803059b21043c0801101e20fac59d4011a8460a845c981e500222ebc56f8b53223221041668b87174a299c1d08408859b03f45d2401180221dac16680110dc62ec415081e517262cec5d089e701ea1454417931d174a17cc5d585950f7213b45c38dcf1651004653682cd00222eac3048b3b16e22ec45a98315174a2744a288b2880232e945c98b530b2a2ec41d2945116762dc446c8b2910be222400843a596762dc45c38a6707490faea6b8b52859b29b41f582a117422e4c05f851103ca2ec41508ba10ed62dc459d8699017e23640d38b53067612145cd84c92ad62d841a986dd059a15642a290e1153612b44e7811517063d7c4d382471651121619d8693058a1a0c2ad8e190ae25c5cab88b25092609249cb43eb97260a845d0868503ca2cec4f380f503522dc453686e317621adc59d913d0c5a0faa239c68f1be111c60c392e4841f57bc10740e5865e0392235c6311505119e31b8a4284d749c413543af865e0eba12dc32904b50f1e2ab83c688b70ca4449409b8196026a229c3ff213111462b58800888302ec65540498c96012221fc69b168910ee2cc916a8827145c73c44098d02452a202c6370a050fe64b893b087a7167c1e943b98b3218521d3c2110ea1) (ReplayFast.packedGroup 6 0x208407e8a7f2e9606a4151827f02ee37544c091c103e6298c00682e682ef0cbc21490a30b8d05a607e809b180a16640a980fd0c6e05a421e949126d2372c19d940f031e57646eb8559242d05a60f280fd02d24da4a5741698bee32020a9c0fd1bc104d607e809b1802307ca088f53072a0e84164410b8c020042047c63508ba118c04782f681370174045c23d00eb1a74034405980f201ec05b80b9270100de03a807b02420164a10903928464e9400a84c10d0e022c34d859921ee042c01b408ba74a048403a844d0096005ca1094232872182c2c6856f0bb22654185813480eb048431c9423002e012c0a98075011605a42b6856f018e2b1412a866f1556026a0b4c121274a115c2c64153824218e400a868708be453c090863908be005ca10903928464e94025801509821f6c988863902a60ee44478629046207a20a9c1f90cee4fb2090c2f52846005c02593a52ffe5a7c02f96a1071205dc090938502d2054c09a4169a776005405f8dd315c203c42f7980702d250fc16191650881054e1a98d8f04d1048653f81f9017e0d4c5e48268821314ac0f3405f87065a7a00bc4c109e204648d4801705f2072200bc1530d0e012c8d4810902320054260883909de053c31b81010772017c4a2869b02425e4c00b869e83930724025810902320054260883909de054c31b810107724cd409a84eb1356182cadc41c98d0e012c8d4810902320054260883909de054c0a7863702020ee402f88f700ba072402586870d3643dc090828505b2073420e4121802a1304343869b21ee042c16c405f8dce5f1413182c109ca048402f8a3c85830d4c17d80f1215e04fc05f8a051436101cb0080ad1425098e1a982fb0c6e363c13190af017e28145108a1b04d2101c5b19335066a42c2131c3531b1e04fc8574153898213bc0808119002a042441c91a90096098c9398153128a13f20a9c4c109de46a4080802d07065d7c339869b26ea04bc305850d08fe054a131c015004213f41c1975f0ce6255c924943e82334e948d4942309821a644eb838302020054084883900961a1c06f967106da13f478994b5137a0a12084d1a909821a1c03b97b128460424080816f02321a649d2850b0706037c01a8f130d92100a12cc0cd095a18e44424153861602fa08cd1a902a60be408c4153a846040403b810903c218dc8d497b10d0e4e942ee8153046608c416c8035067e0fe4b95932082a746a4bd894230bba23dc08080770212078400a863702de012c26092950c524bdcbd98f930a0e47b4012856f07590466a11810100ee04240f08687002a053c31b816f23525ec426086e702a64a543148fd925ee0acc7ed81190d36458c21f41538d0e00540a786e72846040403b810903c2012c921823106e20cfc12684ad00320e62085d1630b421012070d01704d9037e00a91751dfe012e21d91d7274a0ecc21d936f0a62012c0a9805d04b2508c078810b01c2037c47b941d270a2aec1ea425984b213042788101274a0ecc1d5936f0a56098c6e04259809614c421d88bb05822dd49b18ab31f6e09620a9c04b0a624e941d983ab08764dbc260863702a613c4080826307720b041188ab30c52121c8a98259a682220a0a9c04b11ee14c421d936f09821454a188a691e22054c070941d0b76096471e4515a74a14c41d983ab26de2c1428a825284b35a5428c962323c6094c0e982588a331494528937b0a85096628c94691646148429e95a704b1150e8f188f08a834a3413a404b8a82158402585428ac3150429885610097005431b9423274a0ecc1d5843b26de04041dc8263058208c455985030c52121c8a997c500964a522b0ca7f1619150ea11843b0a624dbc582885b04a515062988177802a1a1c0bb453da302337cb4980ac8a634e9421d84c1000a1a64a1189d7081a0bcc35943d588821f1c1ea443b88764e92295c0330a05146636288f10f122ba4b2b8a4c8a0718dc2d085028877508c07f83ab098237349b78263155614648b342638c6e00ac03c80b7117610ec13145198c6e0eac8d4936f002a1a1c1188ab30c52098c21985ad0d362d5228ac63703ce0714281c23104c513f601a8f9f30a5100ea5a8fd887ab1de48b243c18c1e21721dac5ef017d0eb62b38fa0867f18dc17b862900f200d41da833f075a4f2217bc07b05ed0e6631b86e70c8e2c4437986132195098e31282630c510c3618680be86db00d4a63810a869b0db405f4303911230a2180d379017d0bc609f8fe285c3015420a41ef8b2a17e40f7426b9cc61b4a132c69b238d0726b1589aa83732b749db41af837e2b020a9c53b30825894278412f9f4a0c72094d731277e09b208bcb1f2cb1026e20182e0812b5364ad5405787321d9a002c047022e2a3c00280570dc61a5c3578609017e52fc178805f149d015e0028117297e0bc434b86e30d5e182434280570982508c27198410b92607a02bc057017e0e745754057a97e0bc405f89db03b62bac28c83c0806f5e247cf82d8800f076c2fc8996800b04bca5f82f10dc61a64417853d297e0bc400297b100ae045c08685150d321a149d5809503c6140c1b392a51f0e04a401780d12052001c01b81b90eee08347bc4095800a145408b80570129001e7bd8f91000e0c0450d4095957252fc178810d0d0a1a649d58095140a001c0a98a8c812f054c6534095a97e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c30f8009065e01bc036815f2f9e055c7928f2902fa3c7436a80f102b5055e1978fd715660024035815702fe00d402882be82bf01041c791512bee054602080090d32057c061819b033e2bec2d4815082bf0104013800913e61a643428afb237e519c29f802f0cf615d40368073018a1234244859902be26fa013c171004e05642d4402782e216a40b88027062e4eb4a7f402787ee05c4013823729fe0a4c5f9402782ba00240b88685129e009cad6928f00a653d2013c06b02ba2d0c013844d04b22aba013c63500d6009c22f4171801201b4039817100e208cc7a1417184660104004907902b205c49d68aae82e30fec5f9861b1529057e7b182031e710106004832f008205840bd4041823201020adc9610392247a020c04100120cbc0b8815b02be18e4197806b00e601b403884312a062dac22f8f43053203a41188b4304ea286415d417180de01b40388f1b2f9e3c740b6c16d12d50106004832f00de01b4038896b00823c6cbe7816d1e3901064b5800900e601b4038815b00823d0ca068f5d02db272c19b895880833f6c9e693630992002431b815f023201ac020816d0462188416c8a1c82db0cbc139947b02fd01062a284350c6e0cbc342817f0206171c2a082311566454c13986971e2500a64b089a313324fbc3fc879d2a92247a004c00900de01cc4d4896b1396267c89a855b0fee219c01440098012272c4b5806f00e22d944ac94290f3a21a49ff855922c224fa004c041001205844b58959139601bc03894290f3a21a49e6855900533f9c49f4009801226a4037807300e225ac4e58959133e00a4a14400980820024364808d02ba03ae1dc81f8808301040048fdb0d92023404980eb2ef6171c21983b903862872075cfdb012603ac7ed815382da454434286992182143c1c880c31ffd03ae049852b011a01ac0ae8c0b0069010600486c902de024c035806f00e202740208965135a51a44d28d470d6e19fca14879d0d8a079404fc15309e10276043808d01262d940ac815d04663f040d5852b0772277a020c06b00123f6c4e786c9011a024c04e8041139e1b241e983850829027600489cf1e1a0274018859f086a0e2c8df809f0c3e03ac307830c81d757d435683b4813f4a4c910409d80d600247ed89cf0d92023404980418082488404e85c7144a10da04ec0870126140c559815b08662cd48a94041811a0cbc342823104a208b431080352c4244a4075867b0d4e1a5c3548209306a28f487040098d0a1212000d0e3031a3d840208255013a12ac6fb86e10aee163ca83800902de0f9c0008b2d006654ac03680710c32185c8cd8f2b0fc23d1c10288551e650006000809f00e601b43f38f66801301ac370858f0956541c0cd8f450da20024039807102fe368ca1b801b003e2cb49dd82b1046e3e6c84487252109010612a809d2c263d84020817104ce0ca47e7816c80830ca46fb83e70aee098c0ba8da3286e007c0208fcf0e7d010604f806f00e640040208f7c84cf050c524888684c726fc037806d00e23c6c57d84490c3e3c6479485c10b7a3c7c2078f2684ab1b84a75809d813a24620a2c89511f902769a385f3028a584c04e86e100da01c412a84390aae3bfc4c888e912ee0e6c3b9425593121b84342894f11e609544ac414586525fcc2ac806f00e2051447388e511f2238c34997a0828b01bc03881451296248c4b096ff118509560378071028b57740eb8144839b18dc11984cc8393507caa4418d800a2712006c69d00ba03f409a8121013630840c6809b026a00340e48809138d07262ac8a7f039249ec5118bfa839315542ff834a831b026c07e8c05026a05de07e805d0d3a04820b4c2330c6e261c54c91ed0c4d054e26384c3098a14ac1d78034826b003407e81e5026a37fc99981691b2a51a40a9416981fa04d46ff800d2666079431789c702a717fc1664135801a05a40a9800d138e05a4289813503ca03f453f805d013617fc133839d0d4a197c25d8f011082212c31688110f2e1eb42d981d319c6375c6028b65065e593c6984169801a03f40b48d9119b6147488c884119b631d414a8b7e82d305dc2ff816882ef00344e3416983ca0d2a09ac00d00ba04d46b980fd00ba35ac0a9d74f10f904d6006805d0d3a355c0f280fd1aca4b4c6ff8d590c5e17fc780400d801a18bc09a81e502a6042c66b41539a2e38440f2862f07424db437c413582a600343178a7f013646a400b93a523ba04d41ca8f53035227da0a9c00d0c5e017453f809b02a6005c9d291dd072a3d4c5f5415380ba363402e8d7303ca0034317805d231a35f2006c05d01fa29fc04d800d1ada35945f28cc300963584289940f107e447c0a98d1d276a4584bf285591ac6485c6b485f512522da20a9c637065e2d946b1855b031e19dc545400d81fa29fc04d8153001a46a400b81a913d900360a983e701fa026c0f28169001a33946f5964110821e0464092991711003602e8a7f01fa30140068dc919b617d4b20833b1082576c3cb85590ab6370c5b293ff120634b2006c0fd14fe0174289940f108220fc3f8911f001a338449685f502ee3374c238fb1096e1a2431f818d128d05dea07884b0f5a2d949da8cb306aa576493a863b0ab20a8c5598176801b5b8c2898aa70c762acca07883f223e3f9c2af85591092202cac4833b2fca212c3d6878b108e) (q (ReplayFast.packedGroup 6 0x10c771838b010a18f472240858516030c3a6816d0872201421b852d0ae61594779407f831e003412682b3047a3b2c1b38ed1030e021433486cd1f6e1194981820901de24dc7538e5b1d2a0a1c021815b0e1a01fa126c68510e9063e342982d30d100360c7808530e609340068e470cd21b34bd986870d8e1a14a7788410fba11047058a6b2d9237a405f8283124e3882126ce39031f1a14c16818f0cd21b34bd9930304123a9c68481f31749063e33486cd2f66199c33585f5031e3bd4327944b25d1063e33486cd2f664c0c0c786870d0a590442085f5088221b41268c10831f1b34334863b0c4617d434686cf0d8e1a1c0c784391afe0e840d88ed904460e1492a418f8bea53f42fa86cd0cd25ecc981818f049b093474a86850882076c023418f8fba17d436686690d8e1a14220886d1866301492f82831836063c4938c2129d602fa042c6690d9a0212005c55b00150c2e41386c510c60632096c67f0c625a2a06bc67f0d8a1e2441388630f1a1a442ca8f372c1e535cbca80d70c7e18f4096817c804f1b0c01381db2b150c1ebbc8c9885f712ec2ad858710fd0bde197892a859b091c15542c985724072160c07900f64e2215dc2d51c550ac609a81e5136d026e608809b1c09090e28b8242855f5d0c608429983a610a214ac93d0d7a1092149c047261a5aa4847406fa02601bc57f8f48850b07cc02341fd83c607f2134d7411c51099e14985e084c7508c89042598d3a26ba12acc4503e62cf20c6d60f1fce11e419d82c50f5a1e2437d83612cae46240c4818c84a30ca45a0424b83be0282122c57d21cd057e0c3827d08e21d1c0af42438a3a37fa000c00126a108c6000913a842700049a140a9800202a20fdc001269d072600091ee83570004957418d800221aa0bec0010b2d05d6000849a82e300048f2416d80021c820afc00125e1056e000871882af00048e0415580020aba0a9cc9b1a8d05469c78a0b09023c2c562411f8742076c317811f0cc2198c2da9603078d04a69388128828b2b946c640fb9f6e2804b2e40a3a9f20f743e48fde814318c442c409f81ea2c2a039c241048e4052038c071048a091c75440719cf6090473e406fa0261dd4122901c80db4b64a3d406b87de02fa020c47f258d009e2fc9642802303c407d400b82461f7c40394028003000400889cb0002055c0138841127e1a3c3508601059626fc2cc800b10c61e9cb0781fb0c764fec477400b92b224640388157127e44543cc9193000246bc01388410d1e1a843c697fd0426002c05080412c8259648bd404180e200040ab893f004e210434786a1235e1e34bfe821311a1009e02081d3031a01ac1fd8fc102a600040368253011a05440ab835d16ca14ac15183270466009c31d829327ae19dc0fc8f931262028c4cc406d82ae0d7449d406b8f2e055c037806b028a2402035c04103a6054c0c687970f020004035954912a2248ca6b80f102b603f404f8a7e80830104036818d0f0200040ab835d064e01cc47e892d05ba24e4161898f14f62ba2039c78100e605d4000965702aa29fc4884155802e0632036c0730002055403680fd132105563c0800114fe057a036c041031a08cc3c0815706ba000434e806d00e2024c1188a7305f63cf20a8c18d00021a3c44d8017126101063cb878102ae01bc020824280e706343e6815706ba01cc0a8815516ca228c0b888aa82ab05443e6879702b605c40b6415183920632039c07300de1fc49f784d30f020544b2b893282a7134c0c6815706ba05f40aa893b02a505f6039806f0fe24fbc0c687cd0f2e055c1ae800104a605f40b881aa831b0634479891903be26d20c6c76d00da01c40c6824b0c6226d20c6c7810319090e4809657124508c6000800d02bd059631a842b02ca188a0e4c8d70f2e000407e815a835726045b2816d929a5524483415582ae0d7421888d7035605b404980bd065e055423393a0835702ec000418d91be595c471417d82ae0d740008253133a2d940ad41759216595c498402782ae0d7431b823317e62d9401341578002055c4b5417180e601b4317942c82db1e5caa4889e82bf24e4b2b891082b72444aa4895482a71fc43cb806f00e605440ad954902a5056e3f8879712a255240a8415780ba26d20a9d3ef12a50546037807312164fbc4864119821a1a1cc0f40df8f2a49d2020d549028900a637080de804f4e6ca3940098cfe32da000c8b1138a0634000896b0012009c4d688ed126a326419d82c5146e2332013c00912d6009c02088eb1266243401482c5146e232a020c93f13960cec0378073226a4974bf2402992660cec4d14027804e0024228896b00d601040f289a9005223ca020c161273a0ca4261845b10722dd445a40298052272c48c89890d6e1a0c3198834805301cc03687cf139624fc48c898906761a4c3418633088e1b6a013c00911e6256401389cb12d601bc03883070f2e1e9c8398242804f009c014833b0682252a014c925066e248a013c00911f225840378071123e2d6446e4009865e0024039806d0052009c0388f432f9e05b47ae402982a2009c0208119018a030c2438357005210ac0a941198232009c1a9806d001201c4013816d1e7d046634c80270082187c3428157281a00a4a338fff238900a60a8802700820024037807300da3c947948f1d0daa0464014415782a2) (ReplayFast.packedGroup 6 0x214036800d081e102c75e8e950102085c03cc0650dfe1c0439491f90e1a620c753816705363a540068ebd00f2032c9828e5a80f301e49cc8f071ce60bc49948e7480a703ec1f3806d00a6102c040840f1d2a003475e821700ca1c1c3be85b9010a1b3c36386cd0362088c08e800d1d7a085c7828ea704f661a41ae82ab059a08f4c1d8e5a80a703ec1f3806d001a1b3c36386cd03563af474a84191dc6085c01e81b1162e088c7738053050506ae2dc988e831f11fc28240fb80da1a143098e951dde03ec12341878bc63fc401983e482b7003475a98831d3d021604285b900da063c0d583e702b63a54744841101023a1c126868500c604ac17c8e8082b706ac1f3818f001a1b3c3638685007a056c75a8ecf042e0194383877d06ea061a0adc1ab04de10440ad8ed084df00f4042818f035609ac1f385b9001a10641378eb3042e019437f87b523f2620c74e85d1318e3b6a137c03d07ce16e4006837d04de0a2c1068e990ba21bac75f428b807a0f9c2dc800d04fa1bfc3da91f9079606d423b8e990ba23afa13ec3e70fa109be1be803d07ce16e410b80650dfe1ed41e6426b87ce16e40068eef1d763b7c208803d042e3b54032837d0dfe1ed48fc83cb08ee3bc42e88ea5036b06d4aa341ab831e01b434280bf0356128c0368247817e003436786850d0e1b341ff83f51da63ad41db8457042e10e413a8e53048e213409582ee83573a241fa8e90831f02140c786853119063e77783dd01f71b3c36386cd017e03ec13580530362088a0b3c1671d5d05be10b84230b110216006988f1d7a01b474a82171da205bc76c80810d9e1b1c3428375010a1c1c3be8187a60e08f4034408580ca114c042416f8d0a45240b784110c1505be0368e951da23b8c0adc03d001a3af410b827d030e056c2378ee73136483472d415b82b606aa036c18f00d9056e1fa8eee823b19a436689ef0c4501b60368685305a01b414583dd0be61062068c5b9305901b614583e702b6003436786c70d0e1b34137840f30f63af401f82fd0446612c75399090dfe1c04383870d0efa0344036823d23e503460068ebd30963a9c13d821101a20d7495e82aa81a31ca40068ebd028239ccc258ea7042204ac15b8ed1030a1a1c08e932901a239d4853816f28b2396c7878eae85fb0a2c137840f312109be145826f08310ad600686cf0d9a0a5e0df973105233c8c0f1426f85161a14335860d04de045438e426f8d0a056c30685b903c608f499d94cf001a19a433386cf0d8e1a1c366826f0a5e612c9f190a7052204ac2f88e690a820704a7f8e6b09020e9c06584b30b1e0d7c7b88e6e84df1a140ad860d0b72078c11e800d0d9e1b1c36682971cc20bd417c835d02560dd41d3826f1cbd0a5e342815b05f21a140ad860d0b7204ac0f1823d001a1b3c36386850d9a0bd41ae837504de06c475283a71d750a4634381410a5d0a2e51480bf01f60212143c68516210a0e3438385089a0efa0adc15b031e3b0a135c68708164a7a0c7c055001a1b3c34386cd03c628640f383bf08ae15020adc00d0d0a3ac401f815b1d96184c306840f07ce16e47628ec7031e000cc84824d8dfe1ed489b418f8d9e1b1c3668b3130963b341358477027a4f4a0adc00d1d62087402340fb880e0ffc76c40859daa10047774081807e00f4743407f8bda60b2021c1df30f10036040812b0086078c0ad807f001a1a14343866b01f604d437682571692017492f8abd107e021488f83e707ba597490c855903ca274c41995b10a265a0c1a2834708da4b3c76f4135826a3a0207dc00d0d0a17cc588824d21e25bd2042c685017e184c58885171ddd020602181e300fe1a1434382f91d021bb4040805d157a146c7634043810a01fc006866b0086030c52f965c80870214021807f056a0acc459800d0d9e1b1c342866b1f6e46ac17c8a5906e64e640998e6c810b01fc15a88b3001a1a143098b111d960be407d8fb7024e61d425a818f07c202120c7ca71017d03ee00686670d9a32c2021c07f056a22cc00686670d0a1b3402e818f0032010c07d8613050632c47db42838d0a184c05f868730ea090c77740fb80fe003436786c70d0a19ac1ee80fb23560be4924837281f701fc15a805d056622cc34286871f9a03ec17c8a471d8d03ee03f82b5031e0064459805d01f65cc44de8b0280871a1433585f3162209342169731235626f417c8042831f01fc02e815b001a19a4336868503a627748e498670c7609341aa818f06663104554834118a5093633486850be653e4588418f80ba19b41aa978106662aa42258cb882b701fc0ad805d1c7d056e3428e4481f701fc00686690cce19ac8d580fa826b1a143358e950c261c740a098a2821b112c6524085817e1a1c60992eb028501fe08680850d9a1b3c342800d0cd219ac14893a126020984c33807f1f6a5972086c68505ea3b0404286cd0d9e4afc94986690cda1b1c34397b30c8a5fec9808d8f1792098409a8cd300fd0216949868505ea078c7408ad304ae4eb4114833b1d8101fe3428069047a1a1c05f861316223b2c7768e5b05fa0ff4567812b1db22c9c14b884c801b1a14306800c80871b3c36386870d9a545c086826a801b1a14c16818f1d960d9c76881870d0a003472086690d9a093411e82b300fe030c8a99303140e3bd410480ef126e3a9c72d8e950b82))) (q (ReplayFast.packedGroup 6 0x2a467a40d981b204c40eb8b4b01ae1b8452280db1c4904c606b86e1148a03d471282e3049e33e207dc24f2cb1036607d80d8823b147c05f40fb86fe035a06dc24f2c29036606c8e2515e633e400b80a881a728dc02340a983ca0b1419d80a9035228d407d878d0f4e218cbca918906c23f9c13d855d0afa05f406d80d32b9503ee19d86b70d062bcc3c08797104e595ca6b862d03a603cc07d8361054609244f8832f04da593c1198a1a81f7069c16287a90f4a1eac3c7911f10165e548c4960f1fce3064ac4828902e102a66ff8a3f2c2a03d43bf8857223e583c7f38289031211e405440d993e206a460b40d79c46011c70e80fd057a3a3c64940d18c5e1adc97784a100110216349834122c220ec36c80d905d5020e31894f681030e7405f407f81ae0c2a03ec67f0c5e00248a2900522d21bec3308af480f31684017823905aa0aec0f5963880e3618c2cc8a4080db190c3d1816c80cb29fc581403b97921a742208d4d0f8e022c61486371a12361401d85b9305d010e0c4815680771a2c71c8599008601949ae858b232e1e643ce878f10d251dc23986d9236a09ec09880d30075019611086250c7657f43208efa80871a2cab78c65235e55c423c81b70ed100f6b989862807711e40be400d8d0a0a840218065007a00ec03680710d9a003436781e31e4600741388a1926761a14343821d04223a8c753861300f204ac2978e5f027a3a9203cc3e71d4e16e403c8e9d2fe21bfc3da896307ba3a7a03cc687024a626cc4f8e9f1d42024c95b81110f7e01f472f407180861b3400686cf007a01b40f18f23003a09c450c933b00ca16e401d86850d0e3ae474c8eb1042a3af430983e700f23acc61f989b313e3aec75b809300e24adc08887bf1cc201f6384929a80f316e4006868507ba3ad423497f927a501c60068687025604f42978e60808700ec006807103c60704943823d03ce015402880431d7239447598e6108860ff44b6813d1d75010e02180710382079c028805503c608f49438065007a00ec342821d04223a8c7268e9d1cbe3a9c9db844307fa1c5456e896d0fb23a7c09e84990b9e3bc2038c685007a0a84036c06d042e084473b406d801a39f41068e9880cb00f400686850c1a60b475e8ea704220a8201ec00d0d9e1a14366803d0c1a60b41048ebd00ca01b474a826d042e2ca2036c00d0d9e1b340df829080cb08f40f1800d1d7a3a5411f8eae80a71104023888902c500f60298065007a01b40f18685008e085c740813505f1019603680530bae011c10b82b51d2900f6036803d008e085c15a8e88807b01b402985b90076003436786cd00f217447768a71017e105c0ff82751d2a626c01e806500e23b9a03cc03b0cd2199c34285e70c26105400686cf0d9a07fc9484071a5be4ada036c0530076003436786cd1d7a3ae42eb8eb500da4a44006803b0b72014c75e85d71d6a174475f8eb900e239440368e7d0cd21a1436680690dda006421c80791d66626c311407992c6488c3eb83e880e3003475e8eb900da39f401e83f30d9e1a14366807d04ea01a43768019087201e4b98807080f3020c1f1870e80db003434281ff035e078c7598e51047a06e2029c00d0d9e1b3414b800d00a61a1473e821b0541014e10e80428077020401d80530be610641ee807e80871a14150403b80da00ec03c80431dc901e60068ebb1d221b3c366989b089a03ec13a8e5904a6056a021c0810076003475d806d1d2200f42058edf00a64f842dc807e80770204205804302ce01b40b780530102102c343811d25fe010c03c808507ce236c01d803d00ca034438287471cca032c343979102561c6c4978ecf16563b8201dc0cb081602141f388db0d0e3a2423780d100763974bc8812b3056057c3828e850e8e2cac4978e9282df010c03680530102102c0b3816f1d12392c01c80d082df0f9c01e80650e021c3406893051ca5034634280d127c1059e0368053001a1a1475a8e7d043600f406893de823b010c03680530102102c1f3800d0872115c08e8eb51cfa086c7d5411d843a04747448e4b00722c5a08ec03d00ca1bfc38087af0e1a1624729846f07021082021c08107ce01b400680430872113422b8e8b1d6e05bc72a404380da014c040840b00f202141f388db001a1a1c02180cb3136013c76e8e8b1d6e0efc01e806506f61bfc38287b50e8e175477484810966031c2bb81812631010e036805301020f9c00686cf0d0a1b3413a811d04a6059c73e8a91008629da0b3c053043a01b4129868514dd056e3428914823b003407d8e8b1d6e395410c931324fa4c1207dc6cf0d0e0e1492a817e810b17cc3348667053a179cc394081850e014a03fd87300a501e602985f30cd2199c342807e80a7199c335805308fa063a029c0fb00da1a140298eef1d22103c135860c80a703ec042806d00a6047403c84110102059c1f387d10dfe1ed48fc81ab07ce00340ad8eb51d323acc1be820d0369056e1f382173106056c89b8e9c82cf01b407d808500a6047403c84110102059c0e3920282cf059c37f827c80cb085c0324167801a1b3c366826d08220f9c3da81ab02ce3aac89b8eac83570f9c74491371d0d059e3da83e7001a059c75a91371d65059e1f38685042e09e411f80650e0e1df4155835d00d101e61f3800d1d7a3a5410b803d00f1047602980fb07ce) (q (ReplayFast.packedGroup 6 0x2d2403440bba4be21043cb87812f020044589407f80ae38fa03ac8c1004d017631b826d04ee09ca02bc05702ee01d202bc10b00ae01d402e80fd047a5d746718def1ad61a8419d8841107e0d54aed87970f1611e403f8d31112a5ff488a81830f2501fe03f80ba80af29fc03a863700b219f43178231042a009c35c85510456042c9318056846308ac118805d198a042c02e8d730cfa015c420883f1096210c3cb911f0f5a23ec1b080270546384453f80750c6e1a2c19e95a905a6156414c42319a7208ae31783a10aae042c32841a9865a06a2113c545004d01d602e8074844718bc5c8418d9a0e327c6c1818d1c7504360868d0c843b1adc2a6855b0ae2214432a87ef106103ae0ae823301d607e431380e50b3259fa10dc68310a108560b0823316ca4e1c93988771f49037e06f97c281eb18e407a42139596009a0b5cc29178205ac5ef420d945a105405f41558d26076c2fc81f30b86467410f827f0c7a0d1c0aa4011a49e49440e98010801b00342b140e1801a03820fac00d055907c6006848483af00342e941bb801a5daa0dcc00d14b906de00681f0829f00340a741b5801a10fa0d8c00d0bbd06be00692528357003499141a9801a4c7a0d3c00d06c506560068dfc832700344a7418f801a3be20b8c00d06c905be006875282cf0034b314163801a60720afc00d0621056e0069850827b003489f4135801a262a091c00d130503ee0068f9c81ef0034a9940f5801a139a079c00d2375036e006953481af0034a5a40ad801a523a04dc00d22c5022e00686d2810b003433d4057a4be22e4350400180ae019400080171851015e02b808a80ff112c55f86f68003015c05f807f00ca04ac04d8d73199231846c38517058a04c47d78841107e03cc07b87810f2e1f743c580851792348ca3b95d91a4e52f414481bb0ab2064c00040858a2e04c441f911f10821f746c386b70cfa02145f484131ace1144013854f284a209a000c63b015a21fc1cb8000815b009c1138f170826359a04dc12b013631046528c870676145cb2f95d91a4e21044258559031211e43cb87ad2e9609fc109855b004e50049ff887b18a5026e04d8074813f11e4109409b847a18dc197809b179203ec0988841107e212c3c08797223e1e2c3d691e106c2074c151826d04424d7465c8d4f0d1e0634a3b95d9233a07d4118409b81f608f40988841107e212c88f878b0f5a02146758e090d1e0b14bca818d2e96583c7f3833b2312064c8ce81f50c7a055a042c7dd16ca27a401382330c6e12ec2a78cd10246379c66f8a57109e4be203fc057017e448405d8131107e1e2c4208781026a0214345809b047a01fc098884b0f5a20fc3c5911f10821e0450791f7143e3f9cb2b94772e9609ec10582308137021434586b7026221043c0813510961eb441f911f0136283c8fb8a3913ea287c7f3965706c2349c0c48249054a11e436f821281371a2c098883f0f1621043c0807f80fe35cc8938cea80ff04c44208781060a027cb0a8cb90aae33a42288cde80af02fc0ca805701ae02b402e807f010b3434529912d1c1101fe006805d224204c442087810fba04d419686b70d1601fc51c89f5082628c49a696ad03ca1b9498f407f8d1601748908085004e1a8c03f408580ba04c44208781026a20fc3c5911f0f2e14b404d857701b633ac1628faf010a03c4ab58d3681b703d406d4135aa2e535c550409b80ba04c442081e5013e026a056c0d7032a017434e80bf026a148c1318a0f01e20c040564135832a45cc4be4131a81e357206bc05d01ae2c0a07dc5171c09036e34e8faf1455035e8d4805701ae065434e80bf16221a74515800d00ba036492f88410f2e0cb422580ad157a03c428b817902fe053441d80db1bfa116433240db957a497c42087f10fba1adc15889d3289214e4228802681b33434114844a81af2d2402bc05700ba2c0a02bc0a9032a017405f80d91a1a38b45d4851d223621043c080570126035c84081e51c1251442d4812301e2009c92881611a9d015e05f8ba91c5a446c42087dd0f02181428e868f0032379c0e988d32c32015c6a780f1235255ac07d8e0881b302a402e869d01b2036c17c962b002e02fc1db84ad2935036e8d480a901b2036a07dccd1004d036e1db869d017e12b43098c1281b3003405f80a9047a0d7434e86390126035c0958e0728a2090c5888613227e03643798369028253fcb98822a81b33d6c01c8b7927cd035e054805d0d3a58ac588861304b1015e6f39691017e294c02b80171c1102a6006977280ff01747024027804e001406b40279af6324c09880271c3a389467c80a915e6036403f80db235203ec15740db9c3a389467c802701b201fc06d80a88263009c06b8e1d1c4a33e405486e101b201fc06dc0db03c903663188c1a804f035c70e8e2519f202a45798131004e04d406c833b058a04ac2bb97f3049e1564b2b92992ae2264c59287cb23d6620a013c13101ae38747128cf906761a4c16280a90d062bcc2ca8027026a04f4bf9824f23521564a6b882d09b237d209ec1e527fa45045b641358dc20362098ccf91c3a389403f8e1d0c5e2bcc1978cf901520d746eb89a11706350411985a90612125a03fc6b70d0601fa06dd1a915e503668d481e4815329140d48cf90152389406b8e170dc2093c45040a9815203646fa40a99c4a) (ReplayFast.packedGroup 6 0x2360b883290c92067404680a9004250fc45a86732705067612680c1018606742d4826706722a62133c32902e219240548021006600c40da864f1e610236265817101520084194817b011a44a427e424d865205ec0b880a9004202341268065004e09ec27e424d82e20736054899482e305c40b0832904662a640f8831f00f60a1c0e686e682e3057c35b80010cfe0ca40b8824d0466507418f867706664fec0b782350c760faa126c5a902e305c40b7421d952609220b8c4410a9a057c0a686b702e208d410e8bf30c76093210ec171046a057c0a680010cfe0ccc10e400b8a9a0a74005424dae36086a072c0e51e6105c611986370126064ca7f86e702e209b211fc161052d083e9b7863929a214cc197820f12b6079a107c18f0dc618e4049832f05aa08bc2a08025279e4eb20cdc1f916c6110207ac0c3016602e42414007800e03d4c1682490002007c118819a800f000411a80470492007c00384408337165404f976f088103be08482de8083165411f8492803f007c002818c803f3ecc078801b865a05e40cd97d10dca097433280cb0082099c126837501de065472784590036007c596827d0532083c33b862a849b5f4433280cb0dca09741968179033602a44a28fa5049a1294a1b801b32210936be8866501961b9412e84b108b206520bbc24d02ed0b3633f84a8859700040ed8440858f343c15ec0470bf2342215bc47b0671089e0eb822680c70f9c031421f87ce087a15ac3e707910ace1f383ce817f0f1405f42b187da02fa157c3fd017d0ab630180be85570e7c05f42a5880202fa150c407017d0a7628880be853714b42ba42998a5a46fa013c547004d0a5e2a480268523152c013428b8862009a143c433004d0a0e21a802684fb159c013416182c2009a13dc4cf004d075e2648026815b02b40eb412f864a04ba13cc6e11dfd019e3688066835b1a548ce402d805a06b20c3c48b030d09de34d8350808301dc0204275898a46820dacfdf036909ce2c08a9c84e30c9c53d426f8b3e0e4a136d3f708c1090635d8ef681231564048423f8d865dba039c24100e63d0411f8f4a80e701cc3b7426b873602fa134cc991a8e274c4894263966602fa084c2c7058a0422120d0151e5e09048104259892a02fa0d6c033035900060008e3c84ab000412a425780022a5a0fec00103f9094e0008a5883b300040ec424d80022352124c0011c81091e000974484870004323423580024e12118c00126bd08ae0008d8e843f000429442158002149a0fcc0011b1507ae0008dec831b00045864183800233c20bbc001186905be0008e3282cf0004681415f80023912098c0011c6d04360008e12821700046a84109800232f207ec001195d03660008e0e8177000468a409f800230c203cc3df084e5e12032d77b004d015e13f809e803315f4b8b400181b201e400c80650002015c34e982d1c7e353405d844081b3015c00c806500f20cbc000869d305a38fc6a684411b0a53bc19b8235108101e6000805700f2329483480d880f3000402b8e3901fa01e400c804700ae0b2c4948841222e314a07ec0190002011c02b8c411972095c68385fd2f0103860f98d1680330194000869d01c2183407c80fd0572078c03280470032064c1b7978681fb000403280f90d3a1834070804703c6401a07cd731040a3c1401240e1846618dc0328001008e1a74c16860d00b20854a7788470eb6038457380f929fe039408440f983a608cc11e82a30566097c10f8b3f06ce1c4c83f40e18d3a0004c16805729de20fc88f884b0c1a18dc03283290252011c17a818d28263422048c55b00e901e602b8c2880770aa46654001800200ec07e400180ae000401d869d00f21294332806880f3015c000936f04d201e431a803b0d36015c00083dd138618ec098883f223e38fc02b886f1a4e156497188c1308e009a03fc63506b60b94128407980761a74034809100fe01e2048c599058202c40608237089d01fe02b80010c6a05bc192859912d210c424781eb242e1d9434d815e80f301940c98057000218d40b7832526de166416085af00f2291c35f8cf704a20de424f836b0112033a03cc05700024dbc01386350262210442487dd0fe2202c71f8e2905f6381201dc03b11321934119859903f22b0c19395a50c6e015c000869b07ba01e4085904f05ae0b54070807f2956024417081e68123006402e407f87ba1a6c90d871d0e625d7c093947880f3166401d81f9064e569402b8001085e01e404880f51f3e29ea03cc03b0466569434e8079027a024ca7f86e706d6118203cc03b11ae009c2cc80570002226431d832700f201fca7c85f3160e57242ad8e288077015c00083dd0d3600ec07c80f526de166471f8e29021a381489285132e620ea4693410d9a9a0d0468440f9807603e400c80570002166434e869b09920f7404d808500fe34acc3385f30c7604342ac95c91c7d04362cc869b099202141ee8a150a1d03e601d801900ae000419586370b321a74013852b00fe1a6c1ee94f930ce17cc31d864b021a4494ae483330ab2156c6a286e501f25f8c314410d80ae000401d85990a5601fca7c85f30032074c086407f8b325cc4900864d110100ee02b8bc902ce18ec03f803b06a9059e34d859911025cc402b800107ba17c2085c085158607e41c7832703f208cc0b340fd8d3a)))) (q (q (ReplayFast.packedGroup 6 0xde26084f1008a00b450c94cf0052012c3098fe1038a070c0e08e1b069a5a7c31c862502a2098a003c04b008a00a42609423006e001c34d8162808b00a4022801703190116014809f088208c400084c100ba0e5427980f12ede1654022824880bb027c22081170175011634d8029005a0114248805d0cca1104121823100021304436976f00be218c2c9818d1c36004c19685832a9e06a431a82d902ce351c09894b70682213a02fc1df01421964bb7405d8052012c0908015006e1b9c55a404b809600a411897110002004c12384410f3e042a022c04b00ba0114014802d002e46a40329761274a06dc22b8201065a094c009817f2656609c46781a700be0692032c029002e01a202ec029088200a49d28395284603c40168db900ba00040c691a90026099407780950491011601480450596011a022c02d0052011202fc1d9000205dc0ef8257068203f202ec0290469016680191110a6a4412016c02d23ba012e014818c805b00a4025860d305a00a403c91a9031900a6a1186990052138c02c800509826104179885d02c6183c2e485d70232005c15c83148053017c014805f002a03fc08384c127fa016434c800500d6430c02e960916f64e3409394c50d92058c03293a5005a1e847d38f0d053d00b67ef80150d3213049e581f501f600b468c405d89821a64002805f00d6430c1f08fe101fe041c7ef801502c6035c02e406b820e13049fe80590d3201ac01697db271a0f02035c0590d3225e41e0405f80be011a032c0c501b61402030d01906b201ca02fc1e301fe041c26093fd0256016434c800509a6017c2bb86e113721dc49d2987104f2163c0a0802d0ab215b413e850b0b220ae4307981312fe11548269613042a0cc43f480fb0e8a01845698229176622fc26888e080c3442c030405f83c603fc26093fd00b203c434c80711fa201ac03d805f200e036c0798979016e07a202fc0f109824ff47e881e300e201ac03d86990282142c02c860f0bae413402f83d100c901ee0f1800510ba40742f982a915e24e947f58c6280e3001415c406b83c603fc02c8699098201ac032805f01b603cc05b81e91b2d017e02c86990982401c6ce81410d5a14242858489015a4e9424484c127fa0164002805f089a1154100808b0f420c3c198406b83c601ac8268585184101ae08384c127fa016434c812301b603cc05b8fe104ee0f849c6902b00d64242032c4c100b21a64816903b2046050415082110a1640f4146900c80b31a6402c84c100ca46f44178141114e142a032c04b0d32078c00282b9098201945f0812306290196025869900b2078c00282b909821ab40a0871d024613d202cc699000a138c9d2840d2d09014e0a994cd060d0116309903c806302ec02380a50881006e01780330b420162009c0a906520114009816101ca0aeca6486491be5004e046801b00a6166402291a9065201ecb9880130062019436492ed003a00cc1df90672de218ac19c82b707b50196b98869b0b3201c4314864d0c96413c06d401380365cc435c859900420004318867f0c6a4e2400980d9083e0534032407b811a006c0298599008a46a40f281e300421f0403d86350d7e0b040098fa903560c64552407b8b32000401894f90be61ae412584408063090c588803080a7006c04680f9049201148d481e500a6078c0008021305a183474b90110926095203cc2f903f9011600d808d00f218d400997b104a60be4022407985f2023403c826500f6475c6dc407b811a006c0f1805301ce40ba03cd82d0c1a07f2022c1e300a6011200dc08d00f21b2431a80a9000e20f42cc894506523ecc6db801b020605047fa827702f63ea45968251047204e203cc195015101962a7913880b300d411c92f70c52121c19c404994ea138416640318c2612b402981e320790086046809e8027023407583290576008435c8059002602cc03281790c92541402482490406023c18e81a701c600c4082825b1f5207940f0826f00f2046c1ca800104624fc2018c049251600c433780f506861432018c2532516038c02482490186026404280310202499403d83d9033102660f0803503620e1c0b2408f809219e4339867701ea0d0c282406581660234194842b2a09004e0468329004201640bd864900ca273c009808906720e2c1c2820c80f72e8c00185c12ac5004e19482bb0026026409782d7011d0196194808d00b219240bd802100ca0a6c057834f033e0264076825104ee281a032c32900b205e432482bb00ca038c075938106260ca432481790576016403d80dd03562484503407b8362078434d8a0680cb0ca402c817b02f2192403280c9015e0aec18e83710cee0b5c7e481b5140d0196046805901d6031c04c812f1f4a19dc16b8f9f140e09d4bcd810e8043019403d80ab016a02dc05c8021047e06547e340658652022c03280eb865208dc190831f0cee2e52032c0e506520aec0bc86491f5a00d403280dd04b6068412981f7304d039613d8283052102a6034808d82e202a4046815902ba03aca2c863700424eb492580e481d705c405480372ff605c40468161029a02a40ce87f310ca18dc0758bf3083e18ec9f7810d1ae6583c0c1419da32605c422082c3011a02a4b228637004202741fd408d86520234119831e811b05c40e685a902e202a4194817b010e4e6c04684b10b19) (q (ReplayFast.packedGroup 6 0x12eb98948500c100960808679005600bc00e8fdf016602bc058803303c60214b039731022e0c8c01286cb031614ec2c7804a810b17443e0403180660074015802f1fbe038c08080851f3e026c07980072c9a00c41068021019a035e09c80899ed20d64826406381d6022a018c03301c6035c00d903730c5006e07180ed0d921b2c00d80f301ae026c058815d016a13d200dc0e301da1b2400d80890cf2039c015802f003a3f7c05980af03ae0a6c07e81c7038217b42f480630e3e187c01840fd81c6001c33c801b01de00ac017801d1fbe03f42f681d109f6429c05340fd815e038c07680070cf21b2c364801b011203f4b26810f030e618a018c1cb0061043e08081130041022605784ec8037038c015802f003a3f7c04481d7015e00bc14c80e301da1b2c364802b003a08e40a7801a811319e407686cb02f205ec0658089035e083427b8b010062075a084c0072c9900ee063803b21e64354084829d023100ee063803b095e437a01dc1090102043a002c005007505760028c828003083c0004145800a05120acc00502d1054698e8000829f001424b40a7800a029a0a3c005275905060028af0827f0014980413b800a289209cc005147904c60029292825f00144094129800a24ea093c00504e1049600282be8243001495f411d800a2e0208dc005284904660028ad8822f00149eb4113800a044a087c005179104360028bc6821700145694109800a3312083c0052cfd04168718000820726e40004101800a5d4a07fcdf7000103f6002943e81f757dc00040f9afe6000207ad4c5000103be8ad800081db1abc00040eb8d5a0002073c6e10001039634c800081c71a5c00040dd800a35ca06dc00516cd03660028d6a81a3001453040c9800a2b22063c00506a503160028d84817700146c440b98c12000205bc005199502d600282b8815b001417940ab8d620002054c00517d9027e0028d7c813b00146c64099800a349203dc007022101de417800080c70e0c00383bc80ab1adc10d878b0d060cec0d6830a809f4d1c000404d9ec2000201fcc43067600d60028c62803f00d48168047003e00fc0ed8e3e807f32b400fc001000a011c02780390c1200d4816801f03b60154026803f219901560028035205a0ae456988ad211d013601a80470c7618dc55980550002013c01c8609006a005487e401f80020014023804f0072182401a902d009a2c6c6508d8518522acc031908f1f82082c00f8003066e5ea485640638002013c01c8035205a2c6c61486370c1238e4667813b1a1101360008005008e013c01c8609006a40b401fd67f211e082cab080028073217400040358002013c5f08001006a01dc027803921964cec0f1823d009a432401f90bd05c21434afb847503ce065c0eb81b3038206fc14c907b00060bfc03c828124ee1d8c91182b505660e042e090c515f2433201fc001000e013c34c803921964cec20690b7007e079c04d84fb00c605240874063a18e01ec7d1814709c228ea01fc03f009e431c03d80511f4613840319483043d0136000804f298a1b2486387710d32001c01a807b1fb6431404c840d09fe06e427b90b708ba079c0b1804d06923e8c7a88a2e8133078c11e8035009e42f4170846f0702079c15a81b3038206fc04d87b720f6000c29f921505024f4201ccad7000100d60028035205a00e415c8ad3211e22244fe4039806a011c01c8055ab86000a01cc001009e2f8431b8015025100d6a678a192676078c02a84fd006a06cc0e081bf20f6011c002823d009e3fdc03d96a9211e4a4c12f92791eae42b401c82252572018a02ad0c71fee015402890b70dde3e8a047c0071821013e0038001011e456c8638359217a175c00184af216e181c86685b900f6049494f902d2b86013caa58f5723f21bfc44b408f87820002046c00712e901ee09f90c680f300cc7cf822f15dd01d600282a7059101ce00281e304520a9c15c8e7e80e300140f18229054e0ae4812406b84260002034c015029d01960028b6e80bf020420440598ee2000200bc5590ab6005a002c0050001012eb6a84ac801b06ec00682b6806300c4025823b054a43bc29a8ffa809708ec15290f4806326cc157805880530ca4b6d863704660fec573809d063d008601082b1095e436a010d0d706b2434a00fc04703b63532009c26b0aaa0342008d0b9056242fa000c0070052063408586bb0026079401080d90d02012c36287890f3a000400884408003004c000810b03ca012c22082471225004e01080010882004c372801f01b200a40858fb304fa2114a758080804300c4009832b047a03640f585570d02012c0af86b70d8a1e743c48441031a00840858a0d017500c606c81eb0aae012c0af86b70062027a009c18d0026036411584410212017c0fc80d3013d017e115810b0882012c34180bb033607ac2ab94cd01e20e34120405d83e63bea025c23502be110405d8693008e08c406c80010c624a643c2877f0eb6208488f878b009612ec03a855909a2458436b8155043a042a025c0470176000494c87870fc61dfc16286930462036436186bd0d821bc42d284e901e251440c64045800e079201bc047163605aa016cf23037e4882014c0130319005e0b08026800f00a40168b11005200dc17c8029000e012c016803704a6005c022942302de460c08e90f71355) (ReplayFast.packedGroup 6 0x12e4544811524b2010a005c63d0c7e1a4435b8683058a012c2ca805100ae2a2400d833b001607cc0159795022a010c01c85590f4e20dc25c85088037012c00d8295008d006e00d84b900ae2a242f980510096165416286910d6e18ec25d806507861704282850b026e09f408a880f0efe0bb437d886900c2014c02d40618be625ec16280610b2a1cac2d9806309aa535a032c5f30b2a0b1434882850b8a208c37d805305d1018e45280f10216036ca2880d080c31b0c26c84d7012a0b7a02bc28500ad016e00380dd0742036404f8091106501661bb965680af0144025863d0c7e002c028804b058a1a4435b863b000e03740278053013e0ba459280910f1a29ac06c4053866602a45f9814480a3012c16286830d6e596431881df0f0a1dfc8c988150f162d1c235944509720e542de91890e96135c27780dc8097031419d804b058a034a025c2c50c7a18fc02380c506761344b7d878d0f1e06243c087970f52595c1b081d303aa050402580511a99012e31d804a80a3278cc1f404b9f822fcc9fd8233028e19dc611403980720d82021c0392ae100ee0958024807306140ab402b8df61e3c43487a9234e010c1b0400b858a0cec34882e9164a06243c6878f0f021ea494c815706c1000e075800280032a8c05b8941020a024c6808c4305ee32ec0158001155e33bc098800d00162fcc074807e80672d345e88129197500c631783a10d6e0b32017d7172e2a4d540c48056805b0cdc17f802d03c600440178c21018e2f4400c9032805f0504ad180e7005a093c5e8402d8552011a012c0ad000500860f8877a803f096406c401d8d961b24b98802d051e47240ae401b800e0372008cb1b060500360988146800703d436486cb00060034b988011005a04ec2ce82608023000cb98803900b2001c05a801f0042009414e801b051a00440378c20802300441e8801c8037127416d801a804b000c05a9731004a41f490592a0804b02a402c800318420394017804717a22f04268833b0ab642bc0eb815a8043001c608800701ba000c0f680390be6011c6778b191915007e07a800301ca00cc09186c92e6200e43c186750c4900360608003007201640038207240202e42eb964d04020832001c00d0262060406180c1007217cc02c8007005e1adc0238003004200cc32797ab01aa0a24018801f081e4924012908a806316142368dff1c5e38a43978174804b003406180c1008e0084019864f026200bc01d802501750086006813100b20804bd583d1003d00360068033006200e42f98059000e079401780471b3a000c0e980210d6e025c01b80c500aa342201bd377118e16546534021801a00c40238d9d0006008407a86c90d960484019805916a2012c01b806480974cec04994ff0a8208b45a14037a676001c853814a804300c4030400d806200dc0308021003e03d436586c900b2004423e84b5019600340d181e7214601440a580648023006c0084037800e00c44ba8314806301640038031025e007c0108a172c9a0edc01b80b501ea1b2c0259047251d012e0039897029500de02c812f003e02d400380650042129c1db4031808e00c400181f3016e012c018802f0d22014c1518039005e0bfc19b927525a242bc3d280370df9014e0238031000607cc0198107016a051c5f98cba8097011c018800303e6016468040378ab2156c2bd81d7003e103c07d4031808e00cc71c8033054600bc05d8ca703b64d54687402f808e00bc0188033026204ec05a80f5002a1b2401b800301c2390a01bc59d30dd00c60238053000e32b47088e3f03b60204817808d217100be01b80ef0172038c05580e7000e011c71f802f1c22020401890b8806f390c023804b041203d436586c9005a00da029c00700b200ba025c0e1000500ee00180d50b82423201bc1e3045201d2019c0b901dd00c6bd581ff212100be71a829d1c2100ae1458158804b0cec687402187a20abc85c401d9b46007a00dc359095e42ca006c01b001a183a00dc00d006604241a6400d804a18d408080250da200cc015801d001a3e7c11c831a801b00cc00e83bb01c6009436480ab0166003410684ad0b1e006c29f8067005e007427c807b014d006e019801d0776003410680cd0202008407180f30136035a006c0250da21b2400d802b005e00747ef80e3006640dc01884ad0b1e04d413e800d0c5500c60198007003600741dd80e3004a1b24055862d0be61f940f2803b00a60c1c0a9803101e2244c27f82af293e00dcb658afc806302140534025803600bc018802509f6175c003964d0096016c05a8061019e018c8db80ad313a050a031c01b006200cc0598025206e00ac017801d1fbe413c311405b804a001c01884f70096163400d81012c9a175c27d80b10056007403c80150076016c09f846300c601c2042c0f100a501c6c1381492619016e47a808b01d6609c0a4829280970334065804b003600c4019802509f6175c066806101d6124427b903703ae001c33c84b9005600bc00e8fdf0162078c05381d101e2044411080f701f2073c25681e5083e016c04280910afa01c2042d3c104d1016e0f289e10a6e016c3f987f92782046ca2491930f3a505c88a9251053a30f2030c1e306290096084820d019a032c012804b802a1502012c20d01960334018801b0162040401080250272043402581e30111))) (q (ReplayFast.packedGroup 6 0x78c05a85590f124a6416e82e31a2e195c26f96d7234d004e00680150036001c00080470be6010c463824b01e218bc009802b17a200746714013887a5144619400780a6006400680470036005400380f90ab2134401c400783b61adc00085f3008a001c0508013002e0074047400380060082011c00303e1001e0038dfe803f000c0c7401d800604f200dcb03001a00540238aa300562c3a00ac00d018a0054023801b0002001c00181db01ba17cc05c80810192064c04c879f03e2046a00dc00b017500560058015000202e405d4015800e000c06280dd001a020400a8001008203642f9804703b6047c3cf8223019203c404c8819016e0ca43c4859104ba59640bf84b1010e02a200ac007076e031406e8081000e037404f801f095a0a74879400b802a002c0624019800e3812005c019002a00042f980470016342200cc0151c7d005e0038dca802b001c00a80dd002e011c2fc800b19dd005e00a80528007000c0004015802a2a8c00680470bf200540008003016e345c00d86b70e5e32ec0c98ce2802b0034012812b008e16542fc81db00b20a5425e84bf03e6076c34a82c50b2a0e8c26d96192b761dfc3c6881d035a4acc17681fb0b86298c3968191037a11dc568400d801a011a005c00b03e60cecb078efb10ca198440f400d994232b4003800d001e2c7405a81e3006a05cc00080030be61adc0089025002a0544040829d22d2407c64c854f076e0134226827d044d00560038001006a003c0b980b503c6004481286b7001a2c7400185f30c1e00dc0f284dd277a407a007c001000601a2006c0071915002605c8000800b153c0354001800201440038001006a322c621800d13c200140e980570aa6002463f8445074209cc329400980022a3c0038001001e00546458c4300ae00d419d8005012603940bf817b02c60534b9481d68003001c006804700ae000406e802b19dd0006000804b001a011c02b802b009e027a000c0090aa6003400281d300ae00040188ce28003003c00080568013003c0068077003a154c02b823d008e1adc349802b25321e143bf87890eb6208488f878b0012055406c80bb0b320244a139762801f078c002400d9a1200140e98ca12cae1dfc3c580c5058a011c00281d300ae5c549aa89a72e2e5bec23c827f030a01b2002c007001e001400688db00ae1adc02382ad002e054407f81e50052007400c8023016e02a408d80a48047011c02b86b7025a00ac5e84019800e003c0068047055a005c0a888db01fe00a400e81e5000a015c35b8035025a2f0200bc0470bf2015c1638ca7005602ea007c00f01c6040c0238005001a015c6508d09018a38a4268855b0afa2c0c2ac81d7004e005c0a680c71a9a40cc10c80de801f011c00280571942342471c82c500160172002c005018a001c002800d00321a0c02b86b7008e00b405b9299055a17e43c49193017603fc0f280090e960364094811a800b00bc02b8337067600143188032800b001c006802500ae0cec01782c7008e0ab40a886cb0032076c0718103005a0af40028cef03ca236c35b82cd00920e54b6b972d001e33dc0118028805f015c19d8d088053009405183dd0832106c80383b10239006601f8056801b013c0068d09000e003462180470032079402b86b7118e092ca48812517a100360038019005e011c0f280570d6e1a4c01d833b007a322c650812d178200a400680bd18fe0e8403e4029800e079400c802f00ae00ec19d803d008e1adc650812d178200a402380c700ee007481a403d80ae0cec02384d10ab2156c0eb8017018e00f201dc007008e00640f280570d6e00d406288c702360494020402f808e015c01d8c991a02027c01781db1c51006657e8047151e2c0c0ed904100ae032400c8aa280af32b402b80730d761af432c8d17008e38fc6a981db253210943c28e43102a049c2d88d2b07ba0ab202bc007009e079468b82c5008e027471f89cd03b6020cb468c33087a016c587832f1706015c6a9405b824a2c3a02bc025143218e4a28809306124f8c128800d0a81014e0038e1080a3013c64c402d805a2b1cbbf404b809e3402021c2ad00bd010606c862f0189007e00f809e807b0914872402d828a02da015c1db2e2a002c0ed84d126aa11e40c4827f00d9001635b8d0f0056342402382ad1886076c44c80b503c6001c5e88cef000a092c812808109be41aa015c0e3017203b4364803d017217aa00dc1db0e7a3194a4880010059002e005802b0be61adc0238d091886076c00d8bd1000e02d40f1800503de010467784df2049006e35b800719de1cbc00d4039800e33ba015c047007217e4015403980163422015c04f000e011c00586b703ca07bc6808bd118860f5c00dc00119c5002e00d800b0069006e00d800b008e1d74650401b801618ec00d8bc11566328431b833b0b72011c04b82050bf2419400680c7064e26ea00dc00b1942011c00d81f3067600e4173867f0b2a00ac168863d0c7e04cc0be40398cfe165400d802b05a20b3c0f985f3067618f431f86910f1a1e4437d878f1022208443487a914c63f9c1b0818902da1efc01c80bf0392077415585b2807317cc15a837d042e16ca015c6910d6e20dc3c696fa80372a2419d863d0c7e1a4425c8663003607ccb7d8b250f221564410988514c5006e331833b0d22006c01582ea8037) (q (ReplayFast.packedGroup 2 0x38fc68482c500aa0cec51b8c2928a2000a003c001000a001c00d8015001a38fc00989fd0021004e00b80131bc9005e00f82f71a99004e21c83f100061972008ce3f008e0054006801126aa3422002c007000a0112000c001008e17cc003801b001a005404081db074a218c00986c3008a16dc01180f91032) (ReplayFast.packedGroup 1 0x80090016000c0068015008e38e40158d0e8007002c721400180021adc00780728003011c00d8015001a0004002800701e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39642 : (runProg 6 (evenMask 217) (s39642,get4 s39642 0) p39642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h14 h16 h28 h30 h56 h64 h68 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u16 (R u7 (R u4 Z339 4) 7) 16)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R Z7384 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4792 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u4 Z1834 4),Z5261,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,Z5772,Z2681,Z2681⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4026 u114 114),(R Z7656 u108 108),(R (R Z269 u8 8) u14 14)⟩,⟨(R u7 Z1141 7),(R (R Z4940 u14 14) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R (R Z5372 u90 90) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z473,(R Z4259 u90 90),Z7825,Z473⟩,⟨Z1461,(R (R Z5041 u14 14) u127 127),Z1461,Z1461⟩,⟨(R u107 Z2234 107),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩,⟨⟨Z705,Z4523,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5140 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u16 Z2467 16),(R Z5637 u127 127),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3564,Z7082,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,Z7515,(R u65 Z24 65)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨(R Z1894 u53 53),(R (R Z5295 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2764 117),(R (R Z5829 u56 56) u120 120),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4072 u14 14),Z7715,(R u7 Z309 7)⟩,⟨Z1177,(R (R (R Z4960 u14 14) u91 91) u114 114),Z1177,Z1177⟩,⟨Z2058,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z2058,Z2058⟩,⟨(R (R Z3093 u28 28) u64 64),Z6426,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4314 u91 91),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R Z1498 u125 125),(R Z5065 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2261,Z5514,Z2261,Z2261⟩,⟨Z3390,Z6926,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4640 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5669 u56 56) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3611,(R Z7130 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7562 u108 108),(R u1 Z40 1)⟩,⟨Z1079,(R Z4877 u114 114),Z1079,Z1079⟩,⟨Z1931,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1931,Z1931⟩,⟨(R (R Z2847 u53 53) u56 56),(R (R Z5866 u56 56) u120 120),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4131 u84 84) u91 91),(R Z7751 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4980 u14 14),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5431 u91 91),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3188 62),(R Z6534 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z575,(R (R (R Z4360 u56 56) u91 91) u120 120),Z575,Z575⟩,⟨Z1566,(R (R Z5088 u84 84) u91 91),Z1566,Z1566⟩,⟨Z2336,(R (R Z5563 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3469,Z6975,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z4706 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u114 114),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2632,(R Z5707 u127 127),Z2632,Z2632⟩,⟨Z3656,Z7220,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u8 8),Z3881,(R Z7595 u28 28),(R (R u4 (R Z162 u3 3) 4) u8 8)⟩,⟨Z1115,(R (R Z4908 u14 14) u84 84),Z1115,Z1115⟩,⟨(R Z1975 u110 110),(R (R Z5346 u90 90) u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),Z6126,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4192 u90 90),Z7788,(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R Z5010 u14 14),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2151,(R Z5459 u91 91),Z2151,Z2151⟩,⟨(R u126 Z3302 126),Z6642,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,(R Z4419 u127 127),Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z5598,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3519,Z7009,Z3519,Z3519⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4752 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),Z5233,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,(R (R Z5735 u56 56) u120 120),Z2657,Z2657⟩,⟨Z3712,(R Z7287 u108 108),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7491 u28 28),(R u1 Z12 1)⟩,⟨(R Z969 u91 91),(R Z4800 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1839,Z5269,Z1839,Z1839⟩,⟨Z2700,(R (R Z5778 u114 114) u127 127),Z2700,Z2700⟩⟩,⟨⟨Z288,Z4042,(R Z7674 u108 108),Z288⟩,⟨(R u7 Z1148 7),(R (R Z4945 u14 14) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z5377 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6374,Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4274 u90 90),(R Z7838 u108 108),Z484⟩,⟨(R Z1472 u30 30),(R (R (R Z5048 u14 14) u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3359,Z6894,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4543 u56 56) u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1695 65),(R (R Z5147 u84 84) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2488,(R (R Z5644 u56 56) u120 120),Z2488,Z2488⟩,⟨Z3570,Z7088,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R Z7522 u28 28),(R u65 Z28 65)⟩,⟨(R Z1047 u53 53),(R Z4843 u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1899,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1899,Z1899⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R (R Z5840 u56 56) u114 114) u120 120),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z4096 u14 14),(R Z7728 u108 108),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨Z1193,(R Z4966 u14 14),Z1193,Z1193⟩,⟨Z2071,(R (R Z5411 u90 90) u127 127),Z2071,Z2071⟩,⟨Z3104,Z6450,Z3104,Z3104⟩⟩,⟨⟨(R Z540 u91 91),(R Z4322 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1536 126),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2266 u43 43),(R (R Z5529 u56 56) u120 120),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3422,Z6931,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4663 u56 56) u120 120),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1739,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1739,Z1739⟩,⟨Z2573,(R (R Z5684 u56 56) u120 120),Z2573,Z2573⟩,⟨Z3616,(R Z7148 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7581,(R u1 Z45 1)⟩,⟨Z1089,Z4884,Z1089,Z1089⟩,⟨Z1949,(R Z5327 u90 90),Z1949,Z1949⟩,⟨(R Z2851 u53 53),Z6030,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4150 u84 84),(R Z7760 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z4988 u14 14) u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5437 u91 91) u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R (R Z6555 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z597 u68 68) u80 80) u108 108),(R (R Z4368 u91 91) u127 127),(R (R (R Z597 u68 68) u80 80) u108 108),(R (R (R Z597 u68 68) u80 80) u108 108)⟩,⟨Z1574,(R (R Z5092 u84 84) u91 91),Z1574,Z1574⟩,⟨(R (R Z2345 u110 110) u125 125),Z5570,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3475,(R Z6982 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5209 u91 91),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2642,Z5712,Z2642,Z2642⟩,⟨Z3668,(R Z7250 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u8 8),Z3886,Z7613,(R (R u4 (R Z166 u3 3) 4) u8 8)⟩,⟨Z1121,(R (R (R Z4915 u14 14) u84 84) u114 114),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5355 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z6182,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4215,Z7798,(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5016 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2161,(R Z5466 u91 91),Z2161,Z2161⟩,⟨Z3317,Z6670,Z3317,Z3317⟩⟩,⟨⟨Z647,(R (R Z4458 u56 56) u120 120),Z647,Z647⟩,⟨Z1639,(R Z5117 u84 84),Z1639,Z1639⟩,⟨Z2429,Z5603,Z2429,Z2429⟩,⟨Z3525,Z7026,Z3525,Z3525⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4768 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1819,(R Z5241 u114 114),Z1819,Z1819⟩,⟨Z2661,(R (R Z5744 u56 56) u120 120),Z2661,Z2661⟩,⟨Z3727,Z7309,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,Z7499,(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1856,(R (R Z5274 u56 56) u120 120),Z1856,Z1856⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z292,(R Z4054 u14 14),(R (R Z7693 u28 28) u108 108),Z292⟩,⟨(R u71 Z1163 71),(R (R Z4950 u14 14) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z5390 u90 90),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z6386 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4291 u90 90) u114 114),Z7846,(R Z491 u90 90)⟩,⟨Z1481,(R (R Z5056 u14 14) u127 127),Z1481,Z1481⟩,⟨Z2253,(R Z5501 u91 91),Z2253,Z2253⟩,⟨Z3376,Z6898,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),(R Z4567 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5152 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z5653,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3577,Z7095,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R Z7529 u28 28),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z4853 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),(R (R Z5310 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2790 62),(R Z5846 u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4111 u14 14) u56 56) u120 120),(R Z7739 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z4971 u14 14),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R Z2079 u120 120),(R Z5419 u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3120 u108 108),(R Z6494 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z550,(R Z4331 u91 91),Z550,Z550⟩,⟨(R Z1547 u90 90),(R (R Z5075 u84 84) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2299,(R (R Z5539 u56 56) u120 120),Z2299,Z2299⟩,⟨Z3428,(R Z6955 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R (R Z784 u8 8) u14 14) 16),(R Z4676 u114 114),(R u16 (R (R Z784 u8 8) u14 14) 16),(R u16 (R (R Z784 u8 8) u14 14) 16)⟩,⟨Z1751,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1751,Z1751⟩,⟨Z2582,(R Z5692 u127 127),Z2582,Z2582⟩,⟨Z3633,Z7158,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7587,(R u65 Z69 65)⟩,⟨Z1105,(R Z4892 u114 114),Z1105,Z1105⟩,⟨Z1954,(R Z5333 u90 90),Z1954,Z1954⟩,⟨(R u57 Z2938 57),Z6058,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,(R (R Z4167 u84 84) u114 114),(R Z7766 u28 28),Z387⟩,⟨(R u57 Z1251 57),(R (R (R Z4999 u14 14) u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2128 121),(R Z5447 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z6594,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4383,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1600 u91 91),(R (R Z5097 u84 84) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2356 62),(R (R Z5584 u56 56) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3501,(R Z6993 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z859,(R Z4732 u127 127),Z859,Z859⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2646,Z5725,Z2646,Z2646⟩,⟨Z3677,Z7258,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3978 u84 84),(R Z7628 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R (R Z4920 u14 14) u84 84) u127 127),Z1126,Z1126⟩,⟨(R u7 Z1992 7),(R Z5361 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6206,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R (R Z4242 u56 56) u120 120),Z7806,Z440⟩,⟨Z1439,(R (R Z5030 u14 14) u114 114),Z1439,Z1439⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5471 u91 91),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3323,(R Z6698 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z684,Z4464,Z684,Z684⟩,⟨(R Z1653 u80 80),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2438 107),Z5610,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3533,Z7040,Z3533,Z3533⟩⟩,⟨⟨Z924,Z4776,Z924,Z924⟩,⟨Z1824,Z5248,Z1824,Z1824⟩,⟨Z2665,Z5761,Z2665,Z2665⟩,⟨Z3735,Z7337,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R Z7508 u108 108),(R u65 Z20 65)⟩,⟨Z983,Z4819,Z983,Z983⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5286 u114 114),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u117 Z2755 117),Z5821,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z296,(R (R Z4062 u14 14) u91 91),Z7705,Z296⟩,⟨(R u71 Z1171 71),(R (R Z4955 u14 14) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6406,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z505,(R (R (R Z4303 u56 56) u90 90) u120 120),Z505,Z505⟩,⟨Z1490,(R Z5060 u84 84),Z1490,Z1490⟩,⟨Z2257,(R (R Z5508 u91 91) u127 127),Z2257,Z2257⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R Z4587 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z5165 u84 84),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5660 u56 56) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R Z7103 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R Z7548 u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4862 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R (R Z5315 u90 90) u91 91),Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4118 u14 14) u127 127),(R (R Z7744 u28 28) u108 108),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4976 u14 14) u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2083,(R (R Z5425 u91 91) u114 114),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6514,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4347 u91 91) u114 114),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1558,(R (R Z5081 u84 84) u90 90),Z1558,Z1558⟩,⟨Z2318,(R (R Z5548 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3445,Z6965,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),(R Z4686 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R Z5198 u90 90),Z1760,Z1760⟩,⟨Z2613,(R (R Z5697 u114 114) u127 127),Z2613,Z2613⟩,⟨Z3645,(R Z7205 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R Z7591 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R (R Z4901 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1966,(R (R Z5339 u90 90) u127 127),Z1966,Z1966⟩,⟨(R u57 Z2942 57),(R Z6086 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7777,(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5005 u14 14),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2143,(R (R Z5453 u91 91) u127 127),Z2143,Z2143⟩,⟨(R Z3233 u64 64),Z6622,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z628,(R (R Z4411 u56 56) u120 120),Z628,Z628⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5102 u84 84),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2401,Z5591,Z2401,Z2401⟩,⟨Z3509,(R (R Z6997 u28 28) u108 108),Z3509,Z3509⟩⟩,⟨⟨Z877,(R (R Z4745 u14 14) u114 114),Z877,Z877⟩,⟨(R u107 Z1796 107),Z5225,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2651,Z5730,Z2651,Z2651⟩,⟨Z3696,Z7273,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4002,(R Z7643 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4936 u14 14) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5366 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6351,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4251 u127 127),(R Z7812 u108 108),(R Z461 u14 14)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5036 u14 14) u114 114),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2228 107),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4487,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1658 u80 80),(R Z5131 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u16 Z2458 16),Z5625,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3547,Z7054,Z3547,Z3547⟩⟩,⟨⟨(R Z940 u3 3),(R (R Z4781 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1829,Z5256,Z1829,Z1829⟩,⟨Z2670,(R Z5767 u127 127),Z2670,Z2670⟩,⟨Z3741,(R Z7366 u108 108),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7390,(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z4793 u90 90) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1836 4),(R Z5262 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2682,(R Z5773 u127 127),Z2682,Z2682⟩⟩,⟨⟨(R Z270 u8 8),Z4030,Z7660,(R Z270 u8 8)⟩,⟨(R u7 Z1143 7),(R (R Z4941 u14 14) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5374 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6363 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z477,(R Z4266 u90 90),(R Z7828 u108 108),Z477⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5044 u14 14) u56 56) u114 114) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2235 107),(R Z5492 u91 91),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3353,(R Z6891 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4530 u114 114),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1689 65),(R Z5141 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u16 Z2469 16),(R Z5638 u114 114),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3566,Z7083,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3792,Z7517,(R u65 Z25 65)⟩,⟨Z1025,(R Z4837 u127 127),Z1025,Z1025⟩,⟨(R Z1895 u53 53),Z5296,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z5835 u56 56) u120 120),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4079 u14 14),(R Z7719 u108 108),(R u7 Z314 7)⟩,⟨Z1182,(R (R (R (R Z4963 u14 14) u56 56) u91 91) u120 120),Z1182,Z1182⟩,⟨Z2061,(R (R Z5406 u90 90) u114 114),Z2061,Z2061⟩,⟨(R (R Z3094 u28 28) u64 64),Z6430,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4315 u91 91),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R Z1499 u125 125),(R Z5066 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2262,(R Z5515 u114 114),Z2262,Z2262⟩,⟨Z3412,(R Z6928 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z754 u80 80),(R Z4647 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1732,(R (R Z5178 u84 84) u114 114),Z1732,Z1732⟩,⟨Z2561,Z5670,Z2561,Z2561⟩,⟨Z3613,(R Z7132 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨Z1080,Z4878,Z1080,Z1080⟩,⟨Z1937,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1937,Z1937⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4135 u84 84),(R Z7752 u28 28),(R u71 Z331 71)⟩,⟨Z1235,(R Z4981 u14 14),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R Z5432 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),(R Z6538 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),(R Z4362 u91 91),(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨Z1569,(R (R Z5089 u84 84) u91 91),Z1569,Z1569⟩,⟨Z2339,(R Z5565 u127 127),Z2339,Z2339⟩,⟨Z3470,Z6976,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4722 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5206 u90 90),Z1765,Z1765⟩,⟨Z2635,Z5709,Z2635,Z2635⟩,⟨Z3661,(R Z7223 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u8 8),Z3882,(R Z7596 u28 28),(R (R u4 (R Z163 u3 3) 4) u8 8)⟩,⟨Z1116,(R (R Z4910 u14 14) u84 84),Z1116,Z1116⟩,⟨(R Z1976 u110 110),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2947 57),(R Z6130 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4195 u91 91),(R Z7791 u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5011 u14 14) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2157,(R (R (R Z5461 u56 56) u91 91) u120 120),Z2157,Z2157⟩,⟨(R u126 Z3303 126),Z6646,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z641,Z4430,Z641,Z641⟩,⟨Z1633,(R Z5113 u84 84),Z1633,Z1633⟩,⟨(R Z2426 u43 43),Z5600,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3521,Z7016,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4761 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1808 107),(R Z5234 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,(R Z5737 u127 127),Z2658,Z2658⟩,⟨Z3713,(R Z7288 u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7494,(R u1 Z13 1)⟩,⟨Z971,(R Z4803 u91 91),Z971,Z971⟩,⟨Z1845,Z5270,Z1845,Z1845⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z5780 u56 56) u120 120),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z289,(R Z4046 u127 127),(R Z7688 u28 28),Z289⟩,⟨(R u7 Z1149 7),(R (R (R Z4946 u14 14) u90 90) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z6378,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4275 u90 90),(R Z7843 u108 108),(R Z487 u90 90)⟩,⟨Z1475,(R Z5049 u14 14),Z1475,Z1475⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5497 u91 91) u114 114),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3372,Z6895,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4546,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5149 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5650 u56 56) u120 120),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3572,Z7089,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,(R Z7524 u28 28),(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),(R (R Z4846 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),(R Z5301 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5841 u114 114),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4099 u14 14) u114 114),(R Z7734 u28 28),(R u71 Z318 71)⟩,⟨(R Z1203 u8 8),(R Z4967 u14 14),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2074,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2074,Z2074⟩,⟨Z3106,Z6462,Z3106,Z3106⟩⟩,⟨⟨Z546,(R Z4326 u91 91),Z546,Z546⟩,⟨(R u126 Z1541 126),(R Z5071 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2267 u43 43),(R Z5531 u127 127),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3424,Z6947,Z3424,Z3424⟩⟩,⟨⟨(R u16 (R (R Z779 u8 8) u14 14) 16),(R Z4670 u127 127),(R u16 (R (R Z779 u8 8) u14 14) 16),(R u16 (R (R Z779 u8 8) u14 14) 16)⟩,⟨Z1740,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1740,Z1740⟩,⟨Z2576,(R Z5687 u114 114),Z2576,Z2576⟩,⟨Z3618,Z7153,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,Z7582,(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R Z4886 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1950,(R Z5329 u90 90),Z1950,Z1950⟩,⟨(R u117 Z2863 117),Z6046,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4159 u84 84),(R Z7761 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R Z4989 u14 14),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),(R Z6562 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z598 u68 68) u80 80) u108 108),Z4371,(R (R (R Z598 u68 68) u80 80) u108 108),(R (R (R Z598 u68 68) u80 80) u108 108)⟩,⟨Z1578,(R (R Z5094 u84 84) u91 91),Z1578,Z1578⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5571 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3477,Z6985,Z3477,Z3477⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u3 3),(R Z5211 u91 91),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2643,(R (R Z5714 u56 56) u120 120),Z2643,Z2643⟩,⟨Z3670,(R (R Z7253 u28 28) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,Z3895,(R Z7614 u108 108),Z194⟩,⟨Z1123,(R (R Z4916 u14 14) u84 84),Z1123,Z1123⟩,⟨(R u7 Z1986 7),(R Z5356 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6190,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4223,(R Z7799 u108 108),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5018 u14 14) u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2162,(R (R Z5467 u91 91) u114 114),Z2162,Z2162⟩,⟨Z3318,Z6678,Z3318,Z3318⟩⟩,⟨⟨Z649,(R (R Z4459 u56 56) u120 120),Z649,Z649⟩,⟨Z1641,(R Z5119 u84 84),Z1641,Z1641⟩,⟨Z2431,(R (R Z5605 u56 56) u120 120),Z2431,Z2431⟩,⟨Z3527,(R Z7031 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4772,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1820,Z5242,Z1820,Z1820⟩,⟨Z2662,(R Z5746 u127 127),Z2662,Z2662⟩,⟨Z3729,(R Z7316 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R Z7502 u28 28),(R u1 Z17 1)⟩,⟨Z977,(R (R Z4812 u91 91) u127 127),Z977,Z977⟩,⟨(R Z1865 u108 108),Z5275,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z5788 u127 127),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z293,(R Z4056 u14 14),(R Z7695 u28 28),Z293⟩,⟨(R u71 Z1165 71),(R (R (R Z4951 u14 14) u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,(R (R (R Z5394 u56 56) u90 90) u120 120),Z2035,Z2035⟩,⟨(R u57 Z3031 57),Z6390,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4292 u90 90) u114 114),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1484,(R (R Z5057 u84 84) u90 90),Z1484,Z1484⟩,⟨Z2254,(R (R Z5502 u91 91) u127 127),Z2254,Z2254⟩,⟨Z3378,Z6899,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z4570,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1706,Z1706⟩,⟨Z2507,Z5655,Z2507,Z2507⟩,⟨Z3579,Z7096,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7535 u108 108),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R Z4856 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2792 62),(R (R Z5850 u56 56) u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4112 u14 14) u56 56) u120 120),(R Z7741 u28 28),(R u71 Z322 71)⟩,⟨Z1210,(R Z4972 u14 14),Z1210,Z1210⟩,⟨(R Z2080 u120 120),(R Z5420 u91 91),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3121 u108 108),Z6502,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4339 u91 91),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1553,(R (R Z5077 u84 84) u90 90),Z1553,Z1553⟩,⟨Z2308,Z5543,Z2308,Z2308⟩,⟨Z3430,Z6959,Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R (R Z4682 u56 56) u114 114) u120 120),Z811,Z811⟩,⟨Z1753,(R (R Z5193 u90 90) u91 91),Z1753,Z1753⟩,⟨Z2584,(R Z5693 u114 114),Z2584,Z2584⟩,⟨Z3641,Z7165,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7588 u28 28),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z4893 u114 114) u127 127),Z1106,Z1106⟩,⟨Z1957,(R (R Z5334 u90 90) u114 114),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6074,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4168 u84 84) u114 114),Z7769,(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R Z5000 u14 14),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2136,(R (R Z5448 u91 91) u114 114),Z2136,Z2136⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6602,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4391,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u62 Z2360 62),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,(R Z6994 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z864,(R (R Z4733 u14 14) u84 84),Z864,Z864⟩,⟨Z1792,(R Z5220 u91 91),Z1792,Z1792⟩,⟨Z2647,(R Z5726 u114 114),Z2647,Z2647⟩,⟨Z3689,(R Z7261 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3986 u90 90),(R Z7633 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z4921 u14 14) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R (R Z5362 u90 90) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6226,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,(R (R Z4243 u56 56) u120 120),(R Z7808 u108 108),Z450⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5033 u14 14) u56 56) u120 120),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2187 u110 110),(R (R Z5472 u91 91) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3326,Z6702,Z3326,Z3326⟩⟩,⟨⟨Z686,(R Z4466 u127 127),Z686,Z686⟩,⟨(R Z1655 u80 80),(R (R Z5126 u84 84) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2440 107),(R (R Z5614 u56 56) u120 120),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3534,Z7046,Z3534,Z3534⟩⟩,⟨⟨Z926,Z4777,Z926,Z926⟩,⟨(R u4 Z1825 4),Z5250,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R Z5762 u114 114),Z2666,Z2666⟩,⟨Z3737,Z7346,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z7509,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z4823 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5289 u56 56) u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u117 Z2757 117),(R Z5822 u127 127),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z297,(R (R Z4063 u14 14) u91 91),(R Z7708 u108 108),Z297⟩,⟨(R u71 Z1172 71),(R (R Z4956 u14 14) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5401 u90 90),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4306 u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1495 u125 125),(R Z5061 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2258,Z5509,Z2258,Z2258⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),Z4623,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z5664,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7112,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3841,(R Z7557 u108 108),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,(R (R Z4865 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1925,(R (R Z5316 u90 90) u91 91),Z1925,Z1925⟩,⟨Z2825,(R (R Z5856 u114 114) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4120 u14 14) u127 127),(R Z7747 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4977 u14 14),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6518 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 Z559 16),(R Z4350 u91 91),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1560,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1560,Z1560⟩,⟨Z2319,Z5549,Z2319,Z2319⟩,⟨Z3446,(R Z6967 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4690 u114 114) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1761 u114 114),(R Z5200 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2619,(R (R Z5699 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3647,(R Z7211 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R Z7592 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R (R Z4904 u14 14) u84 84),Z1110,Z1110⟩,⟨Z1969,(R Z5341 u90 90),Z1969,Z1969⟩,⟨(R u57 Z2943 57),Z6094,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7778 u108 108),(R u1 Z402 1)⟩,⟨Z1296,(R (R Z5006 u14 14) u114 114),Z1296,Z1296⟩,⟨Z2145,(R Z5454 u91 91),Z2145,Z2145⟩,⟨(R Z3234 u64 64),Z6626,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z629,(R (R Z4412 u56 56) u120 120),Z629,Z629⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5105 u84 84),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2404,(R (R Z5595 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3512,(R Z6999 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z879,(R (R (R Z4748 u14 14) u56 56) u120 120),Z879,Z879⟩,⟨Z1797,Z5227,Z1797,Z1797⟩,⟨Z2652,(R Z5731 u127 127),Z2652,Z2652⟩,⟨Z3707,(R Z7274 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4006,(R Z7647 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4937 u14 14) u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R (R Z5367 u90 90) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6354,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4254 u90 90) u91 91),(R Z7813 u108 108),(R Z462 u14 14)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5037 u14 14),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u107 Z2230 107),(R Z5486 u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,Z6887,Z3339,Z3339⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4494,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1659,(R (R Z5132 u84 84) u114 114),Z1659,Z1659⟩,⟨Z2459,(R (R Z5629 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3548,Z7055,Z3548,Z3548⟩⟩,⟨⟨(R Z942 u3 3),Z4782,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1830,(R Z5257 u127 127),Z1830,Z1830⟩,⟨Z2674,(R Z5768 u114 114),Z2674,Z2674⟩,⟨Z3750,Z7372,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R Z7393 u108 108),(R u1 Z6 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4796 u56 56) u90 90) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5265 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2686,(R (R (R Z5776 u56 56) u114 114) u120 120),Z2686,Z2686⟩⟩,⟨⟨Z286,(R (R Z4038 u56 56) u120 120),Z7661,Z286⟩,⟨(R u7 Z1145 7),(R (R Z4942 u14 14) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5375 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6366,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z479,(R Z4270 u90 90),Z7835,Z479⟩,⟨(R Z1470 u30 30),(R (R Z5045 u14 14) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5493 u91 91) u127 127),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3355,Z6892,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4534,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1692 65),(R (R Z5142 u84 84) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u16 Z2472 16),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3568,Z7084,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3800,(R Z7518 u108 108),(R u65 Z26 65)⟩,⟨Z1044,Z4839,Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R Z5297 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4084 u14 14),(R Z7723 u108 108),(R u7 Z315 7)⟩,⟨Z1184,(R (R Z4964 u14 14) u91 91),Z1184,Z1184⟩,⟨Z2067,(R (R (R Z5407 u90 90) u114 114) u127 127),Z2067,Z2067⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6434 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4319 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1530 126),(R (R Z5067 u84 84) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2264 u43 43),(R (R Z5518 u56 56) u120 120),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3413,Z6929,Z3413,Z3413⟩⟩,⟨⟨(R u16 Z764 16),(R Z4651 u114 114),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1734,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1734,Z1734⟩,⟨Z2566,(R Z5671 u127 127),Z2566,Z2566⟩,⟨Z3614,(R Z7141 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨Z1082,(R (R Z4880 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1945,(R (R Z5325 u90 90) u91 91),Z1945,Z1945⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4142 u84 84),(R Z7754 u28 28),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z4983 u14 14),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R Z5433 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6542 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4364 u91 91),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1571,(R (R Z5090 u84 84) u91 91),Z1571,Z1571⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5566 u114 114),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3471,(R Z6978 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4723 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,(R (R Z5207 u90 90) u127 127),Z1768,Z1768⟩,⟨Z2637,Z5710,Z2637,Z2637⟩,⟨Z3663,Z7241,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u8 8),Z3883,Z7603,(R (R u4 (R Z164 u3 3) 4) u8 8)⟩,⟨Z1118,(R (R Z4911 u14 14) u84 84),Z1118,Z1118⟩,⟨Z1977,(R Z5352 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2948 57),Z6142,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4199,(R Z7792 u108 108),(R u65 Z424 65)⟩,⟨Z1358,(R Z5014 u14 14),Z1358,Z1358⟩,⟨Z2159,(R (R Z5463 u91 91) u127 127),Z2159,Z2159⟩,⟨(R u126 Z3306 126),(R Z6658 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z644,Z4443,Z644,Z644⟩,⟨Z1634,(R (R Z5114 u84 84) u127 127),Z1634,Z1634⟩,⟨(R Z2427 u43 43),Z5601,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3522,Z7017,Z3522,Z3522⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4762 u84 84) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1814,Z5236,Z1814,Z1814⟩,⟨Z2659,(R (R (R Z5740 u56 56) u114 114) u120 120),Z2659,Z2659⟩,⟨Z3715,Z7307,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,Z7496,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z4806 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1847,(R Z5271 u114 114),Z1847,Z1847⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z5782 u127 127),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4050 u14 14) u84 84),(R Z7690 u28 28),Z290⟩,⟨(R u71 Z1158 71),(R (R Z4947 u14 14) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z5380 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6379,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4283 u90 90),(R Z7844 u108 108),(R Z489 u90 90)⟩,⟨Z1476,(R (R (R Z5054 u14 14) u56 56) u120 120),Z1476,Z1476⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R (R Z5498 u91 91) u114 114) u127 127),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3373,Z6896,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z4563,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5150 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3574,Z7090,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R Z7526 u28 28),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z4847,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1902,(R (R Z5302 u114 114) u127 127),Z1902,Z1902⟩,⟨Z2772,(R (R Z5842 u114 114) u127 127),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4100 u14 14) u114 114),(R Z7736 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z4968 u14 14),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R Z2077 u120 120),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,Z6466,Z3115,Z3115⟩⟩,⟨⟨(R u16 Z547 16),(R Z4327 u91 91),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u126 Z1542 126),(R (R Z5072 u84 84) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z5532,Z2295,Z2295⟩,⟨Z3425,(R Z6949 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u16 (R (R Z780 u8 8) u14 14) 16),(R Z4671 u127 127),(R u16 (R (R Z780 u8 8) u14 14) 16),(R u16 (R (R Z780 u8 8) u14 14) 16)⟩,⟨Z1743,(R (R Z5186 u84 84) u127 127),Z1743,Z1743⟩,⟨Z2579,(R (R Z5690 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3619,(R Z7154 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7584 u108 108),(R u65 Z67 65)⟩,⟨Z1103,Z4887,Z1103,Z1103⟩,⟨Z1951,(R Z5330 u90 90),Z1951,Z1951⟩,⟨(R u117 Z2864 117),Z6050,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4163 u84 84),(R Z7762 u28 28),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z4990 u14 14) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5441 u91 91),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),(R Z6566 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,Z4379,Z599,Z599⟩,⟨Z1581,(R (R Z5095 u84 84) u91 91),Z1581,Z1581⟩,⟨(R u62 Z2351 62),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,(R Z6988 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5212 u91 91),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2644,Z5715,Z2644,Z2644⟩,⟨Z3672,(R Z7255 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3903 u84 84),(R Z7623 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R (R (R Z4918 u14 14) u56 56) u84 84) u120 120),Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R (R Z5357 u90 90) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z6194 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,Z7801,(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5019 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,(R Z5468 u91 91),Z2171,Z2171⟩,⟨Z3319,Z6682,Z3319,Z3319⟩⟩,⟨⟨Z651,(R (R Z4460 u56 56) u120 120),Z651,Z651⟩,⟨Z1643,(R Z5120 u84 84),Z1643,Z1643⟩,⟨(R u107 Z2432 107),(R Z5607 u127 127),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3528,(R Z7032 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z917,Z4773,Z917,Z917⟩,⟨(R u4 Z1822 4),(R (R Z5244 u56 56) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,(R (R Z5750 u56 56) u120 120),Z2663,Z2663⟩,⟨Z3732,(R Z7322 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3780,Z7505,(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z980 4),Z4813,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5276 u127 127),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u117 Z2746 117),(R Z5817 u114 114),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z294,(R (R Z4059 u14 14) u90 90),(R Z7696 u28 28),Z294⟩,⟨(R u71 Z1167 71),(R (R Z4952 u14 14) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R (R Z5397 u90 90) u114 114),Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z6394,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R Z4294 u90 90),Z493,Z493⟩,⟨Z1485,(R (R Z5058 u84 84) u91 91),Z1485,Z1485⟩,⟨Z2255,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2255,Z2255⟩,⟨Z3380,Z6900,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4578 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5155 u84 84),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z5656,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7097 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,Z7537,(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4860,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),(R Z5312 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4114 u14 14),(R Z7742 u28 28),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z4973 u14 14) u114 114),Z1222,Z1222⟩,⟨(R Z2081 u120 120),(R Z5421 u91 91),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3123 u108 108),Z6506,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u16 Z553 16),(R Z4343 u91 91),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1554,(R (R Z5078 u84 84) u90 90),Z1554,Z1554⟩,⟨Z2310,Z5544,Z2310,Z2310⟩,⟨Z3441,(R Z6961 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5195 u90 90),Z1756,Z1756⟩,⟨Z2585,(R (R (R Z5695 u56 56) u114 114) u120 120),Z2585,Z2585⟩,⟨Z3642,Z7181,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7589 u28 28),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z4895 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1962,(R Z5335 u90 90),Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z6078,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4172 u84 84),Z7771,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z5001 u14 14) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,(R (R (R Z5451 u56 56) u91 91) u120 120),Z2140,Z2140⟩,⟨Z3231,(R Z6614 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z625,(R Z4399 u114 114),Z625,Z625⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5100 u84 84) u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u62 Z2362 62),(R Z5586 u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z866,(R Z4737 u14 14),Z866,Z866⟩,⟨(R u107 Z1793 107),(R (R Z5221 u91 91) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2648,Z5727,Z2648,Z2648⟩,⟨Z3690,Z7265,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3990 u91 91),Z7636,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z4931 u14 14) u114 114),Z1128,Z1128⟩,⟨(R u7 Z1995 7),(R Z5363 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6286,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,Z4248,Z7809,Z456⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5034 u14 14),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5481 u91 91),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3328,Z6710,Z3328,Z3328⟩⟩,⟨⟨Z695,(R Z4468 u127 127),Z695,Z695⟩,⟨(R Z1656 u80 80),(R Z5127 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2451 u127 127),Z5615,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,(R Z7049 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z935,(R Z4778 u114 114),Z935,Z935⟩,⟨(R u4 Z1827 4),Z5251,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,(R (R Z5765 u56 56) u120 120),Z2668,Z2668⟩,⟨Z3738,(R Z7349 u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R Z7512 u28 28),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4825 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5292 u114 114),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u117 Z2758 117),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z298,(R (R Z4064 u14 14) u91 91),Z7713,Z298⟩,⟨(R u71 Z1174 71),(R (R Z4958 u14 14) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5402 u90 90) u127 127),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3071,Z6418,Z3071,Z3071⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z4310 u90 90) u127 127),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R Z1496 u125 125),(R Z5062 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2259,Z5510,Z2259,Z2259⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R Z4627 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R (R Z5172 u84 84) u114 114),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z5665,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7114 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,Z7559,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z4866,Z1076,Z1076⟩,⟨Z1927,(R (R Z5317 u90 90) u91 91),Z1927,Z1927⟩,⟨Z2842,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),(R Z4122 u84 84),(R Z7749 u28 28),(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R (R Z4978 u14 14) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2091 57),(R Z5429 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3181 62),Z6526,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1562,(R (R Z5086 u84 84) u90 90),Z1562,Z1562⟩,⟨Z2320,(R Z5550 u127 127),Z2320,Z2320⟩,⟨Z3447,(R Z6972 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z833,(R (R Z4698 u56 56) u120 120),Z833,Z833⟩,⟨(R Z1762 u114 114),(R Z5201 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2620,(R (R Z5705 u56 56) u120 120),Z2620,Z2620⟩,⟨Z3649,Z7216,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,(R (R (R Z4905 u14 14) u84 84) u90 90),Z1113,Z1113⟩,⟨(R Z1971 u110 110),(R Z5342 u90 90),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2944 57),Z6114,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4187 u84 84) u127 127),(R Z7783 u108 108),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5007 u14 14),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2147,(R Z5456 u91 91),Z2147,Z2147⟩,⟨(R Z3235 u64 64),Z6630,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z631,Z4414,Z631,Z631⟩,⟨Z1606,(R Z5108 u84 84),Z1606,Z1606⟩,⟨Z2409,Z5596,Z2409,Z2409⟩,⟨Z3515,Z7003,Z3515,Z3515⟩⟩,⟨⟨Z880,(R (R Z4750 u14 14) u127 127),Z880,Z880⟩,⟨(R u107 Z1799 107),Z5228,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,(R Z5732 u114 114),Z2655,Z2655⟩,⟨Z3708,Z7275,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z247,Z4010,(R (R Z7648 u28 28) u108 108),Z247⟩,⟨(R u7 Z1137 7),(R (R Z4938 u14 14) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z5368 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6358,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z467,(R (R Z4255 u90 90) u91 91),Z7815,Z467⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5039 u14 14) u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2232 107),(R (R Z5488 u91 91) u114 114),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4502 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u16 Z2461 16),(R (R Z5635 u56 56) u120 120),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3550,Z7062,Z3550,Z3550⟩⟩,⟨⟨(R Z943 u3 3),(R Z4787 u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u4 Z1831 4),Z5258,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,Z5769,Z2675,Z2675⟩,⟨Z3752,Z7375,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7490,(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4799 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u4 Z1838 4),(R Z5267 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u56 56),(R Z5777 u114 114),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z287,(R (R Z4039 u56 56) u120 120),Z7668,Z287⟩,⟨(R u7 Z1146 7),(R (R Z4944 u14 14) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R Z5376 u90 90) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6370,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z481,(R Z4271 u90 90),(R Z7837 u108 108),Z481⟩,⟨(R Z1471 u30 30),(R (R (R Z5046 u14 14) u114 114) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5494 u91 91) u114 114),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3357,Z6893,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4542 u56 56) u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1694 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),(R (R Z5642 u114 114) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,Z7086,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,Z7520,(R u65 Z27 65)⟩,⟨(R Z1046 u53 53),Z4842,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1898,(R Z5298 u114 114),Z1898,Z1898⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z5837 u127 127),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4092 u14 14),(R Z7727 u108 108),(R u7 Z316 7)⟩,⟨Z1187,(R (R (R Z4965 u14 14) u91 91) u127 127),Z1187,Z1187⟩,⟨Z2069,(R (R (R Z5409 u56 56) u90 90) u120 120),Z2069,Z2069⟩,⟨Z3102,Z6442,Z3102,Z3102⟩⟩,⟨⟨(R u107 Z526 107),(R Z4320 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 Z1535 126),(R Z5068 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2265 u43 43),Z5519,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3415,Z6930,Z3415,Z3415⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4662 u56 56) u120 120),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1735,(R (R Z5181 u84 84) u114 114),Z1735,Z1735⟩,⟨Z2567,(R Z5681 u114 114),Z2567,Z2567⟩,⟨Z3615,Z7145,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,Z7579,(R u1 Z44 1)⟩,⟨Z1088,(R Z4883 u114 114),Z1088,Z1088⟩,⟨Z1948,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1948,Z1948⟩,⟨(R Z2850 u56 56),Z5947,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4144 u84 84),(R (R Z7759 u28 28) u108 108),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R Z4984 u14 14),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R Z5436 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R (R Z6554 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R (R Z4366 u91 91) u127 127),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨Z1572,(R (R Z5091 u84 84) u91 91),Z1572,Z1572⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5569 u56 56) u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3472,Z6981,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4724 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R Z5208 u91 91),Z1771,Z1771⟩,⟨Z2640,(R Z5711 u114 114),Z2640,Z2640⟩,⟨Z3665,(R Z7244 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3885,Z7605,(R u4 (R Z165 u3 3) 4)⟩,⟨Z1119,(R (R Z4914 u14 14) u84 84),Z1119,Z1119⟩,⟨(R u7 Z1981 7),(R Z5353 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6162,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4203,Z7794,(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),(R (R Z5015 u14 14) u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2160,(R Z5465 u91 91),Z2160,Z2160⟩,⟨(R (R Z3315 u120 120) u127 127),Z6666,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z646,Z4450,Z646,Z646⟩,⟨Z1637,(R Z5116 u84 84),Z1637,Z1637⟩,⟨(R u107 Z2428 107),(R Z5602 u114 114),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3524,(R Z7023 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4765 u56 56) u84 84) u120 120),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1818,Z5239,Z1818,Z1818⟩,⟨Z2660,(R (R Z5742 u114 114) u127 127),Z2660,Z2660⟩,⟨Z3725,Z7308,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R Z7497 u108 108),(R u1 Z15 1)⟩,⟨Z974,(R (R Z4807 u91 91) u114 114),Z974,Z974⟩,⟨Z1850,Z5272,Z1850,Z1850⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z5786 u56 56) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z291,(R (R Z4052 u14 14) u84 84),(R Z7692 u28 28),Z291⟩,⟨(R u71 Z1161 71),(R (R (R (R Z4949 u14 14) u56 56) u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R (R Z5381 u90 90) u127 127),Z2024,Z2024⟩,⟨(R u57 Z3022 57),Z6382,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4290 u90 90) u114 114),(R Z7845 u108 108),(R Z490 u90 90)⟩,⟨Z1479,(R (R (R (R Z5055 u14 14) u56 56) u120 120) u127 127),Z1479,Z1479⟩,⟨(R u107 Z2241 107),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3375,(R Z6897 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z4564,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5151 u84 84) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z5652 u127 127),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3575,(R Z7091 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R (R Z7527 u28 28) u108 108),(R u65 Z31 65)⟩,⟨Z1054,Z4849,Z1054,Z1054⟩,⟨(R u117 Z1903 117),(R Z5306 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2789 62),(R (R Z5844 u56 56) u120 120),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4110 u14 14) u56 56) u120 120),(R (R Z7737 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z4969 u14 14),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2078,(R (R Z5417 u90 90) u127 127),Z2078,Z2078⟩,⟨(R Z3118 u108 108),Z6486,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4330 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u126 Z1546 126),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2296,Z5535,Z2296,Z2296⟩,⟨Z3427,Z6952,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R Z783 u8 8) 16),(R Z4674 u114 114),(R u16 (R Z783 u8 8) 16),(R u16 (R Z783 u8 8) 16)⟩,⟨Z1749,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1749,Z1749⟩,⟨Z2581,Z5691,Z2581,Z2581⟩,⟨Z3620,Z7155,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7586,(R u65 Z68 65)⟩,⟨Z1104,(R (R (R Z4891 u56 56) u114 114) u120 120),Z1104,Z1104⟩,⟨Z1953,(R Z5332 u90 90),Z1953,Z1953⟩,⟨(R (R Z2876 u120 120) u127 127),Z6055,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4166 u84 84) u114 114),(R (R Z7764 u28 28) u108 108),(R (R Z386 u68 68) u80 80)⟩,⟨(R u57 Z1250 57),(R Z4995 u14 14),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),(R Z5444 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),Z6574,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z615,Z4382,Z615,Z615⟩,⟨Z1582,(R (R (R Z5096 u84 84) u91 91) u114 114),Z1582,Z1582⟩,⟨(R u62 Z2354 62),(R (R Z5576 u114 114) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3500,(R Z6992 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z856 65),(R Z4730 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R Z5216 u91 91) u114 114),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2645,(R Z5716 u127 127),Z2645,Z2645⟩,⟨Z3675,(R Z7256 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3974 u14 14),(R Z7627 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z4919 u14 14) u84 84),Z1125,Z1125⟩,⟨(R u7 Z1990 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6198,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R Z4231 u114 114),Z7803,Z436⟩,⟨(R Z1366 u28 28),(R (R Z5020 u14 14) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R (R Z5470 u56 56) u91 91) u120 120),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3322,(R Z6694 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z683,Z4462,Z683,Z683⟩,⟨Z1650,(R (R Z5121 u84 84) u114 114),Z1650,Z1650⟩,⟨(R u107 Z2434 107),Z5609,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3530,Z7039,Z3530,Z3530⟩⟩,⟨⟨Z922,Z4774,Z922,Z922⟩,⟨Z1823,(R Z5246 u127 127),Z1823,Z1823⟩,⟨Z2664,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2664,Z2664⟩,⟨Z3733,(R Z7328 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,Z7506,(R u65 Z19 65)⟩,⟨(R u4 Z982 4),Z4816,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1867 u68 68),Z5285,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u117 Z2748 117),(R (R Z5820 u56 56) u120 120),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z295,(R (R Z4060 u14 14) u90 90),Z7698,Z295⟩,⟨(R u71 Z1169 71),(R (R Z4953 u14 14) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u8 8),(R Z5398 u90 90),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z3046 121),Z6395,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,(R (R (R Z4302 u56 56) u90 90) u120 120),Z499,Z499⟩,⟨Z1487,(R Z5059 u84 84),Z1487,Z1487⟩,⟨Z2256,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z2256,Z2256⟩,⟨Z3382,(R Z6913 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R Z4586 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,(R (R Z5156 u84 84) u127 127),Z1714,Z1714⟩,⟨(R u57 Z2522 57),(R Z5657 u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,Z7098,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z7547,Z35⟩,⟨(R u117 Z1064 117),Z4861,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,(R (R Z5314 u90 90) u91 91),Z1919,Z1919⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z5852 u127 127),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4116 u14 14),(R Z7743 u28 28),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z4974 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2082 u120 120),(R Z5424 u91 91),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6510,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4346 u91 91) u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1557,(R (R Z5080 u84 84) u90 90),Z1557,Z1557⟩,⟨Z2316,(R Z5545 u114 114),Z2316,Z2316⟩,⟨Z3443,Z6964,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u114 114),(R Z5197 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2586,(R Z5696 u114 114),Z2586,Z2586⟩,⟨Z3644,(R Z7184 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3876,(R Z7590 u28 28),(R Z87 u68 68)⟩,⟨Z1108,(R Z4897 u127 127),Z1108,Z1108⟩,⟨Z1963,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6079,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7772 u108 108),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R Z5002 u14 14),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2141,(R Z5452 u91 91),Z2141,Z2141⟩,⟨(R Z3232 u64 64),Z6618,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z626,Z4402,Z626,Z626⟩,⟨(R Z1603 u127 127),(R (R (R Z5101 u84 84) u91 91) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2365 62),Z5588,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3506,(R Z6996 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z875,(R Z4743 u14 14),Z875,Z875⟩,⟨Z1794,Z5222,Z1794,Z1794⟩,⟨Z2649,(R (R Z5729 u56 56) u120 120),Z2649,Z2649⟩,⟨Z3691,(R Z7268 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3998,(R Z7639 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z4935 u14 14),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5365 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z6350,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,(R Z4250 u127 127),Z7810,Z460⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5035 u14 14) u127 127),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u107 Z2226 107),(R (R Z5482 u91 91) u114 114),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,Z6884,Z3333,Z3333⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4475,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1657 u80 80),(R Z5128 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2454,(R Z5616 u127 127),Z2454,Z2454⟩,⟨Z3546,Z7051,Z3546,Z3546⟩⟩,⟨⟨(R Z938 u3 3),Z4779,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u4 Z1828 4),(R (R Z5255 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,Z5766,Z2669,Z2669⟩,⟨Z3739,(R Z7357 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7514,(R u65 Z23 65)⟩,⟨(R Z992 u28 28),(R Z4832 u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1871,Z5293,Z1871,Z1871⟩,⟨(R u117 Z2761 117),(R (R Z5827 u114 114) u127 127),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4067 u14 14),(R Z7714 u108 108),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z4959 u14 14) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,(R (R Z5403 u90 90) u114 114),Z2057,Z2057⟩,⟨(R Z3092 u64 64),Z6422,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4311 u90 90) u127 127),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R Z1497 u125 125),(R Z5063 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2260,Z5511,Z2260,Z2260⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4639 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1728,(R Z5173 u84 84),Z1728,Z1728⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5666 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3609,(R Z7124 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R Z7561 u108 108),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1077,Z4876,Z1077,Z1077⟩,⟨Z1928,(R (R Z5320 u90 90) u91 91),Z1928,Z1928⟩,⟨Z2843,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4128 u84 84) u90 90),(R (R Z7750 u28 28) u108 108),(R u71 Z329 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4979 u14 14),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),(R (R Z5430 u91 91) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3182 62),Z6530,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1563,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1563,Z1563⟩,⟨Z2334,Z5559,Z2334,Z2334⟩,⟨Z3449,Z6973,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4699 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u114 114),(R Z5203 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2623,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2623,Z2623⟩,⟨Z3651,(R Z7217 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3880,(R Z7594 u28 28),(R u4 Z161 4)⟩,⟨Z1114,(R (R Z4907 u14 14) u84 84),Z1114,Z1114⟩,⟨(R Z1974 u110 110),(R Z5344 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2945 57),Z6118,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4191 u90 90),(R Z7787 u108 108),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5009 u14 14) u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2149,(R (R Z5458 u91 91) u114 114),Z2149,Z2149⟩,⟨Z3237,(R Z6638 u108 108),Z3237,Z3237⟩⟩,⟨⟨Z632,(R Z4418 u127 127),Z632,Z632⟩,⟨(R u16 Z1614 16),(R (R Z5109 u84 84) u114 114),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2411,(R Z5597 u127 127),Z2411,Z2411⟩,⟨Z3517,(R Z7005 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z882,(R Z4751 u84 84),Z882,Z882⟩,⟨(R u107 Z1802 107),(R (R Z5232 u56 56) u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2656,Z5733,Z2656,Z2656⟩,⟨Z3710,(R Z7283 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z4018,(R Z7650 u28 28),(R (R Z268 u8 8) u14 14)⟩,⟨(R u7 Z1139 7),(R (R Z4939 u14 14) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6359,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z470,(R Z4258 u90 90),(R Z7823 u108 108),Z470⟩,⟨Z1447,(R Z5040 u14 14),Z1447,Z1447⟩,⟨(R u107 Z2233 107),(R Z5489 u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4506,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5138 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u16 Z2463 16),Z5636,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3563,(R Z7064 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z956,(R Z4789 u90 90),Z956,Z956⟩,⟨(R u4 Z1833 4),Z5260,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2680,(R (R Z5771 u56 56) u120 120),Z2680,Z2680⟩,⟨Z3753,Z7378,Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39642 ok39642)
